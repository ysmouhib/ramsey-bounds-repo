"""Native RTX 4060 CUDA PTX Weighted Breakout Local Search (BWLS) for Phase B of R(B_{n-1}, B_n) = 4n - 1.

Runs W independent parallel walkers (1 CUDA thread per walker, e.g. W = 512..2048) completely
resident on the GPU via ctypes + nvcuda.dll (zero nvcc/nvrtc dependency).

Memory layout per walker w in [0, W):
  - B:       uint8[W, 320]   doubled binary vector B[0..v-1], B[v..2v-1] = B[0..v-1] (eliminates % v)
  - N:       int32[W, 80]    exact autocorrelation N_BB(d) for d = 1..P (stored at index j = d - 1)
  - cap:     int32[W, 80]    fixed cap_B(d) per walker (allows searching multiple Phase-A sets at once!)
  - wt:      int32[W, 80]    breakout weights w(d) >= 1
  - tabu:    int32[W, 160]   tabu expiry step per vertex x in 0..v-1
  - scratch: int32[W, 32]    per-walker top-8 removals/additions (tu[8], tus[8], ta[8], tas[8])
  - best_B:  uint8[W, 160]   best B[0..v-1] snapshot achieving best_E
  - state:   int32[W, 4]     [cur_E, best_E, rng_state(u32 bitcast), brk_cnt]
"""

from __future__ import annotations

import ctypes
import time
from typing import Dict, List, Optional, Tuple

import numpy as np

from ramsey_lab.gpu_ptx import load_cuda_driver

V_STRIDE = 160
B2_STRIDE = 320
P_STRIDE = 80
SCR_STRIDE = 32
TOP_K = 8

BWLS_PTX = rb"""
.version 7.5
.target sm_75
.address_size 64

.visible .entry bwls_run(
    .param .u64 p_B,
    .param .u64 p_N,
    .param .u64 p_cap,
    .param .u64 p_wt,
    .param .u64 p_tabu,
    .param .u64 p_scr,
    .param .u64 p_bestB,
    .param .u64 p_state,
    .param .u32 p_v,
    .param .u32 p_P,
    .param .u32 p_steps,
    .param .u32 p_step0,
    .param .u32 p_W
)
{
    .reg .pred %p<24>;
    .reg .u32 %r<64>;
    .reg .s32 %s<48>;
    .reg .u64 %rd<32>;

    // Global thread id = walker index %r_w
    mov.u32 %r0, %ctaid.x;
    mov.u32 %r1, %ntid.x;
    mov.u32 %r2, %tid.x;
    mad.lo.u32 %r3, %r0, %r1, %r2;   // %r3 = walker id w
    ld.param.u32 %r4, [p_W];
    setp.ge.u32 %p0, %r3, %r4;
    @%p0 bra EXIT;

    ld.param.u32 %r5, [p_v];         // v
    ld.param.u32 %r6, [p_P];         // P
    ld.param.u32 %r7, [p_steps];     // n_steps
    ld.param.u32 %r8, [p_step0];     // step0

    // Base pointers for this walker w (%r3)
    ld.param.u64 %rd0, [p_B];
    mul.wide.u32 %rd1, %r3, 320;
    add.u64 %rd10, %rd0, %rd1;       // %rd10 = B_base (uint8[320])

    ld.param.u64 %rd0, [p_N];
    mul.wide.u32 %rd1, %r3, 320;     // 80 * 4 = 320
    add.u64 %rd11, %rd0, %rd1;       // %rd11 = N_base (s32[80])

    ld.param.u64 %rd0, [p_cap];
    add.u64 %rd12, %rd0, %rd1;       // %rd12 = cap_base (s32[80])

    ld.param.u64 %rd0, [p_wt];
    add.u64 %rd13, %rd0, %rd1;       // %rd13 = wt_base (s32[80])

    ld.param.u64 %rd0, [p_tabu];
    mul.wide.u32 %rd1, %r3, 640;     // 160 * 4 = 640
    add.u64 %rd14, %rd0, %rd1;       // %rd14 = tabu_base (s32[160])

    ld.param.u64 %rd0, [p_scr];
    mul.wide.u32 %rd1, %r3, 128;     // 32 * 4 = 128
    add.u64 %rd15, %rd0, %rd1;       // %rd15 = scr_base (tu[0..7], tus[8..15], ta[16..23], tas[24..31])

    ld.param.u64 %rd0, [p_bestB];
    mul.wide.u32 %rd1, %r3, 160;
    add.u64 %rd16, %rd0, %rd1;       // %rd16 = bestB_base (uint8[160])

    ld.param.u64 %rd0, [p_state];
    mul.wide.u32 %rd1, %r3, 16;      // 4 * 4 = 16
    add.u64 %rd17, %rd0, %rd1;       // %rd17 = state_base [cur_E, best_E, rng, brk]

    ld.global.s32 %s0, [%rd17 + 0];  // %s0 = cur_E
    ld.global.s32 %s1, [%rd17 + 4];  // %s1 = best_E
    ld.global.u32 %r9, [%rd17 + 8];  // %r9 = rng
    ld.global.u32 %r10, [%rd17 + 12];// %r10 = brk_cnt

    setp.le.s32 %p1, %s0, 0;
    @%p1 bra DONE;

    mov.u32 %r11, 0;                 // %r11 = iter 0..n_steps-1
STEP_LOOP:
    setp.ge.u32 %p1, %r11, %r7;
    @%p1 bra DONE;
    add.u32 %r12, %r8, %r11;         // %r12 = cur_step

    // Init top-8 scratch arrays: tu=-1, tus=0x3FFFFFFF, ta=-1, tas=0x3FFFFFFF
    mov.u32 %r13, 0;
INIT_TOP:
    setp.ge.u32 %p1, %r13, 8;
    @%p1 bra INIT_TOP_DONE;
    mul.wide.u32 %rd2, %r13, 4;
    add.u64 %rd3, %rd15, %rd2;
    mov.s32 %s2, -1;
    mov.s32 %s3, 1073741823;
    st.global.s32 [%rd3 + 0], %s2;   // tu[i] = -1
    st.global.s32 [%rd3 + 32], %s3;  // tus[i] = INF
    st.global.s32 [%rd3 + 64], %s2;  // ta[i] = -1
    st.global.s32 [%rd3 + 96], %s3;  // tas[i] = INF
    add.u32 %r13, %r13, 1;
    bra INIT_TOP;
INIT_TOP_DONE:

    // =========================================================================
    // PASS 1: Marginal scores for all x in 0..v-1 (non-tabu)
    // =========================================================================
    mov.u32 %r14, 0;                 // %r14 = x
X_LOOP:
    setp.ge.u32 %p1, %r14, %r5;
    @%p1 bra X_DONE;

    // Check tabu[x] > cur_step
    mul.wide.u32 %rd2, %r14, 4;
    add.u64 %rd3, %rd14, %rd2;
    ld.global.u32 %r15, [%rd3];
    setp.gt.u32 %p2, %r15, %r12;
    @%p2 bra X_NEXT;

    // Load bx = B[x]
    cvt.u64.u32 %rd2, %r14;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r16, [%rd3];       // %r16 = bx (0 or 1)
    setp.ne.u32 %p3, %r16, 0;        // %p3 = is_removal

    mov.s32 %s4, 0;                  // %s4 = marginal score sc
    mov.u32 %r17, 0;                 // %r17 = j (0..P-1), d = j + 1
    add.u32 %r18, %r14, %r5;         // %r18 = x + v
D_LOOP_1:
    setp.ge.u32 %p4, %r17, %r6;
    @%p4 bra D_DONE_1;
    add.u32 %r19, %r17, 1;           // d = j + 1
    add.u32 %r20, %r14, %r19;        // x + d
    sub.u32 %r21, %r18, %r19;        // x + v - d
    cvt.u64.u32 %rd2, %r20;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r22, [%rd3];
    cvt.u64.u32 %rd2, %r21;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r23, [%rd3];
    add.u32 %r24, %r22, %r23;        // %r24 = c in {0, 1, 2}
    setp.eq.u32 %p5, %r24, 0;
    @%p5 bra D_NEXT_1;

    mul.wide.u32 %rd2, %r17, 4;
    add.u64 %rd3, %rd11, %rd2;
    ld.global.s32 %s5, [%rd3];       // N[j]
    add.u64 %rd3, %rd12, %rd2;
    ld.global.s32 %s6, [%rd3];       // cap[j]
    add.u64 %rd3, %rd13, %rd2;
    ld.global.s32 %s7, [%rd3];       // wt[j]

    sub.s32 %s8, %s5, %s6;           // ov = N[j] - cap[j]
    max.s32 %s9, %s8, 0;             // ex_old
    cvt.s32.u32 %s10, %r24;          // c as s32
    @%p3 sub.s32 %s11, %s8, %s10;    // removal: ov - c
    @!%p3 add.s32 %s11, %s8, %s10;   // addition: ov + c
    max.s32 %s12, %s11, 0;           // ex_new
    sub.s32 %s13, %s12, %s9;         // dex
    mad.lo.s32 %s4, %s7, %s13, %s4;  // sc += wt[j] * dex
D_NEXT_1:
    add.u32 %r17, %r17, 1;
    bra D_LOOP_1;
D_DONE_1:

    // xorshift32(%r9) for tie breaking: key = (sc << 4) + (rng & 15)
    shl.b32 %r25, %r9, 13;
    xor.b32 %r9, %r9, %r25;
    shr.b32 %r25, %r9, 17;
    xor.b32 %r9, %r9, %r25;
    shl.b32 %r25, %r9, 5;
    xor.b32 %r9, %r9, %r25;
    and.b32 %r25, %r9, 15;
    shl.b32 %s14, %s4, 4;
    cvt.s32.u32 %s15, %r25;
    add.s32 %s14, %s14, %s15;        // %s14 = key

    // Insert (x, key) into top-8 (removals at offset 0/32, additions at offset 64/96)
    @%p3 add.u64 %rd4, %rd15, 0;
    @!%p3 add.u64 %rd4, %rd15, 64;
    add.u64 %rd5, %rd4, 32;          // %rd4 = ids[8], %rd5 = keys[8]

    // Find worst (largest key) among 8 slots
    mov.u32 %r26, 0;                 // worst_idx
    ld.global.s32 %s16, [%rd5];      // worst_key
    mov.u32 %r27, 1;
FIND_WORST:
    setp.ge.u32 %p5, %r27, 8;
    @%p5 bra FIND_WORST_DONE;
    mul.wide.u32 %rd2, %r27, 4;
    add.u64 %rd3, %rd5, %rd2;
    ld.global.s32 %s17, [%rd3];
    setp.gt.s32 %p6, %s17, %s16;
    @%p6 mov.s32 %s16, %s17;
    @%p6 mov.u32 %r26, %r27;
    add.u32 %r27, %r27, 1;
    bra FIND_WORST;
FIND_WORST_DONE:
    setp.lt.s32 %p6, %s14, %s16;
    @!%p6 bra X_NEXT;
    mul.wide.u32 %rd2, %r26, 4;
    add.u64 %rd3, %rd4, %rd2;
    st.global.u32 [%rd3], %r14;
    add.u64 %rd3, %rd5, %rd2;
    st.global.s32 [%rd3], %s14;
X_NEXT:
    add.u32 %r14, %r14, 1;
    bra X_LOOP;
X_DONE:

    // =========================================================================
    // PASS 2: Evaluate all 8 x 8 = 64 exact pair swaps (u, a)
    // =========================================================================
    mov.s32 %s20, -1;                // best_u
    mov.s32 %s21, -1;                // best_a
    mov.s32 %s22, 1073741823;        // best_key
    mov.s32 %s23, 1073741823;        // best_dw
    mov.s32 %s24, 1073741823;        // best_draw

    mov.u32 %r30, 0;                 // i = 0..7
I_LOOP:
    setp.ge.u32 %p1, %r30, 8;
    @%p1 bra PAIR_DONE;
    mul.wide.u32 %rd2, %r30, 4;
    add.u64 %rd3, %rd15, %rd2;
    ld.global.s32 %s25, [%rd3];      // u = tu[i]
    setp.lt.s32 %p2, %s25, 0;
    @%p2 bra I_NEXT;
    cvt.u32.s32 %r31, %s25;          // %r31 = u
    add.u32 %r32, %r31, %r5;         // %r32 = u + v

    mov.u32 %r33, 0;                 // j = 0..7
J_LOOP:
    setp.ge.u32 %p2, %r33, 8;
    @%p2 bra I_NEXT;
    mul.wide.u32 %rd2, %r33, 4;
    add.u64 %rd3, %rd15, %rd2;
    ld.global.s32 %s26, [%rd3 + 64]; // a = ta[j]
    setp.lt.s32 %p3, %s26, 0;
    @%p3 bra J_NEXT;
    cvt.u32.s32 %r34, %s26;          // %r34 = a
    add.u32 %r35, %r34, %r5;         // %r35 = a + v

    // Circular distance dist = min(|a-u|, v-|a-u|) in 1..P
    sub.s32 %s27, %s26, %s25;
    abs.s32 %s27, %s27;
    cvt.u32.s32 %r36, %s27;
    setp.gt.u32 %p3, %r36, %r6;
    @%p3 sub.u32 %r36, %r5, %r36;    // %r36 = dist (1..P)

    mov.s32 %s28, 0;                 // dw
    mov.s32 %s29, 0;                 // draw
    mov.u32 %r37, 0;                 // k = 0..P-1, d = k+1
K_LOOP_2:
    setp.ge.u32 %p4, %r37, %r6;
    @%p4 bra K_DONE_2;
    add.u32 %r38, %r37, 1;           // d

    // cu = B[u+d] + B[u+v-d]
    add.u32 %r39, %r31, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r40, [%rd3];
    sub.u32 %r39, %r32, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r41, [%rd3];
    add.u32 %r40, %r40, %r41;        // cu

    // ca = B[a+d] + B[a+v-d]
    add.u32 %r39, %r34, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r42, [%rd3];
    sub.u32 %r39, %r35, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r43, [%rd3];
    add.u32 %r42, %r42, %r43;        // ca

    cvt.s32.u32 %s30, %r42;
    cvt.s32.u32 %s31, %r40;
    sub.s32 %s30, %s30, %s31;        // dn = ca - cu
    setp.eq.u32 %p5, %r38, %r36;
    @%p5 sub.s32 %s30, %s30, 1;      // dn -= (d == dist)
    setp.eq.s32 %p5, %s30, 0;
    @%p5 bra K_NEXT_2;

    mul.wide.u32 %rd2, %r37, 4;
    add.u64 %rd3, %rd11, %rd2;
    ld.global.s32 %s32, [%rd3];      // N[k]
    add.u64 %rd3, %rd12, %rd2;
    ld.global.s32 %s33, [%rd3];      // cap[k]
    add.u64 %rd3, %rd13, %rd2;
    ld.global.s32 %s34, [%rd3];      // wt[k]

    sub.s32 %s35, %s32, %s33;        // ov
    max.s32 %s36, %s35, 0;           // ex_old
    add.s32 %s37, %s35, %s30;        // ov + dn
    max.s32 %s38, %s37, 0;           // ex_new
    sub.s32 %s39, %s38, %s36;        // dex
    add.s32 %s29, %s29, %s39;        // draw += dex
    mad.lo.s32 %s28, %s34, %s39, %s28; // dw += wt * dex
K_NEXT_2:
    add.u32 %r37, %r37, 1;
    bra K_LOOP_2;
K_DONE_2:

    // Immediate win check: cur_E + draw == 0!
    add.s32 %s40, %s0, %s29;
    setp.le.s32 %p5, %s40, 0;
    @%p5 mov.s32 %s20, %s25;
    @%p5 mov.s32 %s21, %s26;
    @%p5 mov.s32 %s23, %s28;
    @%p5 mov.s32 %s24, %s29;
    @%p5 bra PAIR_DONE;

    // Random tie-break key = (dw << 4) + (rng & 15)
    shl.b32 %r25, %r9, 13;
    xor.b32 %r9, %r9, %r25;
    shr.b32 %r25, %r9, 17;
    xor.b32 %r9, %r9, %r25;
    shl.b32 %r25, %r9, 5;
    xor.b32 %r9, %r9, %r25;
    and.b32 %r25, %r9, 15;
    shl.b32 %s41, %s28, 4;
    cvt.s32.u32 %s42, %r25;
    add.s32 %s41, %s41, %s42;

    setp.lt.s32 %p5, %s41, %s22;
    @%p5 mov.s32 %s22, %s41;
    @%p5 mov.s32 %s20, %s25;
    @%p5 mov.s32 %s21, %s26;
    @%p5 mov.s32 %s23, %s28;
    @%p5 mov.s32 %s24, %s29;
J_NEXT:
    add.u32 %r33, %r33, 1;
    bra J_LOOP;
I_NEXT:
    add.u32 %r30, %r30, 1;
    bra I_LOOP;
PAIR_DONE:

    // Guard against no valid pair (should never occur)
    setp.lt.s32 %p1, %s20, 0;
    @%p1 bra STEP_NEXT;

    // =========================================================================
    // PASS 3: Valley-preserving Breakout (if best_dw > 0, raise weights and STAY!)
    //         Only apply swap when best_dw <= 0 (improving or sideways move).
    // =========================================================================
    setp.gt.s32 %p1, %s23, 0;
    @!%p1 bra DO_APPLY;
    add.u32 %r10, %r10, 1;           // brk_cnt++
    and.b32 %r44, %r10, 31;
    setp.eq.u32 %p2, %r44, 0;        // smooth decay every 32 breakouts
    mov.u32 %r37, 0;
BRK_LOOP:
    setp.ge.u32 %p3, %r37, %r6;
    @%p3 bra STEP_NEXT;
    mul.wide.u32 %rd2, %r37, 4;
    add.u64 %rd3, %rd11, %rd2;
    ld.global.s32 %s32, [%rd3];      // N[k]
    add.u64 %rd3, %rd12, %rd2;
    ld.global.s32 %s33, [%rd3];      // cap[k]
    add.u64 %rd4, %rd13, %rd2;
    ld.global.s32 %s34, [%rd4];      // wt[k]
    setp.gt.s32 %p4, %s32, %s33;
    @%p4 add.s32 %s34, %s34, 1;
    @%p2 add.s32 %s34, %s34, 1;
    @%p2 shr.s32 %s34, %s34, 1;
    st.global.s32 [%rd4], %s34;
    add.u32 %r37, %r37, 1;
    bra BRK_LOOP;

DO_APPLY:
    cvt.u32.s32 %r31, %s20;          // best_u
    cvt.u32.s32 %r34, %s21;          // best_a
    add.u32 %r32, %r31, %r5;         // best_u + v
    add.u32 %r35, %r34, %r5;         // best_a + v
    sub.s32 %s27, %s21, %s20;
    abs.s32 %s27, %s27;
    cvt.u32.s32 %r36, %s27;
    setp.gt.u32 %p3, %r36, %r6;
    @%p3 sub.u32 %r36, %r5, %r36;    // dist

    // Update N[0..P-1] BEFORE modifying B
    mov.u32 %r37, 0;
UPD_N:
    setp.ge.u32 %p4, %r37, %r6;
    @%p4 bra UPD_N_DONE;
    add.u32 %r38, %r37, 1;           // d
    add.u32 %r39, %r31, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r40, [%rd3];
    sub.u32 %r39, %r32, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r41, [%rd3];
    add.u32 %r40, %r40, %r41;        // cu

    add.u32 %r39, %r34, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r42, [%rd3];
    sub.u32 %r39, %r35, %r38;
    cvt.u64.u32 %rd2, %r39;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r43, [%rd3];
    add.u32 %r42, %r42, %r43;        // ca

    cvt.s32.u32 %s30, %r42;
    cvt.s32.u32 %s31, %r40;
    sub.s32 %s30, %s30, %s31;
    setp.eq.u32 %p5, %r38, %r36;
    @%p5 sub.s32 %s30, %s30, 1;

    mul.wide.u32 %rd2, %r37, 4;
    add.u64 %rd3, %rd11, %rd2;
    ld.global.s32 %s32, [%rd3];
    add.s32 %s32, %s32, %s30;
    st.global.s32 [%rd3], %s32;
    add.u32 %r37, %r37, 1;
    bra UPD_N;
UPD_N_DONE:

    // Flip B[best_u] = B[best_u+v] = 0; B[best_a] = B[best_a+v] = 1
    mov.u32 %r45, 0;
    mov.u32 %r46, 1;
    cvt.u64.u32 %rd2, %r31;
    add.u64 %rd3, %rd10, %rd2;
    st.global.u8 [%rd3], %r45;
    cvt.u64.u32 %rd2, %r32;
    add.u64 %rd3, %rd10, %rd2;
    st.global.u8 [%rd3], %r45;

    cvt.u64.u32 %rd2, %r34;
    add.u64 %rd3, %rd10, %rd2;
    st.global.u8 [%rd3], %r46;
    cvt.u64.u32 %rd2, %r35;
    add.u64 %rd3, %rd10, %rd2;
    st.global.u8 [%rd3], %r46;

    // Set short randomized tabu tenure 4..11
    and.b32 %r47, %r9, 7;
    add.u32 %r47, %r47, 4;
    add.u32 %r47, %r47, %r12;
    mul.wide.u32 %rd2, %r31, 4;
    add.u64 %rd3, %rd14, %rd2;
    st.global.u32 [%rd3], %r47;

    shr.b32 %r48, %r9, 4;
    and.b32 %r48, %r48, 7;
    add.u32 %r48, %r48, 4;
    add.u32 %r48, %r48, %r12;
    mul.wide.u32 %rd2, %r34, 4;
    add.u64 %rd3, %rd14, %rd2;
    st.global.u32 [%rd3], %r48;

    // Update cur_E and snapshot best_B if improved
    add.s32 %s0, %s0, %s24;
    setp.lt.s32 %p1, %s0, %s1;
    @!%p1 bra CHECK_ZERO;
    mov.s32 %s1, %s0;
    mov.u32 %r49, 0;
COPY_BEST:
    setp.ge.u32 %p2, %r49, %r5;
    @%p2 bra CHECK_ZERO;
    cvt.u64.u32 %rd2, %r49;
    add.u64 %rd3, %rd10, %rd2;
    ld.global.u8 %r50, [%rd3];
    add.u64 %rd4, %rd16, %rd2;
    st.global.u8 [%rd4], %r50;
    add.u32 %r49, %r49, 1;
    bra COPY_BEST;

CHECK_ZERO:
    setp.le.s32 %p1, %s0, 0;
    @%p1 bra DONE;

STEP_NEXT:
    add.u32 %r11, %r11, 1;
    bra STEP_LOOP;

DONE:
    st.global.s32 [%rd17 + 0], %s0;
    st.global.s32 [%rd17 + 4], %s1;
    st.global.u32 [%rd17 + 8], %r9;
    st.global.u32 [%rd17 + 12], %r10;
EXIT:
    ret;
}
"""


def exact_nbb_and_excess(B: np.ndarray, cap: np.ndarray) -> Tuple[np.ndarray, int]:
    """Exact CPU autocorrelation N_BB[1..P] and total excess sum(max(0, N_BB - cap))."""
    v = len(B)
    P = len(cap)
    fb = np.fft.rfft(B.astype(np.float64))
    nbb_full = np.rint(np.fft.irfft((fb * fb.conj()).real, n=v)).astype(np.int32)
    nbb = nbb_full[1 : P + 1]
    ex = int(np.maximum(0, nbb - cap).sum())
    return nbb, ex


class GpuBwlsEngine:
    """Manages CUDA driver context & device buffers for W parallel BWLS walkers on RTX 4060."""

    def __init__(self, v: int, P: int, num_walkers: int) -> None:
        assert v <= V_STRIDE and P <= P_STRIDE
        self.v = v
        self.P = P
        self.W = num_walkers

        self.cuda = load_cuda_driver()
        if self.cuda.cuInit(0) != 0:
            raise RuntimeError("cuInit failed")
        self.dev = ctypes.c_int(0)
        if self.cuda.cuDeviceGet(ctypes.byref(self.dev), 0) != 0:
            raise RuntimeError("cuDeviceGet failed")
        self.ctx = ctypes.c_void_p()
        if self.cuda.cuCtxCreate_v2(ctypes.byref(self.ctx), 0, self.dev) != 0:
            raise RuntimeError("cuCtxCreate_v2 failed")

        self.mod = ctypes.c_void_p()
        rc = self.cuda.cuModuleLoadData(ctypes.byref(self.mod), BWLS_PTX)
        if rc != 0:
            self.cuda.cuCtxDestroy_v2(self.ctx)
            raise RuntimeError(f"cuModuleLoadData failed with CUDA error {rc}")
        self.fn = ctypes.c_void_p()
        if self.cuda.cuModuleGetFunction(ctypes.byref(self.fn), self.mod, b"bwls_run") != 0:
            self.cuda.cuModuleUnload(self.mod)
            self.cuda.cuCtxDestroy_v2(self.ctx)
            raise RuntimeError("cuModuleGetFunction failed")

        self.ptrs: Dict[str, ctypes.c_uint64] = {}
        self.sizes = {
            "B": self.W * B2_STRIDE,
            "N": self.W * P_STRIDE * 4,
            "cap": self.W * P_STRIDE * 4,
            "wt": self.W * P_STRIDE * 4,
            "tabu": self.W * V_STRIDE * 4,
            "scr": self.W * SCR_STRIDE * 4,
            "bestB": self.W * V_STRIDE,
            "state": self.W * 4 * 4,
        }
        for name, sz in self.sizes.items():
            p = ctypes.c_uint64(0)
            if self.cuda.cuMemAlloc_v2(ctypes.byref(p), sz) != 0:
                self.close()
                raise RuntimeError(f"cuMemAlloc_v2 failed for {name}")
            self.ptrs[name] = p

    def init_walkers(
        self,
        cap_list: List[np.ndarray],
        b_size: int,
        seed: int = 42,
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Initialize W random walkers distributed cyclically across cap_list."""
        rng = np.random.default_rng(seed)
        h_B = np.zeros((self.W, B2_STRIDE), dtype=np.uint8)
        h_N = np.zeros((self.W, P_STRIDE), dtype=np.int32)
        h_cap = np.zeros((self.W, P_STRIDE), dtype=np.int32)
        h_wt = np.ones((self.W, P_STRIDE), dtype=np.int32)
        h_tabu = np.zeros((self.W, V_STRIDE), dtype=np.int32)
        h_bestB = np.zeros((self.W, V_STRIDE), dtype=np.uint8)
        h_state = np.zeros((self.W, 4), dtype=np.int32)
        cand_idx = np.zeros(self.W, dtype=np.int32)

        for w in range(self.W):
            ci = w % len(cap_list)
            cand_idx[w] = ci
            cap = np.asarray(cap_list[ci], dtype=np.int32)
            h_cap[w, : self.P] = cap
            b = np.zeros(self.v, dtype=np.uint8)
            ones = rng.choice(self.v, size=b_size, replace=False)
            b[ones] = 1
            h_B[w, : self.v] = b
            h_B[w, self.v : 2 * self.v] = b
            h_bestB[w, : self.v] = b
            nbb, ex = exact_nbb_and_excess(b, cap)
            h_N[w, : self.P] = nbb
            h_state[w, 0] = ex
            h_state[w, 1] = ex
            # Non-zero u32 seed stored in int32 slot
            u32_seed = np.uint32((seed * 2654435761 + (w + 1) * 2246822519) & 0xFFFFFFFF)
            if u32_seed == 0:
                u32_seed = np.uint32(1)
            h_state[w, 2] = u32_seed.view(np.int32)
            h_state[w, 3] = 0

        for name, arr in [
            ("B", h_B),
            ("N", h_N),
            ("cap", h_cap),
            ("wt", h_wt),
            ("tabu", h_tabu),
            ("bestB", h_bestB),
            ("state", h_state),
        ]:
            self.cuda.cuMemcpyHtoD_v2(self.ptrs[name], arr.ctypes.data_as(ctypes.c_void_p), self.sizes[name])
        return cand_idx, h_cap

    def step_chunk(self, n_steps: int, step0: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Run n_steps BWLS iterations on all W walkers, returning (cur_E, best_E, brk_cnt)."""
        c_v = ctypes.c_uint32(self.v)
        c_P = ctypes.c_uint32(self.P)
        c_steps = ctypes.c_uint32(n_steps)
        c_step0 = ctypes.c_uint32(step0)
        c_W = ctypes.c_uint32(self.W)
        args = (ctypes.c_void_p * 13)(
            ctypes.cast(ctypes.pointer(self.ptrs["B"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["N"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["cap"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["wt"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["tabu"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["scr"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["bestB"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.ptrs["state"]), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(c_v), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(c_P), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(c_steps), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(c_step0), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(c_W), ctypes.c_void_p),
        )
        block = 128
        grid = (self.W + block - 1) // block
        rc = self.cuda.cuLaunchKernel(self.fn, grid, 1, 1, block, 1, 1, 0, None, args, None)
        if rc != 0:
            raise RuntimeError(f"cuLaunchKernel failed with {rc}")
        rc = self.cuda.cuCtxSynchronize()
        if rc != 0:
            raise RuntimeError(f"cuCtxSynchronize failed with {rc}")
        h_state = np.empty((self.W, 4), dtype=np.int32)
        self.cuda.cuMemcpyDtoH_v2(h_state.ctypes.data_as(ctypes.c_void_p), self.ptrs["state"], self.sizes["state"])
        return h_state[:, 0], h_state[:, 1], h_state[:, 3]

    def read_buffers(self) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Return (B_cur[W, v], N_cur[W, P], best_B[W, v])."""
        h_B = np.empty((self.W, B2_STRIDE), dtype=np.uint8)
        h_N = np.empty((self.W, P_STRIDE), dtype=np.int32)
        h_bestB = np.empty((self.W, V_STRIDE), dtype=np.uint8)
        self.cuda.cuMemcpyDtoH_v2(h_B.ctypes.data_as(ctypes.c_void_p), self.ptrs["B"], self.sizes["B"])
        self.cuda.cuMemcpyDtoH_v2(h_N.ctypes.data_as(ctypes.c_void_p), self.ptrs["N"], self.sizes["N"])
        self.cuda.cuMemcpyDtoH_v2(h_bestB.ctypes.data_as(ctypes.c_void_p), self.ptrs["bestB"], self.sizes["bestB"])
        return h_B[:, : self.v], h_N[:, : self.P], h_bestB[:, : self.v]

    def close(self) -> None:
        for name, p in list(self.ptrs.items()):
            if p.value:
                self.cuda.cuMemFree_v2(p)
                p.value = 0
        if getattr(self, "mod", None) and self.mod.value:
            self.cuda.cuModuleUnload(self.mod)
            self.mod.value = 0
        if getattr(self, "ctx", None) and self.ctx.value:
            self.cuda.cuCtxDestroy_v2(self.ctx)
            self.ctx.value = 0

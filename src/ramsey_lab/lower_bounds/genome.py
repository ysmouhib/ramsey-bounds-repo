"""Evolvable search-strategy genome for lower-bound Ramsey witness discovery."""

from __future__ import annotations

import json
import random
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict


@dataclass
class SearchGenome:
    """Hyperparameters governing conflict-repair tabu search and seed extension."""

    w_red: float = 1.5
    w_deg: float = 2.0
    w_edge_conc: float = 0.25
    tabu_base: int = 7
    tabu_jitter: int = 5
    prep_move_prob: float = 0.15
    plateau_patience: int = 250
    poly_warmup_frac: float = 0.30
    candidate_sample_size: int = 64

    def clamp(self) -> "SearchGenome":
        return SearchGenome(
            w_red=max(0.5, min(6.0, round(self.w_red, 4))),
            w_deg=max(0.2, min(8.0, round(self.w_deg, 4))),
            w_edge_conc=max(0.0, min(2.0, round(self.w_edge_conc, 4))),
            tabu_base=max(2, min(25, int(round(self.tabu_base)))),
            tabu_jitter=max(0, min(15, int(round(self.tabu_jitter)))),
            prep_move_prob=max(0.0, min(0.6, round(self.prep_move_prob, 4))),
            plateau_patience=max(30, min(1000, int(round(self.plateau_patience)))),
            poly_warmup_frac=max(0.0, min(0.75, round(self.poly_warmup_frac, 4))),
            candidate_sample_size=max(20, min(140, int(round(self.candidate_sample_size)))),
        )

    def mutate(self, rng: random.Random, sigma: float = 0.25) -> "SearchGenome":
        return SearchGenome(
            w_red=self.w_red * rng.uniform(1.0 - sigma, 1.0 + sigma),
            w_deg=self.w_deg * rng.uniform(1.0 - sigma, 1.0 + sigma),
            w_edge_conc=max(0.0, self.w_edge_conc + rng.gauss(0.0, 0.12)),
            tabu_base=self.tabu_base + rng.randint(-3, 3),
            tabu_jitter=self.tabu_jitter + rng.randint(-2, 2),
            prep_move_prob=self.prep_move_prob + rng.gauss(0.0, 0.06),
            plateau_patience=int(self.plateau_patience * rng.uniform(0.75, 1.3)),
            poly_warmup_frac=self.poly_warmup_frac + rng.gauss(0.0, 0.08),
            candidate_sample_size=self.candidate_sample_size + rng.randint(-12, 12),
        ).clamp()

    def crossover(self, other: "SearchGenome", rng: random.Random) -> "SearchGenome":
        return SearchGenome(
            w_red=self.w_red if rng.random() < 0.5 else other.w_red,
            w_deg=self.w_deg if rng.random() < 0.5 else other.w_deg,
            w_edge_conc=self.w_edge_conc if rng.random() < 0.5 else other.w_edge_conc,
            tabu_base=self.tabu_base if rng.random() < 0.5 else other.tabu_base,
            tabu_jitter=self.tabu_jitter if rng.random() < 0.5 else other.tabu_jitter,
            prep_move_prob=self.prep_move_prob if rng.random() < 0.5 else other.prep_move_prob,
            plateau_patience=self.plateau_patience if rng.random() < 0.5 else other.plateau_patience,
            poly_warmup_frac=self.poly_warmup_frac if rng.random() < 0.5 else other.poly_warmup_frac,
            candidate_sample_size=(
                self.candidate_sample_size if rng.random() < 0.5 else other.candidate_sample_size
            ),
        ).clamp()

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "SearchGenome":
        valid = {k: data[k] for k in cls.__dataclass_fields__ if k in data}
        return cls(**valid).clamp()

    def save_json(self, path: str | Path) -> Path:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(self.to_dict(), indent=2), encoding="utf-8")
        return p

    @classmethod
    def load_json(cls, path: str | Path) -> "SearchGenome":
        return cls.from_dict(json.loads(Path(path).read_text(encoding="utf-8")))

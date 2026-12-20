---
type: source
problem: pnp
status: compiled
raw_source: raw/cook-2000-clay-summary.md
tags:
  - source
  - clay-millennium
  - p-vs-np
---

# Source Note — Cook (2000), Clay Millennium Problem Description

Compiled from `raw/cook-2000-clay-summary.md`.

## Key Points
- Formalizes the official Clay Millennium Prize statement of **P vs NP** via deterministic Turing machines over finite alphabets and polynomial-time verification.
- Identifies **SAT** / **3-SAT** as canonical NP-complete decision problems (Cook–Levin theorem, 1971/1973).
- Highlights that resolving `P vs NP` requires techniques bypassing known complexity barriers.

## Mapping to Our Formalization
- Machine model and classes (`P`, `NP`): [[dtm-and-complexity-classes]] (`Core.Defs`, `Statements`).
- `P ⊆ NP`: [[p-subset-np]] (`Theory.Ground.PSubsetNP`).
- Polynomial reductions and NP-completeness: [[karp-reductions-and-np-completeness]] (`Theory.Ground.Reductions`).
- `CNF-SAT` & `3-SAT`: [[boolean-satisfiability-and-3sat]] (`Theory.Ground.SAT`).
- Known obstacles and modern approaches: [[three-barriers]], [[active-research-directions]], [[classic-barriers]].

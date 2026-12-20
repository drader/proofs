# Session & Wiki Log — P vs NP Problem

- **2026-12-20 | Setup | Init** — Created `problems/custom-spec/pnp/` from `template/`.
- **2026-12-20 | Research Prep | Spec & Wiki** — Replaced placeholder types with a concrete zipper-tape `DTM` model (`InP`, `InNP`, `PEqualsNP`, `PNeqNP`), proved basic polynomial-bound and trivial-language lemmas (`univLang_inP`, `emptyLang_inP`, `univLang_inNP`), and seeded `raw/` + `wiki/` with the three barriers (`[[three-barriers]]`), active directions (`[[active-research-directions]]`), and computation-model ADR (`[[model-of-computation]]`).
- **2026-12-20 | Ground Theory | P ⊆ NP** — Formalized observational tape equivalence (`TapeEquiv`), built the 23-state in-place decoder `verifierDTM`, and proved `Theory.Ground.PSubsetNP.p_subset_np` (`InP L → InNP L`) with 4 `#guard` tests in `Tests/FiniteCases.lean`. Passed `./scripts/audit.sh` with zero errors, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]`.

# Cross-Problem Wiki Log

Chronological, append-only log of cross-problem ingests, bridge discoveries, and lint passes.

- **2026-12-20 | Setup | Init** — Created root `proofs/` LLM Wiki (`AGENTS.md`, `raw/`, `wiki/`), split `problems/` into `mathlib-spec/` and `custom-spec/`, and seeded initial shared concept and bridge pages for all seven Millennium Prize Problems.
- **2026-12-20 | Setup | Add Collatz** — Added `problems/custom-spec/collatz/` with exact Collatz statement and indexed it in `wiki/problems/other-open-problems.md` and `wiki/index.md`.
- **2026-12-20 | Setup | Add FLT** — Added `problems/mathlib-spec/flt/` using Mathlib's canonical `FermatLastTheorem`.
- **2026-12-20 | Setup | Add GRH** — Added `problems/custom-spec/grh/` over Mathlib's `DirichletCharacter.LFunction`.
- **2026-12-20 | Setup | Add Goldbach** — Added `problems/custom-spec/goldbach/` with exact statement and sharpness at `n = 2`.
- **2026-12-20 | Setup | Add Twin Primes** — Added `problems/custom-spec/twin-primes/` with exact statement and gap-1 sharpness proof.
- **2026-12-20 | Setup | Add Legendre** — Added `problems/custom-spec/legendre/` with exact statement and sharpness at `n = 0`.
- **2026-12-20 | Ingest | P vs NP Ground Theory** — Ingested verified Milestones 1–4a (`DTM`, `P ⊆ NP`, Karp reductions, NP-completeness, `CNF-SAT` & `3-SAT`) into `problems/custom-spec/pnp/wiki/` and linked via root `[[computational-complexity]]`.
- **2026-12-20 | Ingest | P vs NP `SymDTM` Compiler (`f09d743`)** — Ingested verified Milestone 4b-1 (`SymDTM` → 3-symbol `DTM` compiler, `symDTM_inP`, `symDTM_inNP`) into `problems/custom-spec/pnp/wiki/concepts/symdtm-alphabet-compiler.md` and `raw/milestone-04b1-symdtm-snapshot.md`.
- **2026-12-20 | Ingest | P vs NP `3-SAT ∈ NP` (`8984120`)** — Ingested verified Milestone 4b-2 (`satVerifier`, `threeSAT_inNP : InNP ThreeSATLang`) into `problems/custom-spec/pnp/wiki/concepts/three-sat-in-np.md` and `raw/milestone-04b2-sat-verifier-snapshot.md`.
- **2026-12-20 | Ingest | P vs NP Cook–Levin Tableau (`cef344e`)** — Ingested verified Milestone 5a (`tableau3CNF_equisat`, `cook_levin_semantic`) into `problems/custom-spec/pnp/wiki/concepts/cook-levin-tableau.md` and `raw/milestone-05a-cook-levin-tableau-snapshot.md`.
- **2026-12-20 | Ingest | P vs NP Boolean Circuits & `P ⊆ P/poly` (`7b42d5e`)** — Ingested verified Milestone 6a (`Circuit`, `InPPoly`, `dtmCircuit`, `p_subset_ppoly`) into `problems/custom-spec/pnp/wiki/concepts/boolean-circuits-and-ppoly.md` and `raw/milestone-06a-circuits-ppoly-snapshot.md`.
- **2026-12-21 | Ingest | P vs NP Baker–Gill–Solovay Relativization (`2b4a0ce`)** — Ingested verified Milestone 6b (`OracleDTM`, `exists_oracle_P_neq_NP`, `exists_oracle_P_eq_NP`, `baker_gill_solovay`) into `problems/custom-spec/pnp/wiki/obstructions/relativization-barrier.md` and `raw/milestone-06b-relativization-snapshot.md`.
- **2026-12-21 | Ingest | P vs NP Razborov–Rudich Natural Proofs (`2689d93`)** — Ingested verified Milestone 6c-1 (`fixSeed`, `PolyPRF`, `razborov_rudich_barrier`, `razborov_rudich_p_constructive`) into `problems/custom-spec/pnp/wiki/obstructions/natural-proofs-barrier.md` and `raw/milestone-06c1-natural-proofs-snapshot.md`.
- **2026-12-21 | Ingest | P vs NP Aaronson–Wigderson Algebrization (`013c8a3`)** — Ingested verified Milestone 6c-2 (`mleEval`, `mleOracle`, `prefixFalseDTM`, `exists_alg_collapse`, `exists_alg_separation`, `algebrization_barrier`; completes Phase 2) into `problems/custom-spec/pnp/wiki/obstructions/algebrization-barrier.md` and `raw/milestone-06c2-algebrization-snapshot.md`.
- **2026-12-21 | Ingest | P vs NP Tree-Like Resolution & `PHP_n` Lower Bound (`84f17de`)** — Ingested verified Milestone 7a (`TreeRes`, `treeRes_sound`, `phpCNF`, `phpCNF_unsat`, `treeRes_php_lower_bound`; opens Phase 3) into `problems/custom-spec/pnp/wiki/concepts/proof-complexity-resolution-php.md` and `raw/milestone-07a-resolution-php-snapshot.md`.

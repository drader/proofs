# Obstructions: Classic Complexity Barriers

Maps theoretical barriers from [[three-barriers]] to `src/Obstructions/`:

- **Zero-step blindness** (`[VERIFIED_IN_LEAN]` — `Obstructions.Sharpness.zero_step_ignores_input`): Proves a 0-step machine cannot distinguish any two inputs.
- **Relativization (Baker–Gill–Solovay)** (`[VERIFIED_IN_LEAN]` — `Obstructions.Relativization.baker_gill_solovay`, [[relativization-barrier]]): Formalizes oracle DTMs (`OracleDTM`, `InPOracle`, `InNPOracle`), proves `exists_oracle_P_eq_NP` via `univOracle` and `padDecider`, and proves `exists_oracle_P_neq_NP` via `bgsLang`, `bgsVerifier`, and `diagOracle`.
- **Natural Proofs (Razborov–Rudich)** (`[VERIFIED_IN_LEAN]` — `Obstructions.NaturalProofs.razborov_rudich_barrier`, [[natural-proofs-barrier]]): Formalizes truth-table largeness (`IsLarge`), `P`/`P/poly`-constructivity (`isPConstructive_implies_circuitConstructive`), circuit seed specialization (`fixSeed`), `PolyPRF`, and proves `razborov_rudich_barrier` and `razborov_rudich_p_constructive` (zero warnings).
- **Algebrization (Aaronson–Wigderson)** (`[VERIFIED_IN_LEAN]` — `Obstructions.Algebrization.algebrization_barrier`, [[algebrization-barrier]]): Formalizes the canonical multilinear extension (`mleEval`, `mleEval_boolean`, `mleEval_disjoint_or`), binary-encoded algebraic oracle (`mleOracle`), `2 * M.numStates`-state prefix wrapper (`prefixFalseDTM`, `inPOracle_of_embed_false`, `inNPOracle_of_embed_false`), and proves `exists_alg_collapse`, `exists_alg_separation`, and `algebrization_barrier` (zero warnings).

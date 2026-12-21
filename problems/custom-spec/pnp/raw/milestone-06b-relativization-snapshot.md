# Milestone 6b Audit Snapshot — Oracle DTMs & Baker–Gill–Solovay Relativization Barrier

- **Date:** 2026-12-21
- **Commit:** `2b4a0ce` (`Prove Baker-Gill-Solovay relativization barrier (P^O = NP^O and P^O ≠ NP^O)`)
- **Lean / Mathlib Version:** `v4.36.0`
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (zero errors, zero `sorry`s, zero escape hatches; 10 cosmetic `unusedSimpArgs`/`unusedVariables` linter warnings deferred for end-of-project cleanup)
- **Axioms (`Main.main_theorem_conditional`):** `[propext, Classical.choice, Quot.sound]`

## Modules & Verified Theorems

### `src/Obstructions/Relativization.lean` (`Obstructions.Relativization`)
- Oracle DTM model: `Oracle`, `OracleAction`, `OracleDTM`, `OracleConfig`, `stepOracle`, `runOracle`, `initOracleConfig`, `oracleAcceptsIn`, `oracleHaltsIn`, `OracleDecidesInTime`, `InPOracle`, `InNPOracle`, `PEqNPOracle`
- Query-tracking & oracle-agreement lemmas: `queriesOf`, `queriesOf_length_le`, `queriesOf_qlen_le`, `runOracle_agree`
- Effective enumeration of oracle machines: `pairNat`, `unpairNat` (`unpairNat_pairNat`), `encodeNatList`, `decodeNatList` (`decodeNatList_encodeNatList`), `encodeOracleDTM`, `decodeOracleDTM` (`decodeOracleDTM_encodeOracleDTM`), `enumTriple` (`enumTriple_surj`)
- **Separation (`P^O ≠ NP^O`):**
  - Unary length-existence language `bgsLang O` and explicit oracle verifier `bgsVerifier`
  - `bgsLang_inNPOracle : ∀ O, InNPOracle O (bgsLang O)`
  - Diagonalization construction: `allBitstrings`, `pickFreshBitstring` (`pickFreshBitstring_spec`), `freshLen` (`freshLen_spec`), `diagStep`, `diagStage`, `diagOracle`
  - **`exists_oracle_P_neq_NP : ∃ O : Oracle, ¬ PEqNPOracle O`**
- **Collapse (`P^O = NP^O`):**
  - Prefix-free query codec `encQuery` / `decQuery` (`decQuery_encQuery`) and well-founded universal oracle `univOracle` (`univOracle_encQuery`)
  - Explicit polynomial-time query-padding oracle machine `padDecider` (`padDecider_spec`)
  - **`exists_oracle_P_eq_NP : ∃ O : Oracle, PEqNPOracle O`**
- **Combined Barrier:**
  - **`baker_gill_solovay : (∃ O : Oracle, PEqNPOracle O) ∧ (∃ O : Oracle, ¬ PEqNPOracle O)`**

### `src/Obstructions/DeadEnds.lean` & `Tests/FiniteCases.lean`
- `DeadEnds.lean` imports `Obstructions.Relativization` and documents `baker_gill_solovay` as verified.
- 3 `#guard` checks in `Tests/FiniteCases.lean` verifying `decQuery_encQuery` round-trip and `bgsVerifier` acceptance/rejection on concrete witness pairs.

---
type: obstruction
problem: pnp
status: verified
lean_modules:
  - Obstructions.Relativization
  - Obstructions.DeadEnds
tags:
  - barrier
  - relativization
  - baker-gill-solovay
  - oracle-dtm
---

# Relativization Barrier (Baker–Gill–Solovay)

Kernel-verified formalization of the Baker–Gill–Solovay (1975) relativization barrier in `src/Obstructions/Relativization.lean` (`2b4a0ce`), proving that any proof technique that relativizes—i.e., remains valid when all Turing machines are granted black-box access to an arbitrary oracle `O : Bitstring → Bool`—cannot resolve `P` vs `NP`.

## Oracle Computation Model

- `Oracle := Bitstring → Bool`, `OracleAction`, and `OracleDTM` extend the zipper-tape model from [[dtm-and-complexity-classes]] with an explicit query buffer `qBuf : Bitstring` that accumulates bits and branches on `O qBuf`.
- Relativized complexity classes `InPOracle O L`, `InNPOracle O L`, and `PEqNPOracle O` mirror `InP`, `InNP`, and `PEqualsNP`.
- Query-locality lemma `runOracle_agree` proves that two oracles agreeing on all queries in `queriesOf M O t cfg` induce identical `t`-step runs, with `queriesOf_length_le` bounding query count by `t`.

## Verified Separation (`∃ O, P^O ≠ NP^O`)

- `bgsLang O` asks whether there exists `y` of length `x.length` with `O y = true`. An explicit oracle verifier `bgsVerifier` checks length equality and queries `O` directly, yielding `bgsLang_inNPOracle : ∀ O, InNPOracle O (bgsLang O)`.
- `encodeOracleDTM` / `decodeOracleDTM` (`decodeOracleDTM_encodeOracleDTM`) and `enumTriple` (`enumTriple_surj`) effectively enumerate all triples `(M, c, d)` of oracle machines and polynomial bounds.
- `diagStage` and `diagOracle` diagonalize against each `(M, c, d)` at exponentially spaced lengths `freshLen B c d` using `pickFreshBitstring_spec` (since `c * n^d + 1 < 2^n`), proving **`exists_oracle_P_neq_NP : ∃ O, ¬ PEqNPOracle O`**.

## Verified Collapse (`∃ O, P^O = NP^O`)

- Prefix-free query encoding `encQuery` / `decQuery` (`decQuery_encQuery`) and well-founded recursion on query length define `univOracle` (`univOracle_encQuery`), which decides bounded-time oracle-NP verification queries directly.
- An explicit 5-phase polynomial-time oracle machine `padDecider` (`padDecider_spec`) constructs the padded query `encQuery code cP dP x (K * (n + 1)^D)` and invokes `univOracle`, proving **`exists_oracle_P_eq_NP : ∃ O, PEqNPOracle O`**.
- Combining both yields **`baker_gill_solovay : (∃ O, PEqNPOracle O) ∧ (∃ O, ¬ PEqNPOracle O)`**.

## Related Pages

- [[classic-barriers]] — Index of verified and planned barrier formalizations in `src/Obstructions/`.
- [[three-barriers]] — Conceptual overview of Relativization, Natural Proofs, and Algebrization.
- [[boolean-circuits-and-ppoly]] — Companion Phase 2 milestone (`P ⊆ P/poly`).
- [[state]] — Live project roadmap and next active milestone (Natural Proofs).
- [[index]] — Full P vs NP wiki catalog.

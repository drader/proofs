---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Ground.SAT
tags:
  - sat
  - 3-sat
  - tseitin
  - encoding
  - verified-theorem
---

# Boolean Satisfiability (`CNF-SAT` & `3-SAT`)

This page compiles the verified propositional satisfiability formalization in `src/Theory/Ground/SAT.lean`.

## Syntax, Semantics & Finite Witnesses
- **Core types:** `Literal` (`var : Nat`, `neg : Bool`), `Clause := List Literal`, `CNF := List Clause`, `Is3CNF φ := ∀ c ∈ φ, c.length ≤ 3`.
- **Evaluation:** `evalLit`, `evalClause`, `evalCNF`, `Satisfiable`, `Satisfiable3CNF`.
- **Finite Witness Theorem (`satisfiable_iff_fin_assignment`):** A CNF formula `φ` is satisfiable iff it is satisfied by a finite `Bitstring` witness `w` of length `cnfMaxVar φ`. This is the exact semantic bridge needed to construct an `NP` witness for `ThreeSATLang`.

## Tseitin-Style Clause Splitting (`CNF-SAT` → `3-SAT`)
- `splitClause` recursively breaks any clause of length `≥ 4` using fresh auxiliary variables starting at `cnfMaxVar φ`.
- `to3CNF` applies `splitClause` across an entire CNF formula.
- **Verified properties:** `to3CNF_is3CNF` (every resulting clause has length `≤ 3`) and `to3CNF_equisat` (`Satisfiable φ ↔ Satisfiable (to3CNF φ)`).

## Prefix-Free Binary Encoding & `ThreeSATLang`
- `encodeNat` / `decodeNat` (unary `1^n 0`), `encodeLit` / `decodeLit`, `encodeList` / `decodeList`, `encodeClause`, `encodeCNF` / `decodeCNF`.
- **Round-trip & injectivity:** `decodeCNF_encodeCNF` and `encodeCNF_injective`.
- **Language:** `ThreeSATLang : DecisionLanguage := fun x => ∃ φ, encodeCNF φ = x ∧ Satisfiable3CNF φ`.
- Concrete verified examples: `sampleSat3CNF_in_ThreeSATLang` and `sampleUnsat3CNF_not_in_ThreeSATLang`, plus 4 `#guard` tests in `Tests/FiniteCases.lean`.

## Open Next Step (Milestone 4b)
- Construct a polynomial-time verifier DTM accepting `encodePair (encodeCNF φ) w` to prove `InNP ThreeSATLang`.

## Connections
- Designed to plug into [[karp-reductions-and-np-completeness]] and [[dtm-and-complexity-classes]].
- Grounded in [[cook-2000-clay]] and tracked in [[state]].

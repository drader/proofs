---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Ground.SATVerifier
tags:
  - np
  - 3sat
  - verifier
  - symdtm
---

# 3-SAT in NP (`Theory.Ground.SATVerifier`)

Kernel-verified proof that `ThreeSATLang` belongs to `NP` (`threeSAT_inNP : InNP ThreeSATLang`), constructed explicitly as a 126-state 8-symbol `SymDTM` verifier and compiled down to the canonical 3-symbol `Core.Defs.DTM` via [[symdtm-alphabet-compiler]].

## Architecture of `satVerifier`

The verifier operates on `encodePair x w`, where `x` is a candidate prefix-free binary encoding of a 3-CNF formula (from [[boolean-satisfiability-and-3sat]]) and `w` is a candidate truth assignment bitstring:

1. **Phase 0 (Separator Conversion & Rewind):** Scans the doubled prefix of `encodePair x w`, converts the `01` separator into the dedicated `.sep :: .sep` marker separating `x` from `w`, and rewinds to the start of `x`.
2. **CNF Outer Loop (`cnf_tag`):** Decodes `encodeCNF` clause by clause (`true` tag starts a clause, `false` tag terminates the formula and checks that the separator immediately follows).
3. **Clause Loop (`clause_tag`):** Enforces `Is3CNF` by tracking a 4-valued literal counter (`Fin 4`), rejecting any clause with 4 or more literals and rejecting any clause whose literals all evaluate to `false`.
4. **Literal Evaluation & Witness Shuttle (`eval_nat` / `skip_nat`):**
   - If the clause is already satisfied (`sat = true`), `skip_nat` scans past remaining literal variable indices without shuttling to `w`.
   - Otherwise, `eval_nat` consumes each unary `1` bit of `encodeNat v` by shuttling across `.sep :: .sep` to mark the next bit of `w` (`bitToMark`), reads the `v`-th bit on the terminating `0` bit (defaulting to `false` past the end of `w`), unmarks `w` back to clean `bitToSym` cells, and returns to the cursor.

## Verified Theorems

- `satVerifierTime_poly : PolyBound satVerifierTime` (`satVerifierTime n = 8 * (n + 1) ^ 2 + 32`).
- `satVerifier_correct` — Proves halting within `satVerifierTime (encodePair x w).length` and exact acceptance iff `x = encodeCNF φ` for some 3-CNF `φ` satisfied by `bitstringToAssignment w`.
- `threeSAT_inNP : InNP ThreeSATLang` — Transfers `satVerifier` to `Core.Defs.DTM` via `symDTM_inNP` using witness length bound `w.length ≤ x.length + 1` (since `cnfMaxVar φ ≤ (encodeCNF φ).length`).

## Relations

- Built on [[boolean-satisfiability-and-3sat]] and [[symdtm-alphabet-compiler]].
- First half of Cook–Levin (`NPComplete ThreeSATLang`), paired with [[karp-reductions-and-np-completeness]].
- Tracked in [[state]] and cataloged in [[index]].

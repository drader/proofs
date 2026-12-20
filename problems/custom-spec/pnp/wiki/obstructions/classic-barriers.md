# Obstructions: Classic Complexity Barriers

Maps theoretical barriers from [[three-barriers]] to `src/Obstructions/`:

- **Zero-step blindness** (`[VERIFIED_IN_LEAN]` — `Obstructions.Sharpness.zero_step_ignores_input`): Proves a 0-step machine cannot distinguish any two inputs.
- **Relativization (Baker–Gill–Solovay)** (`[CONJECTURE]` — planned): Formalize oracle DTMs and construct an oracle `A` with `P^A = NP^A` (e.g., TQBF/PSPACE-complete oracle) and an oracle `B` with `P^B ≠ NP^B` via diagonalization.

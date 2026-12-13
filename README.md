# SingFoli

A partial Lean 4 formalization of Zeyu Zeng, *A smooth singular foliation with no local finite-rank Lie algebroid realization* (December 12, 2026).

The project uses Lean 4.19.0 and Mathlib v4.19.0. Run `lake exe cache get` and then `lake build`.

- [Polynomial](SingFoli/Polynomial.lean) proves the division-free polynomial construction and the identities (5.1), (5.2), (5.7).
- [Coefficients](SingFoli/Coefficients.lean) defines the degree-two Chevalley–Eilenberg differential in truncated coordinates for §4.

Theorems A and B have not yet been verified end to end.

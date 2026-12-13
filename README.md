# SingFoli

A partial Lean 4 formalization of Zeyu Zeng, *A smooth singular foliation with no local finite-rank Lie algebroid realization* (December 12, 2026).

For the coefficient module $W_N=K[t_1,t_2]/(t_1^N,t_2^N)$ and the class $\alpha_1\wedge\alpha_2\wedge\beta\otimes 1$, the minimum kernel dimension of a killing extension is $N$. See [Rank.lean](SingFoli/Rank.lean) and the [coefficient proof](WeightArgument.md).

This is the monomial case of Theorem 4.1. The smooth Theorems A and B are not yet verified end to end.

## Reproduction

Use Lean 4.19.0 and Mathlib v4.19.0 as pinned here. Run `lake exe cache get`, `lake build`, and `lake env lean Audit.lean`.

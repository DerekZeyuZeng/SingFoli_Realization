# SingFoli

Lean 4 companion to Zeyu Zeng, *A smooth singular foliation with no local finite-rank Lie algebroid realization*, manuscript of December 12, 2026.

**Status.** This is a partial formalization. Lean checks the sharp Lie algebra obstruction for the monomial module, the smooth upper bound in Theorem B, and a concrete accumulation construction in a chart. The sharp **smooth** lower bound is open in this repository. A successful build does not establish Theorems A and B in full.

## Geometric statements

For every even $N\ge 2$, let $X_N$ be the eight fields of (5.3) on the product of eleven real coordinate lines. The smooth model uses the translated coordinates $x-p$. At the center $p$ the verified statements give

$$
\mu_p(\mathcal F_N)=8,\qquad 8\le r_p(\mathcal F_N)\le 8+N.
$$

- [SmoothSystem](SingFoli/SmoothSystem.lean) constructs the eight smooth fields and their structure functions. [SmoothOrigin](SingFoli/SmoothOrigin.lean) checks minimality and the zero values of all fields and structure functions at the center. [ChartMinimal](SingFoli/ChartMinimal.lean) derives the relation equations from the coordinate functions.
- [GeneratorRank](SingFoli/GeneratorRank.lean) proves that any other finite family generating the same smooth germs has at least eight members, by constructing a retraction of the comparison matrices.
- [SmoothBound](SingFoli/SmoothBound.lean) contains `global_frame`, `smooth_upper` and `smooth_rank_bounds`. One polynomial frame satisfies the smooth Lie algebroid equations at every point. The image condition is equality of the modules of smooth germs, including all smooth coefficient functions. [SmoothEval](SingFoli/SmoothEval.lean), [SmoothFrame](SingFoli/SmoothFrame.lean) and [Reindex](SingFoli/Reindex.lean) transfer the polynomial calculation to this frame.
- [ConcreteChart](SingFoli/ConcreteChart.lean) constructs a smooth, flat, compactly supported system with eight minimal generators at the origin and a nonzero flat annihilator. A local realization of rank $r$ would realize **every sufficiently large even model** at the origin with that same rank. The implication `chart_of_lower_bound` uses the missing sharp smooth lower bound as an explicit premise.

The definition [`Realizable`](SingFoli/Accumulation.lean) uses a local trivialization with a smooth anchor and skew structure functions satisfying the anchor and differentiated Jacobi equations. It requires equality of germ spans throughout a neighborhood. All statements about smooth rank here use that definition.

## The sharp obstruction

Let $A$ be a finite-dimensional abelian Lie algebra over a field $K$ of characteristic zero, and let $a,b,t$ be independent linear forms. For $N\ge1$ let

$$
W_N=K[t_1,t_2]/(t_1^N,t_2^N),\qquad
x\cdot w=(a(x)t_1+b(x)t_2)w,\qquad
\omega=a\wedge b\wedge t\otimes 1.
$$

Among the finite-dimensional surjections $\pi:H\twoheadrightarrow A$ for which $\pi^*\omega$ is a coboundary, the **least kernel dimension is exactly $N$**. At equality $H$ is nilpotent of class $N+1$, its commutator ideal is the kernel, and the subsequent nonzero lower central layers have dimension one.

- [Rank.lean](SingFoli/Rank.lean) contains `SingFoli.Koszul.minimum_kernel_dimension`, `rank_rigidity` and `eight_plus`. Independence is expressed by three test vectors. The least element is taken over concrete kernel dimensions.
- [Coefficients.lean](SingFoli/Coefficients.lean) defines exactness by the coefficient equations of the Chevalley–Eilenberg differential. Both indices range from zero to $N-1$.
- [Weight.lean](SingFoli/Weight.lean) proves the lower central series obstruction by eliminating cochain coefficients. The [proof note](WeightArgument.md) explains the normalization and descending induction.
- [Nilpotent.lean](SingFoli/Nilpotent.lean) proves Lemma 4.2 and the equality criterion. [Sharpness.lean](SingFoli/Sharpness.lean) constructs (4.2) and its primitive.

## How the other results fit together

| Manuscript | Lean source | Contents and hypotheses |
| --- | --- | --- |
| §§2–3 | [Jacobi](SingFoli/Jacobi.lean) | Insertion and deformation identities. For a minimal cover at a point leaf, the action and ternary cocycle descend to actual module quotients. `Presentation.obstruction` constructs the lift from a strict projective presentation and proves the pullback equation. |
| §5, (5.1)–(5.5) | [Polynomial](SingFoli/Polynomial.lean), [Anchors](SingFoli/Anchors.lean) | Division-free construction of $P$, the identities for $V$ and $F_j$, and the commutators and vertical Jacobiator for derivations of the rational polynomial ring in eleven variables. |
| Lemmas 5.1–5.2 | [Minimal](SingFoli/Minimal.lean), [Syzygy](SingFoli/Syzygy.lean) | Polynomial relations and the point leaf. A separate proof tests continuous relation coefficients on three lines. Truncated coefficient arrays give a product basis under regular-pair hypotheses. |
| Proposition 5.3 and Theorem B, lower bound | [Obstruction](SingFoli/Obstruction.lean), [FreeBound](SingFoli/FreeBound.lean), [Descent](SingFoli/Descent.lean), [FreeFiber](SingFoli/FreeFiber.lean) | `rank_of_free_presentation` proves $8+N\le r$ for strict free presentations of the same quotient, given a minimal eight-generator cover with zero reduced bracket and a syzygy map satisfying the four displayed identities in the theorem. Descent, the fiber dimensions, and independence of the three covectors are proved. |
| §6 | [Enlargement](SingFoli/Enlargement.lean), [PolynomialEnlargement](SingFoli/PolynomialEnlargement.lean) | The connection and bracket on the enlarged frame. The specialization to polynomial sections proves the terminal identity, anchor compatibility, Jacobi and equality of images for positive even $N$. |
| §7 | [Accumulation](SingFoli/Accumulation.lean), [Translation](SingFoli/Translation.lean) | Smooth gluing of fields and structure functions on a chart, flatness, preservation of realizations under translation and local rescaling. |
| §8 | [Accumulation](SingFoli/Accumulation.lean), [Stalk](SingFoli/Stalk.lean) | A nonzero flat annihilator, a leading-term test with a Taylor estimate as input, and the algebraic deductions from a nonzero divisible kernel, including ordinary finite-order reduction. |

## Remaining obligations

1. Construct the coefficient map on the actual smooth syzygies in Proposition 5.3. This requires the Taylor truncation and base change for the common annihilator, plus the scalar, action and Jacobiator identities of `rank_of_free_presentation`.
2. Construct the algebraic presentations of the common image over the smooth germ ring from the local frame data of `Realizable`. Together with the previous step this would give the lower bound $8+N\le r$ in the same setting as `smooth_upper`.
3. Use the lower bound in `chart_of_lower_bound`, then transport the compactly supported system to $S^{11}$ and compare the local definition with the manifold formulation of Theorem A.
4. The full relative strictification classification, derived factorization of §3.3, general homogeneous regular sequences in §4 and derived reduction of §8 are outside the checked results. In particular, ordinary reductions alone do not imply derived equivalences.

## Reproduce the checks

Lean and Mathlib are both pinned to v4.19.0. With Lean and Lake installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) collects the transitive axiom dependencies of every theorem in the imported project modules, including private and generated declarations. It fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. This checks proof dependencies. The table above records what the Lean statements actually assume.

The source PDF is identified by SHA-256 `0004b19c14cba4c531e3029f71d78e6c697543f35aa0b151713bdb322d7b2022`. It is not distributed here.

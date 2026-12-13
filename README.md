# SingFoli

Lean 4 companion to Zeyu Zeng, *A smooth singular foliation with no local finite-rank Lie algebroid realization*, manuscript of December 12, 2026.

**Scope.** This is a partial formalization. It proves the sharp Lie algebra obstruction for the monomial coefficient module. The smooth geometric statements of Theorems A and B still have open formalization steps. No claim about the validity of those remaining steps follows from a successful build.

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
| Proposition 5.3 and Theorem B, lower bound | [Obstruction](SingFoli/Obstruction.lean) | `rank_of_presentation` derives the bound $8+N$ for a projective strict presentation given the abelian eight-dimensional target fiber, test vectors, and the reduced coefficient map with its action and ternary identities. |
| §6 | [Enlargement](SingFoli/Enlargement.lean), [PolynomialEnlargement](SingFoli/PolynomialEnlargement.lean) | The connection and bracket on the enlarged frame. The specialization to polynomial sections tests the terminal identity, the anchor, Jacobi and equality of images for positive even $N$. |
| §7 | [Accumulation](SingFoli/Accumulation.lean), [ChartMinimal](SingFoli/ChartMinimal.lean) | Smooth gluing of fields and structure functions on a chart, flatness and equality of local smooth germ spans. The eleven-dimensional conditional theorem uses the coordinate data of translated involutive systems and a local rank bound. |
| §8 | [Accumulation](SingFoli/Accumulation.lean), [Stalk](SingFoli/Stalk.lean) | A nonzero flat annihilator, a leading-term test with a Taylor estimate as input, and the algebraic deductions from a nonzero divisible kernel, including ordinary finite-order reduction. |

## Remaining obligations

1. Construct the reduced coefficient map for the actual smooth germ ring. This includes Taylor truncation, the regularity and base-change steps for the common annihilator, and the equivariance and normalization required by `rank_of_presentation`.
2. Relate the smooth local frame definition in §7 to the algebraic presentations in §3, including the identification of the fiber dimension with the bundle rank. Transport the rational polynomial identities and enlarged frame to smooth sections. These are the missing links for the geometric rank equality in Theorem B.
3. Instantiate the chart theorem with those translated smooth models and transport the compactly supported fields to $S^{11}$. This is required for Theorem A.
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

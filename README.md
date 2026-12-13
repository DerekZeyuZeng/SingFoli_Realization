# SingFoli

Lean 4 companion to Zeyu Zeng, *A smooth singular foliation with no local finite-rank Lie algebroid realization*, manuscript of December 12, 2026.

**Main results.** Lean checks Theorems A and B in the local frame formulation of a Lie algebroid. The actual smooth germ ring, the smooth rank lower bound, the sphere construction and the reductions in Proposition 8.1 are included. Some auxiliary results of the paper remain outside the formalization.

## Theorem A

[SphereModel.theorem_A](SingFoli/TheoremA.lean) gives eight smooth tangent vector fields on the unit sphere in real Euclidean 12-space, global smooth bracket coefficients and a point $o$ with

$$
\mu_o(\mathcal F)=8,\qquad
\forall r\in\mathbb N,\quad\neg\mathrm{MRealizable}(X,r,o).
$$

[SphereClosure](SingFoli/SphereClosure.lean) proves that any two elements of the smooth germ span have their Lie bracket in that span at every point. The theorem gives both the relation criterion for minimality and the lower bound on the size of every finite generating family.

[ConcreteChart](SingFoli/ConcreteChart.lean) and [TheoremB](SingFoli/TheoremB.lean) glue rescaled copies of the polynomial models in disjoint balls. A realization near the limit point would bound the realizing ranks of a whole tail. [SphereChart](SingFoli/SphereChart.lean), [SphereField](SingFoli/SphereField.lean) and [SphereBracket](SingFoli/SphereBracket.lean) transport the compactly supported construction through a stereographic chart and extend by zero near the pole. [SphereFrame](SingFoli/SphereFrame.lean), [SphereSpan](SingFoli/SphereSpan.lean) and [SphereRank](SingFoli/SphereRank.lean) pull back any proposed realization.

## Theorem B

[SmoothModel.theorem_B](SingFoli/TheoremB.lean) treats every even $N\ge 2$ and any translated center $p$ of the eleven-dimensional coordinate space. For the eight polynomial fields of (5.3),

$$
\mu_p(\mathcal F_N)=8,\qquad r_p(\mathcal F_N)=8+N.
$$

- [SmoothSystem](SingFoli/SmoothSystem.lean) constructs the fields. [SmoothOrigin](SingFoli/SmoothOrigin.lean) proves minimality and the zero values of the fields and structure functions at the center. [GeneratorRank](SingFoli/GeneratorRank.lean) proves the comparison with every finite generating family.
- [PolynomialWitness](SingFoli/PolynomialWitness.lean) provides one global frame of rank $8+N$ using rational polynomial derivations and structure coefficients before evaluation. The same polynomials work at every point. [SmoothBound](SingFoli/SmoothBound.lean) extracts the upper bound.
- [SmoothGerm](SingFoli/SmoothGerm.lean) uses the subring of germs having representatives smooth on a neighborhood of zero. [GermFrame](SingFoli/GermFrame.lean) turns a local realizing frame into a strict presentation with the same anchor image over this ring. [FrameModel](SingFoli/FrameModel.lean) verifies the bracket identities on arbitrary sections from the frame equations.
- [SmoothResidue](SingFoli/SmoothResidue.lean) proves Proposition 5.3 by [a direct finite jet argument](JetArgument.md). [FrameBound](SingFoli/FrameBound.lean) combines this with the Lie algebra obstruction. The theorem `smooth_lower` has only the parity and size conditions on $N$ and the proposed smooth realization as hypotheses.

## Proposition 8.1

[SmoothGerm.proposition_8_1](SingFoli/Proposition8.lean) compares the stalk of the counterexample with a free, realizable germ in the stereographic chart. [SphereModel.sphere_with_reductions](SingFoli/StalkBaseChange.lean) uses the same chart system for the geometric obstruction and the homological statements. The dense choice of directions forces every entry of every germ relation to be flat at the accumulation point.

The stalk $F$ is not finitely presented. Nevertheless the fixed cover $R^8\to F$ gives, for $R_j=R/\mathfrak m^j$ and every $j\ge1$,

$$
R_j^8\xrightarrow{\ \sim\ } F\otimes_R^{\mathbf L}R_j,\qquad
\operatorname{Tor}^R_i(F,R_j)=0\quad(i>0).
$$

[ReductionTower](SingFoli/ReductionTower.lean) states the comparisons on resolutions in both variables, including quasi-isomorphisms of complexes over $R_j$. [FlatAnchor](SingFoli/FlatAnchor.lean) proves the anchor and bracket vanish in the ordinary reductions. [FlatExample](SingFoli/FlatExample.lean) checks the comparison germ given by the eight commuting fields in the last paragraph of §8. The [proof note](StalkArgument.md) explains the use of Rolle's theorem and the action of a quadratic form on the kernel.

## Meaning of realization

[Realizable](SingFoli/Accumulation.lean) and [MRealizable](SingFoli/SphereRank.lean) quantify over a single frame on a neighborhood. They require smooth anchors and skew structure functions, anchor compatibility, the differentiated Jacobi equations and equality of the **smooth germ modules at every point** of the neighborhood. Equality of pointwise tangent spans would be a weaker condition. The sphere version uses Mathlib's tangent bundle, manifold derivative and Lie bracket.

This is the local description obtained by trivializing a vector bundle. The project does not separately formalize the equivalence with an abstract category of Lie algebroids or sheaves. The smooth germ modules are represented by functions modulo eventual equality, or by sets of representatives invariant under that equality.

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
| Proposition 5.3 and Theorem B, lower bound | [GermRelation](SingFoli/GermRelation.lean), [GermModel](SingFoli/GermModel.lean), [SmoothResidue](SingFoli/SmoothResidue.lean), [Obstruction](SingFoli/Obstruction.lean), [FreeBound](SingFoli/FreeBound.lean) | Smooth syzygy equations, equivariant quotient onto the truncated monomial module, ternary cochain formula, descent and sharp lower bound. |
| §6 | [Enlargement](SingFoli/Enlargement.lean), [PolynomialEnlargement](SingFoli/PolynomialEnlargement.lean) | The connection and bracket on the enlarged frame. The specialization to polynomial sections proves the terminal identity, anchor compatibility, Jacobi and equality of images for positive even $N$. |
| §7 | [Accumulation](SingFoli/Accumulation.lean), [Translation](SingFoli/Translation.lean) | Smooth gluing of fields and structure functions on a chart, flatness, preservation of realizations under translation and local rescaling. |
| §8 | [DenseModel](SingFoli/DenseModel.lean), [FlatKernel](SingFoli/FlatKernel.lean), [DerivedStalk](SingFoli/DerivedStalk.lean), [BaseChange](SingFoli/BaseChange.lean) | Dense directions, vanishing mixed jets, division of relations, failure of finite presentation and ordinary and derived reductions. |

## Scope

The main proofs use the monomial case of §4 and a finite jet proof in §5. They do not rely on a formalization of the full relative strictification classification in §2, the derived factorization in §3.3, arbitrary homogeneous regular sequences in §4 or the full smooth common-annihilator calculation in Lemma 5.2. The rank-five pointwise comparison of Remark 7.1 remains outside the results above. In §8 compatibility is expressed by fixed covering maps and naturality on complexes. The project does not construct a separate category of inverse systems.

## Reproduce the checks

Lean and Mathlib are both pinned to v4.19.0. With Lean and Lake installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) collects the transitive axiom dependencies of every theorem in the imported project modules, including private and generated declarations. It fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. This checks proof dependencies. The table above records what the Lean statements actually assume.

For a separate local kernel replay after the build, run `lake env lean --run Replay.lean`. [Replay.lean](Replay.lean) starts with external imports alone and rechecks the project declarations from the compiled modules, excluding unsafe and partial code. The CI workflow runs the source build, axiom audit and kernel replay.

The source PDF is identified by SHA-256 `0004b19c14cba4c531e3029f71d78e6c697543f35aa0b151713bdb322d7b2022`. It is not distributed here.

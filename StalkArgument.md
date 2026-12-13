# Finite reductions at the accumulation point

Write $R$ for the smooth germ ring in the stereographic chart at the accumulation point, $\mathfrak m$ for the kernel of evaluation there, and $R_j=R/\mathfrak m^j$. The chart fields define a map to real derivations of $R$. Let $F$ be its image and $\Omega$ its kernel, so the presentation is

$$
0\longrightarrow\Omega\longrightarrow R^8
\xrightarrow{\ p\ }F\longrightarrow 0.
$$

The goal is to compare the reductions of $p$ at all positive orders. The key is one element $q\in\mathfrak m$ acting invertibly on $\Omega$.

## Vanishing of the jets of relations

[DenseDirections](SingFoli/DenseDirections.lean) chooses unit vectors $v_n$ having every unit vector as a subsequential limit. The centers are $x_n=2^{-(n+1)}v_n$ with indices starting at zero. The local minimality of the models implies that every coefficient $g$ of a relation vanishes at $x_n$ for all sufficiently large $n$.

Put $H_d(x,u)=D^dg(x)[u,\ldots,u]$. At order zero we have zeros of $H_0(t v_n,v_n)$ at $t=2^{-(n+1)}$. Suppose we have zeros of $H_d(t v_n,v_n)$ at some $0<t\le 2^{-(n+1)}$ for all sufficiently large $n$. For every unit vector $u$, pass to a subsequence with $v_n\to u$. Continuity gives $H_d(0,u)=0$. Now apply Rolle's theorem on the segment from zero to the chosen zero. This produces zeros with the same bounds at order $d+1$.

To recover the mixed jets, use the commuting derivations $D_u$ on smooth germs. For each $u,v$ the polynomial in $s$

$$
\varepsilon\bigl((D_u+sD_v)^{d+1}g\bigr)
$$

vanishes identically. Its linear coefficient is $(d+1)\varepsilon(D_u^d D_v g)$. Iterating this argument proves that every mixed derivative at the origin vanishes. This proof uses [RadialRolle](SingFoli/RadialRolle.lean), [RadialGerm](SingFoli/RadialGerm.lean), [Polarization](SingFoli/Polarization.lean), [MixedJets](SingFoli/MixedJets.lean) and [DenseModel](SingFoli/DenseModel.lean).

## Division and finite presentation

Choose a linear isomorphism $L$ to Euclidean space and put $q(x)=\|Lx\|^2$. All flat smooth functions $g$ satisfy $g(x)=o(\|x\|^d)$ at zero for every $d$. Induct on $d$ using the mean value estimate on the ball of radius $\|x\|$, applied also to functions with values in spaces of linear maps.

It follows that the extension of $g/q^j$ by zero has zero derivative at zero. To prove full smoothness, induct on differentiability order simultaneously for all $j>0$. For a fixed vector $v$ the derivative is

$$
D_v(g/q^j)=(D_v g)/q^j-(g/q^{2j}) D_v(q^j).
$$

At zero each term vanishes. The induction applies to $g$ and $D_v g$, and finite dimensionality allows one to test differentiability of the derivative by evaluating on fixed vectors. See [FlatDecay](SingFoli/FlatDecay.lean), [FlatQuotient](SingFoli/FlatQuotient.lean) and [FlatDivision](SingFoli/FlatDivision.lean).

Dividing a relation entrywise by $q$ gives another relation. Multiplication by $q$ is injective by continuity, so $q$ acts bijectively on $\Omega$. The nonzero flat annihilator from the gluing construction gives $\Omega\ne0$. Since $\Omega=\mathfrak m\Omega$, Nakayama's lemma excludes finite generation of this kernel, hence finite presentation of $F$. The ordinary reduction maps of $p$ are isomorphisms for every $j$.

[FlatKernel](SingFoli/FlatKernel.lean) proves these assertions. [FlatPowers](SingFoli/FlatPowers.lean) and [FlatAnchor](SingFoli/FlatAnchor.lean) show that $X(f)\in\mathfrak m^j$ and $[X,Y]\in\mathfrak m^j F$ for $X,Y\in F$ and $f\in R$. This shows directly why the reduced anchor and bracket vanish.

## Derived comparison

The element $q^j$ acts invertibly on $\Omega$ and annihilates $R_j$. For a projective resolution $P$ of $R_j$, multiplication by $q^j$ on $P$ lifts the zero map. After tensoring with $\Omega$, it is an isomorphism in each degree and zero in the homotopy category. Thus $\Omega\otimes_R P$ is contractible. Tensoring the displayed presentation with $P$ gives a short exact sequence of complexes because its terms $P_n$ are flat. The resulting map

$$
R^8\otimes_R P\longrightarrow F\otimes_R P
$$

is a quasi-isomorphism. These maps are natural in $P$, including for chain maps lifting the transition maps $R_{j+1}\to R_j$. See [TorVanishing](SingFoli/TorVanishing.lean), [TorComparison](SingFoli/TorComparison.lean), [TorNaturality](SingFoli/TorNaturality.lean) and [DerivedStalk](SingFoli/DerivedStalk.lean).

For a comparison in complexes of $R_j$-modules, resolve the first variable instead. [AugmentedResolution](SingFoli/AugmentedResolution.lean) splices a resolution of $\Omega$ with the projective module $R^8$ in degree zero. Extension of scalars kills multiplication by $q^j$, so the positive-degree part is acyclic and the differential into degree zero vanishes. [AugmentedComparison](SingFoli/AugmentedComparison.lean) and [BaseChange](SingFoli/BaseChange.lean) prove that the lift of $p$ on any two projective resolutions becomes a quasi-isomorphism after base change. [ReductionTower](SingFoli/ReductionTower.lean) combines the comparisons for all orders.

[FlatExample](SingFoli/FlatExample.lean) constructs the comparison germ from the eight commuting fields $\exp(-1/z^2)\partial_{u_i}$, extended by zero on $z=0$. The map from $R^8$ is injective because the multiplier is nonzero off that hyperplane. This system is realizable in rank eight. [Proposition8](SingFoli/Proposition8.lean) gives the comparisons for both systems with the same free source.

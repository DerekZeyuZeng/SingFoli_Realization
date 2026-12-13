# Finite jets for the obstruction in Proposition 5.3

This proof constructs the required quotient directly on smooth relations. It avoids computing the entire common annihilator by flat base change. In particular, the map uses only finitely many derivatives of the fourth coefficient of a relation.

## One block

Let $R$ be the ring of smooth real germs at the origin in the eleven coordinates of §5. In one block write

$$
p=x^2,\quad q=y^2,\quad d=pb-qa,\quad
E=p\partial_a+q\partial_b.
$$

For a relation among the eight fields, its first three coefficients vanish, and its fourth coefficient $f$ satisfies

$$
df\in(p^N,q^N)
$$

in each block. These assertions are [kernel_equations and kernel_factor](SingFoli/GermRelation.lean). The proof uses coordinate functions to detect a zero derivation.

Let $\tau:R\to\mathbb R$ be linear and vanish on the ideal $(x,y,a,b)$. Denote the normalized differential operator by

$$
D_{ijm\ell} =
\frac{\partial_x^i\partial_y^j\partial_a^m\partial_b^\ell}
{i!\,j!\,m!\,\ell!},
\qquad C_{ijm\ell}(f)=\tau(D_{ijm\ell} f).
$$

Use zero for negative indices. Applying $C_{ijm\ell}$ to $df$ for $0\le i,j<2N$ gives

$$
C_{i-2,j,m,\ell-1}(f)=C_{i,j-2,m-1,\ell}(f).
$$

The terms in the truncation ideal disappear because not enough derivatives can hit $x^{2N}$ or $y^{2N}$. There are two useful vanishing regions.

1. If $i+2m<2(N-1)$ and $j<2N$, use the recurrence at $(i+2,j,m,\ell+1)$. This decreases $m$ by one and preserves $i+2m$. When $m=0$ or $j<2$ the other side vanishes.
2. If $j<2(N-1)$ and $i<2N$, use the recurrence at $(i,j+2,m+1,0)$ to obtain $C_{ijm0}(f)=0$.

[JetBlock](SingFoli/JetBlock.lean) proves both statements uniformly in $\tau$. In particular they apply to $h\mapsto\tau(rh)$ for every $r\in R$.

## Selecting the coefficients

For $0\le u<N$ put

$$
D_u=D_{2u,\,2N-2,\,N-1-u,\,0}.
$$

Every proper coordinatewise subindex of this index lies in one of the vanishing regions. In the normalized Leibniz formula for $D_u(rf)$, any term that differentiates $r$ therefore vanishes after applying $\tau$. Thus

$$
\tau(D_u(rf))=\tau(r D_u f).
$$

For $u>0$, the $p\partial_a$ term of $E$ contributes $(N-u)\tau(D_{u-1}f)$. The recurrence at $(2u,2N-2,N-u,1)$ converts the $q\partial_b$ term to one further copy of $\tau(D_{u-1}f)$. At $u=0$ both terms vanish. This proves

$$
\tau(D_u Ef)=
\begin{cases}
0 & u=0,\\
(N-u+1)\tau(D_{u-1}f)&u>0.
\end{cases}
$$

For $V=\sum_{j=0}^{N-1}(pb)^j(qa)^{N-1-j}$ only the term $(qa)^{N-1}$ survives the test with zero $b$-degree, giving $\tau(D_u V)=\delta_{u0}\tau(1)$. See [JetEdge](SingFoli/JetEdge.lean) and [JetNormalize](SingFoli/JetNormalize.lean).

## The two blocks and the fiber

Write $\varepsilon$ for evaluation at the origin. Operators in one block preserve the other block's relation, and $\varepsilon D^{(1)}_u$ kills the coordinate ideal of block two. Applying the preceding formulas twice gives

$$
L_{uv}(f)=\varepsilon D^{(1)}_u D^{(2)}_v f,\qquad
L_{uv}(rf)=\varepsilon(r)L_{uv}(f).
$$

Consequently $L$ on fourth coefficients factors through $K/\mathfrak mK$. The two horizontal actions are the weighted shifts just computed. The remaining anchors differentiate in $z,s_1,s_2$ with coefficients in $\mathfrak m$. These derivatives preserve both relations, so the other six actions vanish. The Jacobiator on the first three frame elements has fourth coefficient $V_1V_2$ and maps to the origin basis vector.

Set $w_u=N!/(N-u)!$. In ordinary monomial coordinates the map is

$$
\sigma([k])=\sum_{0\le u,v<N}
\frac{L_{uv}(k_U)}{w_u w_v}\,t_1^u t_2^v
\ \in\ \mathbb R[t_1,t_2]/(t_1^N,t_2^N).
$$

The two actions now multiply by $t_1,t_2$. The image contains $1$ and is stable under both actions, proving surjectivity. The ternary cochain maps to $\alpha_1\wedge\alpha_2\wedge\beta\otimes 1$ on all triples.

[JetPair](SingFoli/JetPair.lean), [JetResidue](SingFoli/JetResidue.lean) and [WeightedGrid](SingFoli/WeightedGrid.lean) supply the calculations. [SmoothResidue](SingFoli/SmoothResidue.lean) specializes them to smooth germs. [FrameBound](SingFoli/FrameBound.lean) gives both the quotient construction and its use against an arbitrary strict frame with the same image.

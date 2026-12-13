# A coefficient proof of the monomial obstruction

This note explains the proof in [Weight.lean](SingFoli/Weight.lean).
The notation follows §4 of *A smooth singular foliation with no local finite-rank Lie algebroid realization*.

Let $N\ge 1$, let $W_N=K[t_1,t_2]/(t_1^N,t_2^N)$, and write $a,b,t$ for
the pullbacks of $\alpha_1,\alpha_2,\beta$ to the source Lie algebra $H$.
We work in characteristic zero. Fix $X,Y,Z$ with

$$
\begin{pmatrix} a(X)&a(Y)&a(Z)\\ b(X)&b(Y)&b(Z)\\ t(X)&t(Y)&t(Z) \end{pmatrix}
=\begin{pmatrix} 1&0&0\\ 0&1&0\\ *&*&1 \end{pmatrix}.
$$

The action of $v$ is multiplication by $a(v)t_1+b(v)t_2$. Set
$I=\ker a\cap\ker b$, $A=\mathrm{ad}_X$, $B=\mathrm{ad}_Y$, $c=[X,Y]$.
Since $a,b$ kill brackets, $[H,H]\subseteq I$.
We prove that $d u=a\wedge b\wedge t\otimes 1$ forces $\gamma_{N+1}H\ne0$.

## Normalization

Write $u_{ij}$ for the coefficient of $t_1^it_2^j$, with $0\le i,j<N$.
An index below zero always gives zero. For each $j$, define a linear form
$f_{ij}$ by descending recursion, with arbitrary top value $f_{N-1,j}$ and

$$
f_{i-1,j}=u_{ij}(X,-)+f_{ij}\circ A,\qquad 1\le i<N.
$$

One may take the top value to be zero. The Lean cochain is a total array
with no equations imposed outside the truncated square. The auxiliary
recursion uses the unconstrained value $u_{N,j}(X,-)$ at the top.
No identity for that coefficient is needed.

On $v,w\in I$ the components of $u-df$ used in the proof are

$$
\begin{aligned}
P_{ij}(v)&=u_{ij}(X,v)+f_{ij}(Av)-f_{i-1,j}(v),\\
Q_{ij}(v)&=u_{ij}(Y,v)+f_{ij}(Bv)-f_{i,j-1}(v),\\
R_{ij}(v,w)&=u_{ij}(v,w)+f_{ij}([v,w]).
\end{aligned}
$$

In particular $P_{ij}=0$ for $i>0$. In Lean, the definitions of $P,Q,R$
are evaluated directly. Their recurrences follow by expanding the original
cochain equation and applying Jacobi to cancel the correction terms.
For indices in range one obtains

$$
\begin{aligned}
R_{i-1,j}(v,w)&=R_{ij}(Av,w)+R_{ij}(v,Aw)-P_{ij}([v,w]) &&(i>0),\\
R_{i,j-1}(v,w)&=R_{ij}(Bv,w)+R_{ij}(v,Bw)-Q_{ij}([v,w]) &&(j>0),\\
Q_{i-1,j}(v)-P_{i,j-1}(v)&-R_{ij}(c,v)+P_{ij}(Bv)-Q_{ij}(Av)
=\delta_{i0}\delta_{j0}t(v).
\end{aligned}
$$

## A simultaneous descending induction

Suppose $\gamma_{N+1}H=0$. Give $v\in I\cap\gamma_{m+1}H$ and
$w\in I\cap\gamma_{n+1}H$ indices $m,n$. This uses Mathlib's convention
that the entire Lie algebra has index zero. Prove the following simultaneously,
in descending order of $i+j$.

- If $m+n>i+j$, then $R_{ij}(v,w)=0$.
- If $m>i+j$, then $P_{ij}(v)=Q_{ij}(v)=0$.

For $R$, apply the first recurrence at $(i+1,j)$ whenever $i+1<N$.
All terms vanish by induction because $A$ raises the index by one and
$[v,w]$ has index at least $m+n+1$. At the right edge apply the second
recurrence at $(i,j+1)$. At the upper corner, $m+n>2N-2$ forces at least
one argument to vanish.

For $Q$, use the last equation at $(i+1,j)$ and the normalization of $P$.
At the right edge $m>i+j$ forces $v=0$. For $P$ it remains to treat $i=0$.
Use the last equation at $(0,j+1)$, with the same vanishing of $v$ at the
upper edge. The last equation at $(0,0)$ on $Z$ now has left side zero
because $c,AZ,BZ$ are commutators. Its right side is one.

## Dimension and sharpness

Apply this nonvanishing result to a nilpotent subalgebra of least dimension
still surjecting onto the abelian target. Its existence and the strict drops
in the lower central series are proved in [Nilpotent.lean](SingFoli/Nilpotent.lean).
This gives $\dim\ker\pi\ge N$ and rigidity in the equality case.
[Sharpness.lean](SingFoli/Sharpness.lean) constructs the extension and primitive
of (4.2). [Rank.lean](SingFoli/Rank.lean) expresses the conclusion as a least
element of the set of kernel dimensions.

The two straight edges of the truncated square are used in the induction.
The argument here does not establish the bound for arbitrary homogeneous
regular sequences.

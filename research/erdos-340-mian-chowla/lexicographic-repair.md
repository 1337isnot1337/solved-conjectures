# Chronological repair for a fixed seed

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

Fix any Sidon set $P\subseteq[1,L]$ with $k$ elements. For every sufficiently large prime $p$, there is a translated cyclic Ruzsa set $S$ in $[1,M]$, where $M=p(p-1)$, with the following property. Start with $P$ and apply the exact Sidon acceptance rule to the available marks $V=S\cap(2L,M]$ in increasing order. Call the result $T$. Then $\lvert T\rvert\gg_P p$, and all but $O_P(p)$ omitted positions in $[C_PM^{7/8}\log M,M]$ have actual earlier witnesses in $T$. Each late exception is outside $S$ and lies in an explicit collection of algebraic loci. The acceptance rule in this construction tests only the available marks, so the proof needs a separate witness argument for positions outside $S$.

## Protected available marks

Write the CRT components after undoing the translation as $(r,s)=(z\bmod(p-1),z-\tau\bmod p)$ for each integer $z$. For $z\in P$ put $t_z=g^r$ and define
```math
D_z(U)=(U+s_z)^2-4t_z U .
```
We choose $\tau$ so that every $D_z$ has two distinct nonzero roots over the algebraic closure and all these roots are pairwise distinct. A zero root would give $s_z=0$, and a repeated root would give $s_z=t_z$. For distinct $z,z'$, the difference of the two monic quadratics has a linear coefficient independent of $\tau$ and constant term $(z-z')(z+z'-2\tau)$. If the linear coefficient vanishes, a common root is possible at just one $\tau$. Otherwise a common root must be a linear function $u=a\tau+b$ of $\tau$. Substitution into $D_z(u)$ is a nonzero polynomial of degree at most two. Its quadratic coefficient is $(a-1)^2$, and if $a=1$ the linear coefficient is $-4t_z$. This excludes only $O(k^2)$ choices of $\tau$. Let $\mathcal D$ be the resulting set of $2k$ roots.

Let $W_2$ be the set of vertices in two-element conflict edges of the [fixed-prefix construction](fixed-prefix-coverage.md). It has $O_P(1)$ elements. Call an available mark protected if it is outside $W_2$ and every $D_z(u)$ is a quadratic nonresidue, where $u$ is its field coordinate. Every protected mark is kept by the restricted scan. A collision with three distinct available marks and one $z\in P$ has form $z=b+c-a$, where $a>b,c$ because $z<b,c$. If the scan rejects its current mark due to such a collision then $a$ is the current mark. The field coordinates of $b,c$ have sum $u+s_z$ and product $t_z u$. Their existence requires $D_z(u)$ to be a square or zero. Two-element conflicts cannot reject a protected mark by its exclusion from $W_2$.

The resulting $T$ meets every rejected available mark's conflict-graph neighborhood. The actual rejection involves at least one earlier retained available mark, since there are no singleton conflict edges. The maximum degree in the conflict graph is $O_P(1)$, so $\lvert T\rvert\gg_P\lvert V\rvert\gg_P p$. The chronological scan gives an earlier witness for every rejected available mark.

## Protected witnesses for outsiders

For $x\notin S$, write $(r,s)$ for its CRT components and $t=g^r$, so $s\ne t$. In the [ordered pair chart](seed-sensitivity.md#ordered-witness-pairs-modulo-the-ambient-length) the field coordinates of a witness are
```math
u,\qquad v=T_{s,t}(u)=t\frac{s-u}{t-u},\qquad w=uv/t.
```
The Möbius map $T_{s,t}$ is an involution, since $(u-t)(v-t)=t(t-s)$, and $w$ is invariant under interchanging $u,v$.

Define exceptional parameters as follows. Discard $s=0$, $s\in\mathcal D$ and $t\in\mathcal D$. For any $\alpha,\beta\in\mathcal D$ discard the equations
```math
(s+\alpha)^2=4\alpha t,qquad
\alpha\beta-t(\alpha+\beta)+ts=0,qquad
s=\alpha+\beta(t-\alpha)/\alpha.
```
The first two families and the third have at most $O_P(1)$ values of $s$ for each nonzero $t$. The rule $t\in\mathcal D$ adds $O_P(p)$ parameter pairs. Since the CRT conversion and $r\mapsto t$ are bijective, there are only $O_P(p)$ exceptional integers $x$.

For a nonexceptional $x$, the finite zero sets of all the $3k$ rational functions $D_z(u),D_z(v),D_z(w)$ are disjoint, simple, and avoid $0,s,t$. For the first family this is the choice of $\tau$ and the exceptional rules. For the second family, the preimage of a root $\alpha$ is $T_{s,t}(\alpha)$. The second displayed equation excludes coincidence with a root in the first family. For the third family, the preimages are the two roots of $u^2-(s+\alpha)u+\alpha t$. The first displayed equation excludes repeated roots. Distinct $\alpha$ give disjoint preimages because they are distinct values of $w$. The third displayed equation excludes a preimage in the first family. It excludes overlap with the second family as well, since $w$ is invariant under the involution. The zeros of that quadratic avoid $0,s,t$, using $\alpha t\ne0$ and $s\ne t$. Poles of every $D_z(v)$ and $D_z(w)$ occur with even orders.

Use the indicator of a quadratic nonresidue, $(1-\lambda(d))/2$ away from zeros, where $\lambda$ is the quadratic character. Remove all zero parameters in this expression, at a cost of $O_P(1)$ terms. Expand the product of the $3k$ indicators for the three marks, and the Fourier series of a positive interval $J$ for each of the ordered coordinates. The empty product and constant frequencies contribute
```math
2^{-3k}(p+O_P(1))\lvert J\rvert^2/M^2.
```
Every other complete character sum is $O_P(\sqrt p)$. For nonzero additive frequency, the additive part has a simple pole as in the pair chart. With both additive frequencies zero and a nonempty product of quadratic characters, choose a zero from one selected rational function. Its valuation in the argument of a primitive multiplicative character is $(p-1)/2$ modulo $p-1$, since no other selected function vanishes there and the factors $u,v$ are units there. This rules out the multiplicative exceptional case. The empty product with a nontrivial multiplicative frequency is the earlier pair-chart case. The number and orders of additive poles and the number of distinct multiplicative zeros and poles are bounded in terms of $P$, which suffices for the complete character bounds. The total rectangle error is therefore $O_P(\sqrt p(\log M)^2)$. [Cochrane and Pinner, §1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

Take $J=[5x/8,3x/4]$. The negative term belongs to $[x/4,x/2]$ over the integers, and all three terms precede $x$. For $x\ge C_PM^{7/8}\log M$ the positive main term dominates the total error. In fact the number of unordered witnesses satisfying all the quadratic conditions tends to infinity uniformly in the nonexceptional range. The witnesses are disjoint by their role-separated intervals, so omitting the $O_P(1)$ witnesses intersecting $W_2$ leaves protected witnesses. Those marks survive the scan. This proves coverage of every sufficiently late outsider except in the displayed exceptional loci, and the scan already accounts for the omitted marks in $S$.

## An exceptional curve with a genuine loss of protection

For a single prescribed $z$, write its quadratic as $D(U)=(U-\alpha)(U-\beta)$. The curve
```math
s=\alpha+\beta-\alpha\beta/t
```
makes the involution swap the two roots whenever $D(t)\ne0$. On this curve
```math
D(v)=\frac{D(t)D(u)}{(u-t)^2}.
```
If $D(t)$ is a nonresidue, $D(u)$ and $D(v)$ cannot both be nonresidues. A separable monic quadratic takes nonresidue values at $(p+O(1))/2$ field elements. To see this, complete its square, and count the $p-1$ solutions to $y^2=(t-a)^2-d$ for $d\ne0$ by factoring the difference of squares. Hence this obstruction occurs at $\Omega(p)$ parameter pairs, even before checking the integer ordering.

The failure concerns sufficient protection from all possible earlier conflicts, which is stronger than survival in the lexicographic repair. Some unprotected marks are accepted because one of their conflict partners was rejected earlier. The remaining step is to track that interaction on the exceptional loci. Even complete coverage above the cutoff would leave the actual scan below it to be matched.

# Positive integer totals in short intervals of multiples

Let $r\ge3$, $s=r+1$, $m=2s$, $D=2r+1$, $F=\sum_{i=1}^s u_i^{r+1}v_i^r$ and $Y=X^{1/D}$. Fix $\delta>0$ and take $X$ sufficiently large in terms of $r,\delta$. Suppose $q=p^h\le Y^{2-\delta}$, $h\ge2$, $p\nmid 2r(r+1)$, and

```math
C_{r,\delta}X(q/Y^2)^{m/(m+1)}\le H\le X .
```

There are $\gg_r Y^m H/(Xq)$ positive integer tuples with $X<F<X+H$ and $q\mid F$, all of whose coordinates are units at $p$. Each individual powerful summand can lie between $X/(2s)$ and $3X/s$, with all coordinates comparable to $Y$. There are at least $\gg_{r,\epsilon}Y^{2-\epsilon}H/(Xq)$ **distinct integer totals** among these tuples. The theorem places actual positive sums in a prescribed real interval and progression. The step from an interval down to a prescribed single multiple of $q$ remains open.

### Counting the Fourier terms that can contribute

Write $K_j(\xi)$ for the torus transform of $F=0$ at $p^j$. For $j\ge2$ it is supported on all-unit coordinates when $\xi$ is primitive at $p$. Let $Q=p^j$. For any $M\ge1$,

```math
\sum_{0<\|\xi\|_\infty\le M}^{\rm primitive}|K_j(\xi)|
 \ll_{r,\epsilon} Q^{m/2-1} M^m+Q^{m/2+\epsilon}M^{m-2}.
```

To see this, use the [exact formula](zero-fibre.md) in terms of $T_j$ and $T_{j-1}$. At either modulus $e=p^k$, let $b(w)$ count signed unit pairs of coordinates up to $M$ in absolute value with monomial $H_i^{r+1}L_i^r=w\pmod e$. Multiplicative Parseval and the [centered fourth-moment calculation](incomplete-prime-powers.md) give

```math
\sum_w b(w)^2\ll_{r,\epsilon}M^4/e+e^\epsilon M^2.
```

The first term bounds the principal character. The remaining character bound holds even for intervals longer than $e$. Splitting the signed intervals at zero changes only the constant. Fix all but two pairs, keeping the reference pair $s$ among the fixed ones. For fixed choices of roots of the other fixed ratios in the definition of $T_k$, the two remaining roots have prescribed sum. For any value of one monomial there are at most $2r$ choices of its root, and then the other root, hence the other monomial, is determined. Reversing their roles gives the same bound. The resulting bipartite relation counted with multiplicities has bounded row and column sums. Its count against the two copies of $b$ is $O_r(\sum b(w)^2)$ by Cauchy–Schwarz. The fixed roots have boundedly many choices because $p\nmid 2r$ and the root coordinates are units. Consequently $\sum T_k(\xi)\ll_r M^{m-4}(M^4/e+O_{r,\epsilon}(e^\epsilon M^2))$. Substituting both levels into the signed formula proves the bound.

### Summing the frequencies in a real shell

Put $w=H/X$. Choose a compact positive patch around a point on $F=1$ with equal monomial values, using the angular cutoff and inner shell mollification from the [balanced interval construction](balanced-intervals.md). This gives a weight between zero and one, supported in the desired scaled shell and coordinate ranges, with integral $\gg_r w$. Its Fourier transform is bounded by

```math
C_{r,L}(1+|z|)^{-(m+1)/2}(1+w|z|)^{-L}
```

for arbitrarily large fixed $L$. The surface-measure argument there requires nonzero Gaussian curvature. Here each two-variable Hessian block is invertible on the patch. If $B=\nabla^2F$, Euler's identities give $\nabla F^\mathsf{T}B^{-1}\nabla F=DF/(D-1)\ne0$, so the tangent restriction is nondegenerate. This verifies the needed curvature also for the mixed products.

Apply Poisson summation on the modulus-$`q`$ lattice. The zero frequency contributes $\gg_r Y^m w/q$ by the [unit zero-fibre size](zero-fibre.md). With $T=Y/q$, the other terms have prefactor $T^m$ and the Fourier bound evaluated at $T\xi$. For primitive frequencies insert the two preceding count bounds on dyadic shells of radius $M\ge1$. With $k=m$ or $m-2$, the dyadic sum of $M^{k-(m+1)/2}(1+wTM)^{-L}$ is $O_r((wT)^{-k+(m+1)/2})$. Both powers before the cutoff are positive since $m\ge8$. Bounding $1+TM$ below by $TM$ gives total primitive error

```math
O_{r,\epsilon}\left(q^{m/2-1}w^{-(m-1)/2}
   +q^{m/2+\epsilon}T^2 w^{-(m-5)/2}\right).
```

For $\xi=p^\nu\eta$ with $\eta$ primitive and $\nu<h$, smooth lifting supplies $K_h(\xi)=p^{\nu(m-1)}K_{h-\nu}(\eta)$. Replacing $q,T$ by $q/p^\nu,Tp^\nu$ therefore adds a prefactor $p^{-\nu}$. Both bounds sum geometrically while $h-\nu\ge2$. For $h-\nu=1$, the trivial first-level transform bound $O_r(p^{m-1})$ gives error $O_r(p^{m-h}w^{-(m-1)/2})$, absorbed in the first term since $h\ge2$. Nonzero vectors divisible by $q$ similarly give $O_r(q^{-1}w^{-(m-1)/2})$.

Compared with the zero frequency, the first error is small by choosing the constant in the width condition large. For the second the ratio is then $O_{r,\epsilon}(q^\epsilon(q/Y^2)^{(m-1)/(m+1)})$; the fixed power margin in $q\le Y^{2-\delta}$ absorbs this on choosing $\epsilon$ small. This proves the tuple count for sufficiently large $X$. For each fixed integer total, choose the first $m-2$ coordinates in $O_r(Y^{m-2})$ ways. The remaining monomial value is determined and positive. The divisor bound gives $O_{r,\epsilon}(Y^\epsilon)$ choices for its two factors. Dividing gives the claimed number of distinct integer totals.

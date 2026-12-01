# The prime-factor count at the square-root scale

For a primary pseudoperfect $n$ let $k=\omega(n)$. Write $L=\log\log X$ and let $n$ range over $[X,2X]$. For each fixed $\lambda>0$ different from one, consider the lower tail $k\le2\lambda L$ if $\lambda<1$, and the upper tail $k\ge2\lambda L$ if $\lambda>1$. The number of solutions in the corresponding tail is

```math
 \ll_\lambda \sqrt X\,L^3(\log X)^{-I(\lambda)},\qquad
 I(\lambda)=1-\lambda+\lambda\log\lambda .
```

There is also a shrinking relative window. For each fixed $A>0$ there is a constant $c_A$ such that at most $O_A(\sqrt X/L^A)$ solutions in the segment satisfy

```math
 |\omega(n)-2L|\ge c_A\sqrt{L\log L}.
```

These are absolute counting bounds. An asymptotic distribution among actual solutions would require lower bounds on their number.

## Transfer from complementary divisors

The earlier tail bound allows us to omit $O_B(\sqrt X/(\log X)^B)$ solutions and assume $k\le C_B L$, for any fixed $B$. Put $K=1+\lceil C_B L\rceil$. The divisors of each such solution have successive ratios at most $K$. There is a factorization $n=de$ in which both factors are in $[\sqrt X/K,K\sqrt{2X}]$. Since $n$ is squarefree, $\omega(d)+\omega(e)=k$. In either tail at least one of the two factors lies in the analogous tail at $\lambda L$. For each eligible factor the spacing in its unique residue class for $n$ modulo the square of that factor allows at most $1+K^2$ solutions. [Divisor spacing, coverage and the discarded tail](full-support-count.md)

For $Y=K\sqrt{2X}$ and $z>0$, the ordinary Selberg–Delange moment estimate gives

```math
 \sum_{d\le Y}z^{\omega(d)}\ll Y(\log Y)^{z-1}.
```

The implicit constant may be taken uniform for $z$ in any fixed compact subinterval of the positive real line. This is the case of the modulus one in Fouvry and Tenenbaum, immediately following equation (10.1). [Fouvry–Tenenbaum, p. 44](https://tenenb.perso.math.cnrs.fr/PPP/BV.pdf#page=44)

Take $z=\lambda$. In the specified lower or upper tail one has $z^{\omega(d)}\ge z^{\lambda L}$. Also $\log Y\asymp\log X$. The number of eligible factors is thus at most a constant times $K\sqrt X\exp[-I(\lambda)L]$. Multiplying by $1+K^2$ proves the first bound when $B>I(\lambda)$. For the shrinking window choose $B=2$ and use $z=1\pm c_A\sqrt{\log L/L}/2$. Both choices stay in a fixed compact interval. The expansion $I(1+h)=h^2/2+O(|h|^3)$ yields an exponent $-(c_A^2/8+o(1))\log L$, which absorbs $L^3$ and yields the second assertion on taking $c_A^2/8>A+3$.

Even a substantial improvement to the fixed tails leaves the region $k\sim2\log\log X$. The [largest-prime estimate](large-final-prime.md) gives another restriction on a putative collection of square-root order. Neither restriction proves the existence or finiteness of such solutions. [Full Erdős question](README.md)

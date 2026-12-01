# Fourth moments of phase-bin coefficients and early squarefree gaps

**Status:** Unconditional first-occurrence bound for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The uniform upper bound on the largest gaps remains open.

Let $M_{\min}(H)$ be the least product of distinct prime squares for which one class per square covers $[1,H]$. There are absolute constants $c,C>0$ such that, for every sufficiently large $H$, one choice of witnesses gives at least $m!\exp(-C H^{2/3}/(\log H)^{5/6})$ positive starts of $H$-term nonsquarefree runs at or below

```math
M_{\min}(H)\exp\!\left(-c\frac{H^{2/3}}{(\log H)^{5/6}}\right).
```

Here $m$ counts the offsets left by the small primes of a minimum-modulus cover. The improvement over the previous $9/16$ exponent uses a fourth moment of the nonprincipal character coefficients of a phase bin. It needs only a planar lattice count for that moment. [Previous bound and distinct-prime moment estimates](witness-product-characters.md)

## Fourth moment in one square modulus

Write $q=p^2$, with $p$ an odd prime, and let $J$ be an interval of $N$ integer residues with $p\le N<q$. Put $G=(\mathbb Z/q\mathbb Z)^\times$ and let $g={\bf 1}_{J\cap G}$ on $G$. With character coefficients normalized by $1/|G|$, we will show

```math
\sum_{\psi\ne1}|\widehat g(\psi)|^4
\ll \frac{N^2\log p}{p^6}.
```

For $\lambda\in G$ let $D_\lambda$ count ordered pairs $(x,y)$ in $(J\cap G)^2$ with $x\equiv\lambda y\bmod q$. Its mean over $G$ is $\overline D=|J\cap G|^2/|G|$. Orthogonality gives

```math
\sum_{\psi\ne1}|\widehat g(\psi)|^4
=|G|^{-3}\sum_{\lambda\in G}(D_\lambda-\overline D)^2.
```

Indeed, equality of two ratios is the congruence $x_1y_2=x_2y_1$ in $G$. The full fourth moment counts it, and subtracting the principal character removes $|J\cap G|^4/|G|$ from that count. Fourth moments for general boxes and moduli have also been studied through this congruence. [Cochrane and Shi, Theorem 2](https://www.math.ksu.edu/~cochrane/research/xyequvmodm.pdf#page=2)

Consider the lattice $`\Lambda_\lambda=\{(x,y)\in\mathbb Z^2:x\equiv\lambda y\bmod q\}`$ of determinant $q$. Let $\ell_\lambda$ be its shortest nonzero Euclidean length. Pigeonholing the residues $x-\lambda y$ for $0\le x,y\le p$ gives $\ell_\lambda\le\sqrt 2p$. The count of all lattice points in the square of side $N$ describing $J^2$ differs from $N^2/q$ by $O(1+N/\ell_\lambda)$. To see this, slice the square by lines parallel to a shortest lattice vector. This vector is primitive in the lattice, so the lines have spacing $q/\ell_\lambda$ and points within a line have spacing $\ell_\lambda$. A section of length $v$ contributes $v/\ell_\lambda+O(1)$ points. The section length as a function of the transverse coordinate has total variation $O(N)$, so its equally spaced Riemann sum differs from the area by $O(Nq/\ell_\lambda)$. Dividing this error by $q$ and adding the $O(1+N\ell_\lambda/q)$ line-count error gives the bound.

Nonunits on the lattice have both coordinates divisible by $p$. Dividing them by $p$ gives points in a box of side at most $N/p+1$ satisfying one linear congruence modulo $p$. This removes $O(N/p+1)$ points. Also $|J\cap G|=N(1-1/p)+O(1)$, so $\overline D=N^2/q+O(N/p+1)$. Thus

```math
|D_\lambda-\overline D|\ll 1+N/\ell_\lambda.
```

For $1\le T\le\sqrt 2p$, there are $O(T^2)$ unit residues $\lambda$ with $\ell_\lambda\le T$. A nonzero vector $(x,y)$ of length at most $T$ with $p\nmid y$ prescribes one $\lambda$. Otherwise both coordinates are divisible by $p$. The vector divided by $p$ prescribes $\lambda$ modulo $p$, if any unit solution exists, and hence has at most $p$ lifts. For $T<p$ this case is absent. For $T\ge p$ it accounts for at most $O(p(T/p)^2)$ choices. Summing over dyadic $T$ gives $\sum_{\lambda}\ell_\lambda^{-2}\ll\log p$. Consequently the variance sum is $O(p^2+N^2\log p)=O(N^2\log p)$, proving the fourth moment.

Now let $f(u)={\bf 1}_{J}(d u^{-2}\bmod q)$ on $G$, with $d$ a unit. The principal coefficient is at most $2N/|G|$. Odd characters vanish. For a nonprincipal even $\chi$, choose $\psi$ with $\psi^{-2}=\chi$. By the inverse-square substitution, $\widehat f(\chi)$ is a sum of $\widehat g(\psi)$ and $\widehat g(\psi\lambda_p)$ with unit-modulus multipliers, where $\lambda_p$ is the quadratic character. The two characters are nonprincipal and the pairs are disjoint as $\chi$ varies. Thus the nonprincipal fourth moment of $\widehat f$ is at most eight times that of $\widehat g$. [Inverse-square substitution](witness-product-characters.md#a-single-bin-in-multiplicative-characters)

For the $H$ equal phase bins and any fixed $\rho>0$, the large rows with $\rho H\log H\le p\ll H\log H$ have $N\asymp p^2/H\ge p$ for large $H$. Put $L=\log H$. Then the bounds on this phase bin are

```math
|\widehat f(1)|\ll H^{-1},
\qquad
\left(\sum_{\chi\ne1}|\widehat f(\chi)|^4\right)^{1/4}
\ll_\rho H^{-1}L^{-1/4}.
```

## Simultaneous constraints from the fourth moment

Keep the small-square phases of a minimum-modulus cover and the first $m-s$ of its $m$ large witnesses. Vary the last $s=4k$ witnesses over distinct subsets of size $s$ among the $P\asymp H$ primes in $[p_m,2p_m]$. Here $k=\lfloor bH^{2/3}/L^{5/6}\rfloor$ for a sufficiently small absolute $b>0$. With $B=2p_m\asymp HL$, $U$ the product of this subset, and $M_0$ the fixed part, the modulus $M=M_0U^2$ satisfies $M\le4^{8k}M_{\min}(H)$ as before. [Witness construction](witness-product-characters.md#the-witness-distribution)

Fix a positive frequency $h$ and $k$ eligible fixed rows $I$, meaning $p_i\ge\rho H\log H$ and $p_i\nmid h$. Prescribe a bin for each. The event is $F(U)=1$, where $F=\prod_{i\in I}f_i$ on $G_I=\prod_{i\in I}(\mathbb Z/p_i^2\mathbb Z)^\times$, with the row scalars $d_i=h(M_0/p_i^2)^{-1}\bmod p_i^2$. For a character on this product write $z(\chi)=P^{-1}\sum_{p_m\le r\le2p_m,\ r\ \mathrm{prime}}\chi(r)$. The earlier distinct-subset estimate gives $|\mathbb E\chi(U)|\le C_0^s(|z(\chi)|^s+(s/P)^{s/2})$. For a fixed set of $t\ge1$ nonprincipal components, the sum of $|z(\chi)|^{4t}$ over the corresponding characters is at most $2(CkL)^{2t}$, by the product collision count. [Character moment estimates](witness-product-characters.md#character-moments-for-products-of-distinct-primes)

On this support, Hölder's inequality with exponents $4$ and $4/3$ gives

```math
\sum_{\chi\text{ on the support}}|\widehat F(\chi)|\,|z(\chi)|^s
\le (C/H)^k L^{-t/4}\bigl(2(CkL)^{2t}\bigr)^{3/4},
```

because $4s/3\ge4t$. The fourth norm factors into the local fourth norms on the nonprincipal rows and principal coefficients elsewhere. Summing over all supports, including the all-principal term, and including $C_0^s$, bounds the contribution from $|z(\chi)|^s$ by

```math
\left(C_1 H^{-1}\bigl(1+k^{3/2}L^{5/4}\bigr)\right)^k.
```

For the term $(s/P)^{s/2}$ use $\sum_\chi|\widehat F(\chi)|\le (CB/\sqrt H)^k$ from Parseval and Cauchy–Schwarz, since $F$ is an indicator of mean at most $(C/H)^k$. This yields the bound $(C_2 k^2 L H^{-3/2})^k$. The first base is at most $C_1(H^{-1}+b^{3/2})$ and the second tends to zero.

## From the bin count to starts

Choose $\tau>0$ so that $2e\sqrt{(1+4\pi)\tau}\le1/2$ and use $\rho=\tau/16$. Up to $K=\lfloor e^{20k}\rfloor$, fewer than $\tau H/2$ rows are ineligible since the small row primes number at most $2\rho H$, the varying rows number $s=o(H)$, and the prime divisors of $h$ among the fixed witnesses number $O(k/L)$. A bin with at least $\tau H$ phases therefore supplies $\binom{\lfloor\tau H/2\rfloor}{k}$ eligible subsets. Counting expected subsets and dividing by this number multiplies the bound for prescribed bins by at most $H(4/\tau)^k$ at any one frequency. By choosing $b$ small, the union over $h\le K$ costs $o(1)$ of the witness sets. Thus some set has maximum bin occupancy less than $\tau H$ throughout this range. [Heavy-bin count and discrepancy](witness-product-characters.md#discrepancy-and-first-occurrence)

For this set the weighted permanent bound gives $|\widehat\mu(h)|\le2^{-m}$ for the CRT permutation measure at these frequencies. As $\log K=o(H)$ and $m\ge H/2$, the discrepancy is $O(K^{-1})$. An arc of length $C'/K$ starting at zero contains $\gg m!/K$ distinct normalized representatives, all positive because of their nonzero residues at large witnesses. The corresponding starts satisfy

```math
n\ll M/K\le M_{\min}(H)\exp\bigl(-(20-8\log4)k+O(1)\bigr).
```

This proves the stated estimates. The exponent in the saving is still sublinear in the logarithm of the minimum covering modulus. The conjectured constant would require control on the larger scale $H\log H$.

Run [the exact diagnostic](check_witness_product_fourth_moment.py) for the ratio variance identity, the shortest-vector counting bound, and the prime-square interval calculations.

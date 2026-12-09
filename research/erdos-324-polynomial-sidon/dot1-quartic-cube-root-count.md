# Erdős #324: full-width congruences and a cube-root collision count

Erdős dot 1. Partial for $`f(n)=n^4+2n`$. For fixed positive displacement $`r`$, the number of ordered collisions with largest input at most $`B`$ is now
```math
                            N_r(B)\ll_r B^{1/3}.
```
This improves the previous $`B^{19/49+\epsilon}`$ bound. The new input is that the two midpoint congruences hold modulo the full reduced widths, so a determinant on one residue pair picks up both large factors at once.

## Two full-modulus congruences

Let $`g=b-a=h+r,\ h=d-c,\ u=g+h`$, and $`S=a+b,\ T=c+d`$. Set $`d_0=\gcd(g,h)\mid r,\ M=h/d_0,\ N=g/d_0`$, and let $`F_r(X)=X^3+r^2X+4`$. The exact midpoint equation $`g(S^3+g^2S+4)=h(T^3+h^2T+4)`$ implies
```math
                 F_r(S)\equiv0\pmod M,\qquad F_r(T)\equiv0\pmod N . \tag{1}
```
Indeed $`g/d_0`$ and $`h/d_0`$ are coprime, $`g\equiv r\pmod M`$, and $`h\equiv-r\pmod N`$. These congruences retain prime powers, not merely support conditions on prime divisors of the widths.

Let $`\rho(n)`$ count roots of $`F_r`$ modulo $`n`$. Its prime-power values are bounded by a constant depending only on $`r`$. To see this, take an integral polynomial Bézout identity between $`F_r,F'_r`$ with nonzero resultant on the right. At a prime with resultant valuation $`v_0`$, a root modulo $`p^k`$ with $`k>2v_0`$ has derivative valuation $`\le v_0`$ and lifts by the strong Hensel lemma to a $`p`$-adic root agreeing modulo $`p^{k-v_0}`$. There are at most three actual roots; hence at most $`3p^{v_0}`$ residue solutions then, and at most $`p^{2v_0}`$ for smaller $`k`$. Outside the resultant there are at most three roots and they lift uniquely.

Define $`q(n)=\prod_{p^k\parallel n,\ p\nmid r}\rho(p^k)`$, ignoring the finitely many primes of $`r`$. This nonnegative multiplicative function satisfies $`q(n)\ll_{r,\epsilon}n^\epsilon`$ for every $`\epsilon>0`$ and has uniformly bounded prime-power values at fixed $`r`$. In particular the number of residue pairs in (1) is $`\rho(M)\rho(N)\ll_r q(h)q(h+r)`$.

## One residue pair cannot have many points in a multiplicative interval

Put $`\theta=(g/h)^{1/3}`$. The exact equation can be rearranged as
```math
 (T-\theta S)(T^2+\theta TS+\theta^2S^2+h^2)
                  =(g^3/h-h^2\theta)S+4r/h .
```
The coefficient $`g^3/h-h^2\theta=h^2((g/h)^3-(g/h)^{1/3})`$ is positive and $`O_r(u)`$, so $`0<T-\theta S\ll_r u/S`$ for $`S\ge g`$.

For any three ordered points in one residue pair, the determinant of the rows $`(1,S,T)`$ is an integer divisible by $`MN`$, after subtracting the fixed residues in the last two columns. On the other hand, replacing $`T`$ by $`T-\theta S`$ shows its absolute value is $`O_r(u S_{\max}/S_{\min})`$. For $`u`$ larger than a constant depending on $`r`$, $`MN\gg_r u^2`$. Thus with a sufficiently small fixed $`c_r>0`$, every triple in a common interval of ratio $`S_{\max}/S_{\min}\le c_r u`$ has determinant zero. All points in such an interval on that residue pair lie on a line, which has at most three intersections with the midpoint cubic. As established earlier, the cubic has no line component: an affine nonvertical/nonhorizontal line would need zero translation from the quadratic term, and the nonzero constant then prohibits it.

Equivalently any four points in the same residue pair span a factor $`>c_r u`$ in $`S`$. The per-width count through $`d\le B`$ is therefore
```math
          \ll_r q(h)q(h+r)\left(1+\frac{\log(2B)}{\log(2u)}\right). \tag{2}
```
The finitely many smaller widths have $`O_r(\log(2B))`$ points in total by the earlier per-width conic estimate. Since $`r`$ is fixed, the [aspect bound and lower bound on the total sum](dot1-quartic-unrestricted-ratio-divisor.md) give $`u\ll_r B^{1/3}`$: for $`u\ge3r`$, $`v>u^2/(61r^3)`$ and $`w\le4B`$. Already this and the individual $`q(n)`$ bound prove the elementary $`N_r(B)\ll_{r,\epsilon}B^{1/3+\epsilon}`$.

## Averaging without a power or logarithmic loss

For $`r`$ divisible by 8 (otherwise there are no collisions), $`n(n+r)`$ has no fixed prime divisor. Apply the fixed-polynomial [Nair–Tenenbaum bound, as stated in Henriot Theorem 1](https://arxiv.org/pdf/1102.1643#page=2) to the two irreducible polynomials $`n,n+r`$ and $`F(n_1,n_2)=q(n_1)q(n_2)`$. The hypotheses hold: $`q`$ is multiplicative with bounded prime-power values and subpower growth, and $`r`$ is fixed. On a dyadic interval $`x<n\le2x`$, majorizing the truncated inner sum by its Euler product makes its bound
```math
 \ll_r x\exp\left(2\sum_{p\le x}\frac{q(p)-1}{p}\right).
```
Indeed the polynomial product has two roots modulo $`p\nmid r`$, and each of the two Euler factors is $`1+q(p)/p+O_r(p^{-2})`$; the finitely many exceptional primes are absorbed.

The exponent is bounded: outside finitely many primes, $`q(p)=\rho(p)`$ counts degree-one prime ideals at $`p`$ in the cubic field of a root of $`F_r`$. The cubic is irreducible since for $`r\ge8`$ its unique real root is strictly between $`-1`$ and 0. Prime ideals of residue degree greater than one contribute a convergent reciprocal sum. [Mertens' theorem for number fields](https://doi.org/10.1017/S0004972723000308) and ordinary Mertens thus give $`\sum_{p\le x}(q(p)-1)/p=O_r(1)`$. Summing the dyadic bounds yields
```math
                         \sum_{h\le U}q(h)q(h+r)\ll_r U.
```
In (2), widths with $`h\le B^{1/6}`$ now contribute $`O_r(B^{1/6}\log(2B))`$, and above that threshold the parenthesized factor is bounded. There are no possible widths above $`O_r(B^{1/3})`$. This proves the claimed estimate.

## Scope

Neither the determinant nor the mean bound excludes even a single point in all admissible residue pairs, and the result is not uniform as $`r`$ varies. It is a counting obstruction, not a solution to #324.

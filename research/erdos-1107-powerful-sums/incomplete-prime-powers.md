# Short positive boxes at odd prime-power moduli

Let $r\ge3$, $s=r+1$, and $q=p^h$ with $p$ an odd prime and $h\ge2$. Let $1\le H\le q$ be an integer. Write $N_d(a)$ for the number of tuples $1\le u_i,v_i\le H$ with all coordinates prime to $p$, $\gcd(u_1,\ldots,u_s)=1$, and $\sum u_i^{r+1}v_i^r\equiv a\pmod d$. For $d=p$ we keep the very same intervals. With $\kappa=2^{1-r}$ one has, uniformly in $p,h,a,H$,

```math
\left|N_q(a)-\frac p q N_p(a)\right|
\ll_{r,\epsilon} H^{2s-2}q^\epsilon
\left(\frac Hq + \min\{1,(H^{-1}+q/H^r)^{\kappa(s-2)}\}\right).
```

In particular, if $H\ge q^{\gamma_r+\eta}$ with $\eta>0$ fixed and $\gamma_3=3/7$, $\gamma_r=(2+(r-1)2^{1-r})^{-1}$ for $r\ge4$, then each residue has $\gg_r H^{2s}/q$ representations for sufficiently large $q$. The discrepancy above is smaller than the main term by a power of $q$. Both prime and exponent can vary. This lifts a positive short box through all the powers of an odd prime, including primes dividing $r(r+1)$.

### Centering the unit distribution

Insert Möbius inversion for the gcd of the first coordinates. The divisor $k$ is prime to $p$ and rescales the frequency by the unit $k^{r+1}$. For a divisor $d=p^j$ of $q$, put $U=\lfloor H/k\rfloor$, $V=H$ and

```math
A(t)=\sum_{u\le U,\ v\le V}^{p\nmid uv}e_d(t u^{r+1}v^r).
```

The notation above sums over positive variables with $p\nmid uv$. Subtract from the product-residue histogram its total mass distributed uniformly among the units of $d$. By multiplicative Parseval its squared norm is

```math
\frac1{\varphi(d)}\sum_{\chi\ne1}
    |X_U(\chi^{r+1})|^2|X_V(\chi^r)|^2,
\qquad X_B(\psi)=\sum_{b\le B}\psi(b).
```

Cochrane and Shi's Theorem 1 bounds the normalized fourth moment over nonprincipal characters by $O_\epsilon(d^\epsilon B^2)$ for every interval length $B$. The unit group is cyclic, so the maps taking characters to their two indicated powers have bounded fibers. On characters with both powers nonprincipal, Cauchy–Schwarz gives $O_{r,\epsilon}(d^\epsilon UV)$. For each of the $O_r(1)$ exceptional nonprincipal characters exactly one power is principal. On the other use Pólya–Vinogradov at its conductor, at most $d$. Its conductor is a positive power of $p$, so passing to modulus $d$ leaves its values even on multiples of $p$ unchanged. Division by $\varphi(d)\ge 2d/3$ gives a total $O_{r,\epsilon}(d^\epsilon H^2)$. [Cochrane–Shi, Theorem 1](https://www.math.ksu.edu/~cochrane/research/xyequvmodm.pdf)

For $j\ge2$ the uniform distribution on units has additive transform zero at every primitive frequency, by the Ramanujan sum. Additive Parseval for the centered histogram therefore gives

```math
\frac1d\sum_{t\bmod d}^{*}|A(t)|^2\ll_{r,\epsilon}d^\epsilon H^2.
```

### The interval Weyl bound with units removed

For $d\ge H$ and $t$ a unit, hold $u$ fixed. The unrestricted $v$ sum has reduced denominator $d$ and the classical Weyl bound $O(H^{1+\epsilon}D^\kappa)$, with $D=d^{-1}+H^{-1}+d/H^r$. Subtract the sum over $p\mid v$. If $p>H$ it is empty. If $j\le r$, its modulus is at most $H/p\le H d^{-\kappa}$ since $r\kappa\le1$. For $j>r$ its denominator is $d/p^r$ and its length is $\lfloor H/p\rfloor$. The three terms in its Weyl bound are at most a constant times $p^rD$. The length factor $1/p$ absorbs $p^{r\kappa}$. Consequently

```math
|A(t)|\ll_{r,\epsilon}UH^{1+\epsilon}
 \min\{1,(H^{-1}+d/H^r)^\kappa\}.
```

For $d<H$ use $|A(t)|\le UH$. The orthogonality terms of conductor $1$ and $p$ sum to $(p/q)N_p(a)$ after Möbius inversion. For the terms of each higher conductor $d$, bound $s-2$ factors by the applicable supremum and the remaining two by the centered second moment. There is a factor $d/q$ from additive normalization. Summing $d/q$ over $d<H$ costs $O(H/q)$, and summing it over the other divisors costs $O(1)$ since these are powers of a single prime. Summing $k^{-(s-2)}$ costs a constant. This proves the estimate after reducing the exponent used for the intermediate epsilon losses.

### Size of the main term

When $H<p$ and $H\ge q^{\gamma_r+\eta}$ we have $H\ge p^{2\gamma_r+2\eta}$. The [prime estimate](incomplete-prime-fibres.md) then gives $N_p(a)\gg_r H^{2s}/p$ uniformly, since the entire box already consists of units. For $H\ge p$, choose the first two $u$ coordinates coprime to each other and to $p$. There are $\gg H^2$ possibilities uniformly: Möbius inversion gives leading density $(1-1/p)^2\prod_{\ell\ne p}(1-\ell^{-2})$ over primes $\ell$, with error $O(H\log(2H))$. Choose the other coordinates of the first $s-2$ pairs freely among units. For the last two pairs use full residue blocks of length $p$. Every residue is a sum of two nonzero residues in at least $p-2$ ordered ways. Each nonzero monomial value has exactly $p-1$ unit pairs producing it, because $(u,v)\mapsto(tu,t^{-1}v)$ multiplies the monomial by $t$. The last two pairs thus contribute $\gg H^4/p$ for every choice of the first pairs. The direct upper bound $N_p(a)\ll_r H^{2s}/p$ for $H\ge p$ follows by covering the box with complete blocks and using the same uniform monomial distribution. For $H<p$ the prime estimate gives this upper bound also in the range used here.

The resulting main term is comparable to $H^{2s}/q$. Its relative error from the first term is $O(q^\epsilon/H)$, and the power saving for the second term follows from the [same exponent calculation as for primes](incomplete-prime-fibres.md). Natural integer size for the balanced box is $H^{2r+1}$, larger than the moduli reached here.

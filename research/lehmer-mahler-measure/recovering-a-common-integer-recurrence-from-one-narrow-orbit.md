# Recovering a common integer recurrence from one narrow orbit

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$, $`L=\ln p`$, $`n=\lceil\log_2p\rceil`$, and $`K=\lceil e^{\sqrt L}\rceil`$. Write $`[y]_p`$ for the least absolute representative of $`y`$. Count the starting values in the whole field, including zero, by

```math
 N=\#\{h:\ |[hx^i]_p|\le p/(2K)\text{ for each }0\le i\lt n\}.
```

At every sufficiently large prime, if even one nonzero start survives, its $`n`$ centered integers determine a single monic irreducible unit polynomial $`P`$. The same $`P`$ is the minimal rational recurrence of **every** nonzero surviving sequence. Its degree $`d`$ is at most $`1.1\sqrt L+1`$, $`P(x)=0\bmod p`$, and its Mahler measure is strictly less than two. The candidate is nontorsion at multiplicative orders $`q\ge n`$ for large $`p`$. For every $`x`$, even when zero is the only start, one has the quantitative count

```math
 \left| -\ln(N/p)-\min\left\{L,\ \inf_{P(x)=0\bmod p}
       \big(n\ln M(P)+(\deg P)\ln K\big)\right\}\right|
       \ll \sqrt L\,\ln(2L).                                           \tag{1}
```

The infimum ranges over monic irreducible integer polynomials with constant coefficient of absolute value one. It includes cyclotomic polynomials at small orders. The implied constant is absolute. The formula applies at the transition to a single starting point. The recovered polynomial also reproduces the entire ordinary binary partition at the original width, in both directions. The arc shrinks with the prime. At the original central-half radius the integer lift can have nonzero carries.

## One survivor supplies the polynomial

Put $`m=\lceil1.1\sqrt L\rceil`$ and $`A=\lfloor K/(2m)\rfloor`$. For all sufficiently large $`p`$ there are $`(A+1)^m>p`$ words on the first $`m`$ powers with digits through $`A`$, by taking logs. Subtract two words with the same sum, remove any initial zero coefficients and divide the integer content. This gives a nonzero $`F\in\mathbb Z[T]`$ of degree less than $`m`$ and coefficient one-norm at most $`K`$, with nonzero endpoints and $`F(x)=0\bmod p`$. The content is smaller than $`p`$. For every successful sequence $`z_i=[hx^i]_p`$, applying $`F`$ at any available shift gives an integer divisible by $`p`$ of absolute value at most $`p/2`$, hence zero. The two endpoints of $`F`$ give a bilateral extension of this sequence over the rationals.

Take $`h\ne0`$. Write $`D`$ for the primitive minimal recurrence of its extension, with positive leading coefficient and degree $`r`$. It divides $`F`$, has positive degree, and $`D(x)=0\bmod p`$ by its first recurrence equation. We use the following determinant bound, also valid for integer sequences of arbitrary sup norm $`B`$ reducing to $`hx^i`$:

```math
 M(D)^{n-2r+1}\le p\,(2\sqrt r\, B/p)^r.                             \tag{2}
```

Indeed put $`k=n-2r+1`$. The Hankel matrices $`U=(z_{i+j})`$ and $`V=(z_{k+i+j})`$ with $`0\le i,j\lt r`$ obey $`V=T^k U`$ for the rational companion shift $`T`$. The matrix $`U`$ is invertible, since a shorter recurrence vanishing at $`r`$ consecutive shifts would extend everywhere. The columns in every mixed determinant lie on one line modulo $`p`$, giving divisibility by $`p^{r-1}`$ after column operations. Thus $`p^{1-r}\det(YU-V)`$ is integral. Its primitive part up to sign is the resultant of $`D(X)`$ and $`X^k-Y`$. This resultant is primitive because modulo any prime the nonzero polynomial $`D`$ and $`X^k-Y`$ have no common root over the rational function field in $`Y`$. Its Mahler measure is $`M(D)^k`$ by its roots and leading coefficient. Hadamard's inequality on $`|Y|=1`$ gives (2).

At $`B=p/(2K)`$, (2) gives

```math
 (n-2r+1)\ln M(D)+r\ln(K/\sqrt r)\le L.                              \tag{3}
```

Since $`n\ln2\ge L`$ and $`\ln(K/\sqrt r)>2\ln2`$, this forces $`M(D)<2`$. Choose an irreducible integer factor $`P`$ marked at $`x`$. Its leading and constant coefficients have absolute value one, so normalize it to be monic. Moreover $`\|P\|_1\le2^dM(P)<2K`$ because $`d\le r<m`$ and $`1.1\ln2<1`$. Now $`P`$ itself applies to every successful sequence without carries. For the original sequence this recurrence extends to all shifts by the $`F`$-recurrence since $`n-d\ge\deg F`$. By minimality $`D=P`$ up to sign. The same argument gives minimal recurrence $`P`$ at every other nonzero start. It is recoverable by solving the first full-rank Hankel recurrence system over the rationals, or by testing increasing degrees on all shifts. A cyclotomic factor of degree $`d`$ can mark only an order with $`\varphi(q)\le d`$; the classical bound $`\varphi(q)\gg q/\ln\ln(3q)`$ excludes this for $`q\ge n`$ here. [Order and totient comparison](https://arxiv.org/pdf/1810.13363#page=6)

## The ordinary subset sums at this multiplier

Let $`\alpha`$ be a root of the recovered $`P`$. For every integral polynomial $`G`$ of degree below $`n`$ and coefficient one-norm at most $`K/(4\sqrt d)`$, the evaluations $`G(x)=0\bmod p`$ and $`G(\alpha)=0`$ are equivalent. Indeed, if the latter is nonzero, its absolute integer norm is at most $`\|G\|_1^d M(P)^{n-1}<p`$ by (3) with $`r=d`$ and $`M(P)<2`$. A vanishing reduction would force that norm to be divisible by $`p`$. The other direction follows from $`P(x)=0`$. In particular every equality and inequality between binary words is preserved, even after prescribing arbitrary digits. This also applies to any alphabet $`0,\ldots,Q-1`$ satisfying $`n(Q-1)\le K/(4\sqrt d)`$.

### One inverse-polynomial arc already detects all binary collisions

For this section take $`K_0=\lceil16 n^{3/2}/\sqrt{\ln n}\rceil`$ in place of $`K`$. At every sufficiently large prime, one nonzero start in the arc of radius $`1/(2K_0)`$ certifies the entire binary equality partition through width $`n`$. More precisely, it supplies a monic irreducible unit polynomial $`P`$ of degree at most $`\lceil2.1L/\ln n\rceil`$ such that for every pair of binary words $`u,v`$ of length $`n`$,

```math
 \sum_{i=0}^{n-1}(u_i-v_i)x^i=0\pmod p
 \quad\Longleftrightarrow\quad
 P(T)\ \text{divides}\ \sum_{i=0}^{n-1}(u_i-v_i)T^i\ \text{in }\mathbb Z[T].
```

Indeed repeat the pigeonhole step with $`m=\lceil2.1L/\ln n\rceil`$. The log word count is $`(1.05+o(1))L`$, and $`K_0\ge4n\sqrt m`$ for large $`p`$. Use (3) with $`K_0`$ and the minimal recurrence $`D`$ of the observed sequence. Again $`M(D)<2`$. Take any irreducible factor $`P`$ of $`D`$ vanishing at $`x`$ modulo $`p`$. For $`\deg G<n`$, $`\|G\|_1\le n`$ and $`P\nmid G`$, with $`r=\deg D`$ and $`d=\deg P`$, the nonzero integer resultant satisfies

```math
 |\mathop{\mathrm{Res}}(P,G)|\le n^d M(P)^{n-1}
 \le p\left(\frac{n\sqrt r}{K_0}\right)^r M(D)^{2r-2}\lt p.
```

Thus $`G`$ cannot vanish at $`x`$. This includes all differences of binary words, with the equivalence still valid after any coordinates have been prescribed. Each such $`P`$ is nontorsion if $`q\ge n`$ by the totient comparison above.

This arc also gives a single-cycle test for Lehmer. Fix $`0<\gamma<1/2`$. For a multiplier of order $`q\ge p^\gamma`$, sample $`h`$ uniformly on its multiplicative cycle containing one. Lehmer is equivalent to the existence of a constant $`\delta>0`$ such that the primes with any such multiplier having survival probability greater than $`p^{-\delta}`$ have relative density zero. In the forward direction use inclusion in the central half and its single-cycle bound. Conversely, if Lehmer fails, choose a fixed nontorsion unit with $`H=\ln M(P)`$ arbitrarily small. A positive density of primes give reductions of order above $`p^\gamma`$ by splitting and the norm sieve. At each such prime (5), whose lower-bound proof applies at arbitrary $`K\ge2`$ for fixed $`d`$, gives the uniform mass of the arc of radius $`1/(4K_0)`$ at least $`\exp(-nH-O_P(\ln n))`$. The normalized autocorrelation of the corresponding seed set has that mass as its constant Fourier coefficient, coefficient one-norm one, and support in the desired arc event. The cycle therefore has survival probability at least this mass minus $`O(p^{-\eta(\gamma)})`$ by its additive Fourier bound. Taking $`H< (\ln2)\min(\eta(\gamma),\delta)/2`$ contradicts the proposed density-zero bound. [Central-half criterion and order sieve](how-one-half-circle-records-binary-power-sum-growth.md#which-primes-the-single-cycle-test-needs) · [Orbit Fourier bound, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf#page=5)

## Counting all starts in the same box

All the centered sequences belong to the real $`d`$-dimensional space of length-$`n`$ solutions of $`P`$. For two distinct starts, the difference of their centered lifts reduces to a nonzero multiple of $`x^i`$. Its minimal recurrence is still $`P`$ by irreducibility. Applying (2) shows that the sup distance between their normalized lifts $`(z_i/p)_i`$ is at least

```math
 (2\sqrt d)^{-1}\exp\big(((n-2d+1)\ln M(P)-L)/d\big).
```

Pack disjoint balls of half this separation in the induced sup norm. The centers lie in the ball of radius $`1/(2K)`$. The ratio of volumes of the enclosing and packed balls bounds $`N`$. Using $`(1+t)^d\le 2^d\max(1,t^d)`$ and $`M(P)<2`$ gives

```math
 N\le e^{O(d\ln(2d))}\max\{1,\ p K^{-d} M(P)^{-n}\}.                \tag{4}
```

For a lower bound take **any** marked candidate of cost at most $`L`$, so $`d\le L/\ln K\le\sqrt L`$. For its complex root $`\alpha`$ use the trace-dual lattice of the kernel of $`\mathbb Z[\alpha]\to\mathbb F_p`$. Its real Minkowski covolume is $`2^{-r_2}/(p\sqrt{|\mathop{\mathrm{disc}} P|})\le1/p`$, with $`r_2`$ conjugate pairs. Take the symmetric product of intervals and disks of radii

```math
 \big(2dK\max(1,|\sigma\alpha|^{n-1})\big)^{-1}.
```

All of the first $`n`$ traces of each point in this box have magnitude at most $`1/(2K)`$. Its volume is at least $`(c/(dK))^d M(P)^{-(n-1)}`$ for an absolute $`c>0`$. Averaging translates of the half-sized box over a fundamental region of the lattice, then subtracting one point, gives at least its half-sized volume divided by the covolume many lattice points in the original box. Each lattice point yields phases $`hx^i/p\bmod1`$. Distinct points give distinct seeds: if their seeds agreed, their first $`d`$ trace differences would be integers of magnitude at most $`1/K<1`$, and these traces determine the point. This gives

```math
 N\ge \max\{1,\ p M(P)^{-n}(c'/(dK))^d\}.                            \tag{5}
```

If there is a nonzero start, (4) at its recovered polynomial bounds the logarithmic cost from below by the infimum in (1) up to $`O(d\ln(2d))`$. The same lower bound on cost is immediate if $`N=1`$. For the opposite bound use (5) at each candidate of cost at most $`L`$ and use the zero start in all cases. This proves (1). When the recovered candidate exists, (3) also puts its own cost at most $`L+O(d\ln(2d))`$. A uniform positive lower bound for the nontorsion logarithmic Mahler measures in (1) remains open.

## A near-linear precision for the full binary partition

There is an absolute constant $`A`$ such that **one nonzero surviving start at $`K=\lceil A n\sqrt{\ln(2n)}\rceil`$ suffices to lift every binary relation at the original width**. In detail, some irreducible monic unit $`P`$ marked at $`x`$ divides every polynomial $`G`$ of degree below $`n`$ with coefficients in $`\{-1,0,1\}`$ vanishing at $`x`$. Conversely every such multiple vanishes at $`x`$. The same $`P`$ works after prescribing any of the binary coordinates, and is nontorsion for $`q\ge n`$ at sufficiently large primes.

Put $`m=\lceil3L/\ln\ln n\rceil`$ for large $`n`$. The logarithm of the number of words with $`m`$ digits through $`\lfloor K/(2m)\rfloor`$ is at least $`(3/2+o(1))L`$. The first construction above again supplies an exact recurrence, of minimal degree $`r<m=o(n)`$, for the centered sequence of this survivor. Inequality (3) applies and gives $`M(D)<2`$ and $`r\le L/\ln(K/\sqrt r)\ll n/\ln n`$. Let $`P`$ be any irreducible factor of $`D`$ vanishing at $`x`$, and put $`d=\deg P`$. Already the first $`n-r+1`$ sites admit a direct test: applying a modular relation there at its first $`r`$ shifts gives $`r`$ consecutive integer multiples of $`p`$ of magnitude at most $`np/(2K)<p`$. These zeros propagate by $`D`$. To keep all $`n`$ sites, use the reflected resultant estimate for bounded words in the following form, valid for $`d\le n`$, $`M(P)<2`$ and $`P\nmid G`$:

```math
 |\mathop{\mathrm{Res}}(P,G)|
 \le M(P)^{n-1}
       \left(Cn\sqrt{\frac{\ln(2d)}{d}}\right)^d,                       \tag{6}
```

with absolute $`C`$. Here is a proof. Set $`R_i=\max(1,|\alpha_i|)`$ at the roots of $`P`$ and reflect each exterior root to $`z_i=1/\overline{\alpha_i}`$, retaining $`z_i=\alpha_i`$ otherwise. The inequalities $`|\alpha_i-\alpha_j|\le R_iR_j|1-z_i\overline{z_j}|`$ and $`|1-\tau w|\ge\sqrt\tau|1-w|`$ for $`|w|\le1`$ give, at $`\tau=e^{-1/d}`$,

```math
 \sum_{\ell\ge1}\frac{\tau^\ell}{\ell}
        \left|\sum_i z_i^\ell\right|^2 \ll d\ln(2d).
```

Indeed the off-diagonal logarithms on expanding the left side cost at most $`2(d-1)\ln M(P)-\tfrac12d(d-1)\ln\tau`$ by the nonzero integer discriminant. The diagonal costs at most $`d\ln(1/(1-\tau))`$. For $`1\le b\le d`$, sum the Fejér polynomial $`1+2\Re\sum_{1\le j<b}(1-j/b)w^j`$ over $`w=z_i\overline{z_k}`$. It is nonnegative on the disk by harmonic extension and at least $`c b`$ on $`|1-w|\le1/(8b)`$ by $`|1-w^j|\le j|1-w|`$. The energy bound makes its sum at most $`d^2+O(bd\ln(2d))`$. Thus the number of ordered pairs within this distance is $`O(d^2/b+d\ln(2d))`$.

Let $`V_{i\ell}=z_i^\ell`$ for $`0\le\ell<n`$, $`J=VV^*`$, and $`s_i=\sum_k|J_{ik}|`$. The geometric sum is bounded by $`\min(n,2/|1-z_i\overline{z_k}|)`$, with value at most $`n`$ at equality. Summing over dyadic inverse distances through $`d`$ costs $`O(d^2\ln(2d))`$ by the pair bound. The remaining $`O(d\ln(2d))`$ closest pairs cost at most $`n`$ each. Hence $`\sum_i s_i\ll nd\ln(2d)`$. The diagonal matrix $`S`$ with entries $`s_i\ge1`$ dominates $`J`$ as a quadratic form by $`2|u_i u_k|\le|u_i|^2+|u_k|^2`$. Thus $`S^{-1/2}V`$ is a contraction. Apply it to the coefficients of $`G`$ padded to width $`n`$, and separately to their reversal. Both squared norms are at most $`n`$. Use $`G(z_i)`$ at interior roots and the reversed polynomial at reflected roots, obtaining evaluation moduli $`a_i=|G(\alpha_i)|/R_i^{n-1}`$. Then $`\sum_i a_i^2/s_i\le2n`$. Taking geometric means of these terms and of the $`s_i`$ proves (6).

Finally (3) gives $`(n-1)\ln M(P)\le L-r\ln(K/\sqrt r)+(2r-2)\ln M(D)`$. Choose $`A>4C`$. The function $`u\mapsto u\ln(K/(4\sqrt u))`$ is increasing for $`1\le u\le n`$ at large $`n`$. As $`d\le r`$ and $`M(D)<2`$, (6) puts every nonzero resultant strictly below $`p`$ in absolute value. A modular return would make it divisible by $`p`$, proving the claim. The degree bound above and the totient comparison exclude a cyclotomic factor when $`q\ge n`$.

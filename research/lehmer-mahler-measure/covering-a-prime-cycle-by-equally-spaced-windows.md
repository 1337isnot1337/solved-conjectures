# Covering a prime cycle by equally spaced windows

Let $`p`$ be prime, $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$ and $`G=\langle x\rangle`$ have order greater than $`\sqrt p`$. A nonzero start $`h`$ survives the first $`k`$ windows of multiplier $`y`$ when $`\|hy^j x^i/p\|\le1/5`$ for all $`0\le i<n`$ and $`0\le j<k`$, using distance to the nearest integer. If $`y=\pm x^s`$ these are orbit windows at exponents $`0,s,\ldots,(k-1)s`$ by symmetry.

Suppose one of $`2,3,4,3/2`$ reduces into $`\pm G`$. Write it as $`a/b>1`$ in lowest terms and take $`v=\lfloor n/(16\ln(2n))\rfloor`$. At every sufficiently large prime one of the two multipliers
```math
    y_0=a/b,\qquad y_1=(a/b)x^v
```
eliminates all nonzero starts in its first $`k`$ windows, where for an absolute $`C`$
```math
       k=\left\lceil C\ln(2n)
          \left(\frac{\ln n}{\ln\ln n}\right)^3\right\rceil .           \tag{1}
```
This includes every primitive multiplier and every subgroup of index two, since $`4`$ is a square. If arbitrary scalar dilations are permitted, the same two choices with $`a/b=2`$ work at every high-order mark. The independent-shift covering bound uses fewer windows and allows their spacings to vary. [Covering by independently chosen windows](multiplicative-correlations-of-long-runs-in-a-prime-cycle.md)

## The first spacing produces a short signed relation

At one original site write $`z_j=[(a/b)^jhx^i]_p`$ for the centered integer representatives. If successive tests pass, $`az_j-bz_{j+1}`$ is divisible by $`p`$ and has absolute value strictly below $`p`$ since $`a+b\le5`$ and $`p>5`$. Thus $`az_j=bz_{j+1}`$. Given $`k_0=\lceil100\ln(2n)\rceil+2`$ successful tests, $`b^{k_0-1}`$ divides each $`z_0`$ and
```math
 |z_0/b^{k_0-1}|\le p/(5a^{k_0-1})\le p/(2K),\qquad K=n^{20}.
```
These integers reduce to a single nonzero start $`h/b^{k_0-1}`$ times $`x^i`$ at all $`n`$ sites.

For an integer sequence of length $`N`$, bounded in absolute value by $`B`$ and reducing to a nonzero geometric sequence modulo $`p`$, let $`D`$ denote the primitive minimal recurrence of a bilateral rational extension. For $`r=\deg D`$ and $`N\ge2r`$ the endpoint Hankel determinant bound is
```math
 (N-2r+1)\ln M(D)\le Q+r\ln(2\sqrt r\,B/p).                             \tag{2}
```
The mixed determinants of the first and last Hankel matrices are divisible by $`p^{r-1}`$, since their columns reduce to the same line. The primitive part of their determinant pencil is the resultant of $`D(T)`$ with $`T^{N-2r+1}-Y`$, of Mahler measure $`M(D)^{N-2r+1}`$. Hadamard's inequality gives (2). [Hankel determinant and primitivity proof](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md#one-survivor-supplies-the-polynomial)

For the narrow window take $`s=\lceil Q/(10\ln n)\rceil`$. Words on its first $`s`$ sites with digits through $`\lfloor K/(2s)\rfloor`$ number more than $`p`$. A nonzero collision gives a polynomial of coefficient one-norm at most $`K`$. Trim its zero ends. Every available shift of its recurrence holds over the integers because the residual is zero modulo $`p`$ and bounded by $`p/2`$. The nonzero end coefficients give a bilateral rational extension whose minimal recurrence $`D`$ has degree $`1\le r<s`$ and $`D(x)=0\bmod p`$. Taking $`B=p/(2K)`$ in (2) gives $`M(D)<2`$ since $`n\ln2\ge Q`$ and $`\ln(K/\sqrt r)>2\ln2`$. Take an irreducible factor $`P`$ marked at $`x`$, write $`d=\deg P`$ and $`H=\ln M(P)`$. It has unit end coefficients. As $`d\le r`$ and $`H\le\ln M(D)`$, (2) also gives
```math
    d\big(\ln K-\tfrac12\ln n-2\ln2\big)\le n(\ln2-H).               \tag{3}
```

Put $`\ell=\lfloor n/2\rfloor`$ and take a root $`\alpha`$ of $`P`$. In each embedding a binary word of length $`\ell`$ has modulus at most $`\ell\max(1,|\sigma\alpha|^{\ell-1})`$. Divide these intervals and disks into real coordinate cells of side $`1/4`$, retaining one coordinate pair per complex place. Distinct word values in one cell would have a nonzero integral difference of norm less than one. Thus their count is at most $`(C_1\ell)^d e^{(\ell-1)H}`$. By (3), $`d\ln(C_1\ell)<\ell(\ln2-H)`$ for large $`n`$, uniformly even as $`H`$ approaches $`\ln2`$. There are fewer than $`2^\ell`$ values. A colliding pair gives a monic polynomial $`F`$ with coefficients $`0,\pm1`$ and nonzero constant term after trimming and choosing its sign. It has degree $`m<n/2`$ and $`F(x)=0\bmod p`$.

## Overlapping windows give one integer trajectory

The second spacing works whenever such a short signed relation already exists. In particular it works when the binary collision probability is $`e^{-o(n)}`$, since an injective $`\ell`$-site prefix would have collision probability $`2^{-\ell}`$ and adding independent sites cannot increase it.

Suppose $`h\ne0`$ passes all $`k`$ windows for $`y_1`$. At each original exponent $`n-m\le t\le(k-1)v`$ the available scalings $`(a/b)^j h x^t`$ have every integer index from
```math
 j_0(t)=\max\{0,\lceil(t-n+1)/v\rceil\},\qquad j_1(t)=\lfloor t/v\rfloor .
```
The centered integers at these scales satisfy $`az_j=bz_{j+1}`$. Their common rational value after division by $`(a/b)^j`$ is
```math
 W_t=\frac{b^{j_1(t)}}{a^{j_0(t)}}u_t,\qquad
 |u_t|\le(p/5)a^{-(j_1(t)-j_0(t))},\qquad u_t\in\mathbb Z .
```
Hence $`|W_t|\le(p/5)(b/a)^{j_1(t)}\le p/(2\sqrt n)`$ for large $`n`$, even at $`a/b=3/2`$. Each $`W_t`$ reduces to $`hx^t`$ modulo $`p`$. In the first $`m`$ sites they are integers since $`j_0=0`$.

Apply $`F`$ at any available shift $`t`$. Multiply its residual by $`a^{j_0(t+m)}/b^{j_1(t)}`$. The resulting terms are integers because both index functions are nondecreasing. Before applying their coefficients each has absolute value at most
```math
  (p/5)a^{j_0(t+m)-j_1(t)}
        (b/a)^{j_1(t+i)-j_1(t)}
  \le (p/5)a^{2-(n-m-1)/v}\qquad(0\le i\le m).
```
The right side times $`\|F\|_1\le n`$ is strictly below $`p`$. The cleared residual vanishes modulo $`p`$, so it vanishes as an integer. Monicity now propagates integrality of $`W_t`$ across the whole interval.

The resulting integer trajectory has length $`T=(k-1)v-n+m+1`$. If $`T\le2m`$ then already $`kv=O(n)`$. Otherwise extend by $`F`$ and take the primitive minimal recurrence $`D_1`$ of degree at most $`m`$. It has a marked factor at $`x`$, and that factor is nontorsion for large $`p`$ since a cyclotomic polynomial marking a root of order $`q>\sqrt p`$ has degree at least $`\varphi(q)>n`$. Put $`F_n=(\ln n/\ln\ln n)^3`$. Dobrowolski's theorem, including bounded degrees by Kronecker's theorem and finiteness at bounded measure, gives $`\ln M(D_1)\gg1/F_n`$. Taking $`B\le p/(2\sqrt n)`$ in (2) yields $`T\le2m+O(QF_n)`$. Survival therefore forces $`k\ll F_n\ln(2n)`$. Taking $`C`$ larger than the implied constant proves (1). [Quantitative Mahler measure bound](https://doi.org/10.4064/aa-74-1-81-95)

## Which groups contain a fixed rational ratio

For any finite list in $`\mathbb Q^\times\setminus\{1,-1\}`$, take an odd prime $`l`$ larger than the list size and outside its prime support, large enough that each rational has a nonzero valuation vector modulo $`l`$. Choose a functional on these vectors nonzero on all of them by avoiding their proper hyperplanes in the dual. The supporting primes are independent modulo $`l`$th powers over $`\mathbb Q(\zeta_l)`$, by their valuations at unramified primes above them. Kummer theory realizes the functional as an automorphism of the extension adjoining their $`l`$th roots. Chebotarev gives a positive density of primes splitting in $`\mathbb Q(\zeta_l)`$ that realize this automorphism up to conjugation. All listed rationals then have nontrivial $`l`$th power residue symbols, also after changing sign. The index-$`l`$ subgroup has order greater than $`\sqrt p`$ for all large such primes, yet contains none of the ratios up to sign. Covering with a constant number of equally spaced windows on all high-order marks remains open.

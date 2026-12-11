# Prime subset sums when a power has a totally real or CM lift

Let $`K_n(x)`$ count the distinct sums of subsets of $`1,x,\ldots,x^{n-1}`$ at a single multiplier $`x`$. At the original prime width $`n=\lfloor\log_2p\rfloor`$ we obtain

```math
K_n(y)\ge p^{\log_2\varphi-o(1)},\qquad \varphi=(1+\sqrt5)/2,
```

simultaneously at every root of every prescribed power equation $`P(y^s)=0`$ in the family specified below, on a set of primes of relative density one. Here $`P`$ is the minimal polynomial of a nonzero nontorsion number in a totally real or CM field. The exponent $`\log_2\varphi=0.6942419136\ldots`$ is sharp. If this target lies outside $`\{\pm\varphi^j:j\in\mathbb Z\}`$, the lower bound improves to $`p^{1-o(1)}`$. This includes every such target of degree at least three. A CM field is a totally imaginary quadratic extension of a totally real number field.

The characteristic-zero Fibonacci classification in the earlier Lehmer work describes every binary equality before reduction. We give a short proof and quantify how many of its distinct values survive at the growing prime width. The bound allows the degree, lag and target field to vary with the prime interval.

## The characteristic-zero partition

Choose $`s\ge1`$ and a totally real or CM field $`K`$ containing $`\gamma=\alpha^s`$. If $`\alpha`$ is not an algebraic unit, all $`2^n`$ words are distinct. Indeed any nonzero difference, after removing its lowest power of the variable, has leading and constant coefficients equal to $`\pm1`$. All its roots are algebraic units.

Suppose $`\alpha`$ is a unit. Put $`B=K(\mu_{4s})`$, adjoining all roots of unity of order dividing $`4s`$. This is a CM field. Complex conjugation on it commutes with every embedding into $`\mathbb C`$ in the sense $`\sigma(\bar b)=\overline{\sigma(b)}`$. This follows on each of the two generating fields, hence on their compositum. The fixed field is totally real and has index two since $`i\in B`$.

The extension $`B(\alpha)/B`$ is the splitting field of $`T^s-\gamma`$, and $`\sigma\mapsto\sigma(\alpha)/\alpha`$ injects its Galois group into $`\mu_s`$ as a subgroup. Write $`e`$ for its order. Thus $`e\mid s`$, $`\beta=\alpha^e\in B`$, and $`1,\ldots,\alpha^{e-1}`$ are linearly independent over $`B`$. Grouping exponents by their residues modulo $`e`$ gives an exact product, with $`K_0=1`$,

```math
K_n(\alpha)=\prod_{a=0}^{e-1}K_{\ell_a}(\beta),\qquad
  \ell_a=\#\{0\le j\lt n:j\equiv a\bmod e\}.
```

Let $`\varphi=(1+\sqrt5)/2`$. Every nonreal root $`z`$ of a nonzero finite signed polynomial satisfies $`\varphi^{-1}<|z|<\varphi`$. Delete the initial monomial to get a polynomial $`F`$ with $`|F(0)|=1`$. For $`0<R<1`$, Jensen's formula applied to $`F(RT)`$ gives $`M(F(RT))\ge(R/|z|)^2`$ from the two roots $`z,\bar z`$; when $`|z|\ge R`$ the right side is already at most one. Parseval and the finite signed coefficients give $`M(F(RT))\le\|F(RT)\|_2<(1-R^2)^{-1/2}`$. At $`R^2=2/3`$ this yields $`|z|>(4/27)^{1/4}>\varphi^{-1}`$ since $`\varphi^4=(7+3\sqrt5)/2>27/4`$. Reverse the polynomial for the upper bound.

Apply this bound to the base $`w=\beta\in B`$ in the product formula. If $`w`$ is nonreal, every conjugate is nonreal. The number $`\lambda=\sqrt{w\bar w}`$ is a totally real unit, and the moduli of its conjugates are those of $`w`$. A signed collision would put all these moduli strictly between $`\varphi^{-1}`$ and $`\varphi`$. Since $`\varphi-\varphi^{-1}=1`$, every conjugate of the algebraic integer $`\lambda-\lambda^{-1}`$ would then have modulus less than one. Its norm forces $`\lambda^2=1`$, and Kronecker's theorem would make $`w`$ torsion.

For a totally real colliding $`w`$, every conjugate lies in $`1/2<|w'|<2`$ by leading-term domination and reversal. A root of $`X^2-wX+1`$ is an algebraic integer with all conjugates of modulus one, so $`w=\zeta+\zeta^{-1}`$ for a root of unity of order $`N`$. If $`4\mid N`$, sending $`\zeta`$ to $`-\zeta`$ gives a conjugacy $`w\mapsto-w`$. For $`N\ge8`$ the conjugate $`2\cos(2\pi/N)`$ has modulus at least $`\sqrt2`$. Thus $`w^2`$ has entirely distinct binary words, and the even and odd positions at $`w`$ are independent over $`\mathbb Q(w^2)`$. The case $`N=4`$ gives zero. If $`N\equiv2\pmod4`$, negate $`\zeta`$ to reduce to odd order, changing only the sign of $`w`$. For odd $`N\ge7`$ the integer $`(N\pm1)/4`$ nearest $`N/4`$ is coprime to $`N`$ and gives a conjugate of modulus $`2\sin(\pi/(2N))\le\pi/N<1/2`$. Orders one and three give $`2`$ and $`-1`$. Order five gives the only surviving possibilities $`w\in\{\pm\varphi,\pm\varphi^{-1}\}`$, since $`(\zeta+\zeta^{-1})^2+(\zeta+\zeta^{-1})-1=0`$ there.

Thus all $`2^n`$ words are distinct unless $`\alpha^e`$ is one of the four golden units. In the exceptional case let $`a_j=F_{j+3}-1`$, where $`F_0=0,F_1=1`$ are the Fibonacci numbers. For $`n=qe+t`$, $`0\le t<e`$, the exact count is

```math
G(n,e)=a_q^{e-t}a_{q+1}^{t}.
```

Indeed sign changes complement the odd-indexed bits up to a translation, and inversion reverses each word up to a dilation. At the positive golden ratio use the additive map on $`\mathbb Z[\varphi]`$ sending $`1,\varphi`$ to $`1,2`$. It sends $`\varphi^j`$ to $`F_{j+2}`$. Replacing two adjacent ones below a zero by a one at the next position preserves both readings. Such a pair can always be taken at the top of a run of adjacent ones, with a leading zero adjoined if necessary. The number of ones decreases at each step. Normalized words have distinct Fibonacci readings by uniqueness of Zeckendorf representation. Thus counting endpoints amounts to counting binary sums of the consecutive weights $`1,2,3,5,\ldots,F_{j+1}`$. These sums fill the integers from zero to $`F_{j+3}-2`$ by induction. Concatenation gives $`G(n,e)\ge a_n=\Theta(\varphi^n)`$. Whenever $`\gamma`$ is outside $`\{\pm\varphi^j:j\in\mathbb Z\}`$, it cannot equal $`(\alpha^e)^{s/e}`$ in a colliding case. [Kronecker's theorem on algebraic integers](https://www.maths.ed.ac.uk/~chris/papers/Smyth240707.pdf)

## Transferring the bound to all marked roots in a prime interval

On $`X=2^n\le p<2X`$, specify a finite family $`\mathcal{C}_X`$ of pairs $`(P,s)`$ independently of the individual prime. Here $`P\in\mathbb Z[T]`$ is primitive and irreducible with a nonzero nontorsion root, and $`s`$ is a positive integer. Define its total size by

```math
B_X=1+\sum_{(P,s)\in\mathcal{C}_X}
 \frac{s\deg(P)\ln(2n)+n\ln M(P)}{\ln X},
```

where $`M(P)`$ is the multiplicative Mahler measure. Write $`A_n(Q)`$ for the number of native binary values at a root of a primitive irreducible factor $`Q`$ of $`P(T^s)`$. Outside $`O(X/n^2)`$ primes in the dyad, simultaneously for every such factor and every nonzero $`y\in\mathbb F_p`$ with $`Q(y)=0`$,

```math
K_n(y)\ \ge\ \left(A_n(Q)^{-1}+\frac{n^2 B_X}{X}\right)^{-1}.
```

For each $`Q`$, choose one representative binary word for each of its native values. Draw two representatives independently and uniformly. Their difference $`F`$ is zero with probability $`1/A_n(Q)`$. Every other such pair has a nonzero integer resultant, with

```math
\ln|\mathop{\mathrm{Res}}(Q,F)|\le \deg(Q)\ln n+(n-1)\ln M(Q).
```

This follows by evaluating $`F`$ at the roots and including the leading coefficient of $`Q`$. If the pair agrees at any prime root of $`Q`$, the prime divides that resultant. Each dyadic prime divisor costs at least $`\ln X`$. Averaging over the pair therefore bounds the sum over dyadic primes of the largest extra collision probability among all modular roots of $`Q`$. Sum over the distinct factors using $`\sum_Q\deg Q\le s\deg P`$ and $`\sum_Q\ln M(Q)\le\ln M(P(T^s))=\ln M(P)`$. Markov's inequality gives the displayed exceptional count. Cauchy–Schwarz gives at least the reciprocal of the collision probability as the number of distinct prime values. The primitive integral factorization ensures that every root of $`P(T^s)`$ modulo $`p`$ belongs to at least one of the factors considered.

In particular, if every $`P`$ has a root in a totally real or CM field and $`B_X=X^{o(1)}`$, then on one set of primes of relative density one every marked $`y`$ satisfies $`K_n(y)\ge p^{\log_2\varphi-o(1)}`$. For every target outside the signed powers of the golden ratio this becomes $`p^{1-o(1)}`$. These conclusions concern the original consecutive powers of $`y`$, even if $`s>n`$. The exceptional prime estimate gives relative density zero by the prime number theorem.

There is also a relative count. Every native equality at a root of $`Q`$ reduces to an equality at $`y`$, so $`K_n(y)\le A_n(Q)`$. Consequently $`K_n(y)=(1+o(1))A_n(Q)`$ whenever $`n^2 B_X A_n(Q)/X=o(1)`$. For example, list $`P(T)=T^2\pm T-1`$ at every lag $`1\le s\le n`$. At every native root of $`P(T^s)`$ the relative degree $`e`$ in the product formula is exactly $`s`$: the displayed polynomial gives a signed collision, so both $`\alpha^e`$ and $`\alpha^s`$ are golden units. Taking absolute logarithmic heights gives $`e=s`$. In this family $`B_X=O(n\ln(2n))`$, and uniformly at all its prime roots

```math
0\le\ln G(n,s)-\ln K_n(y)\le O(\ln(2n)).
```

In fact the prime count is $`(1+o(1))G(n,s)`$ whenever $`(n-2s)/\ln n\to+\infty`$. Partition each residue class into disjoint triples and at most two spare sites. There are at least $`(n-2s)/3`$ triples, and each has seven native sums. Thus $`G(n,s)\le 2^n(7/8)^{(n-2s)/3}`$ in this range. At $`s\ge n/2`$ the native count is exactly $`2^n`$ because every class has at most two sites.

### When every golden equality survives at the prime

More is true for the two golden target polynomials. For any fixed $`t_0`$ strictly below

```math
t_*=\frac{\ln 2+\ln551-\ln905}{10\ln551-9\ln905}
       =0.1066923784\ldots,
```

on a density-one set of primes, **all** ordinary word equalities at every root $`y`$ and **every** lag $`1\le s\le t_0n`$ agree exactly with the native equalities. In particular $`K_n(y)=G(n,s)`$ there, including the multiplicities of the individual word classes under reduction.

Here it suffices to count distinct native signed values, the differences of two ordinary words. In a golden lane of length $`j`$ let their number be $`d_j`$. They can be counted with integer pairs in the basis $`1,\varphi`$. Start with $`V_0=\{(0,0)\}`$ and $`v_0=(1,0)`$. At each step replace $`V_j`$ by the union of its translates by $`-v_j,0,v_j`$, and replace $`v_j=(a,b)`$ by $`v_{j+1}=(b,a+b)`$. In order, the exact counts for $`9\le j\le19`$ are

```math
551,\ 905,\ 1479,\ 2409,\ 3915,\ 6353,\ 10299,\ 16685,\ 27019,\ 43741,\ 70799.
```

In particular $`d_j<2^j`$ for $`10\le j\le19`$. Splitting any longer lane into blocks of lengths from 10 through 19 gives the same strict exponential gain, uniformly for all lengths at least ten. Sign changes and reversal preserve signed counts.

For $`s\le n/10`$, every lane has length at least ten. For $`n/10<s<n/9`$, the product of the signed counts is $`551^{10s-n}905^{n-9s}`$. Its log is strictly increasing with $`s`$, and equals $`n\ln2`$ at $`s=t_*n`$. Thus through $`s\le t_0n`$ the number of distinct signed values is $`O(2^{(1-\eta)n})`$ for some $`\eta>0`$ depending only on $`t_0`$. Choose one signed polynomial per nonzero native value. At any marked root the loss of a native distinction forces one of these representatives to vanish. Indeed two signed words with the same native value differ by a multiple of the same primitive minimal polynomial. Each corresponding nonzero resultant costs $`O(1+s\ln(2n)/n)`$ dyadic primes by the previous estimate, since the factor has degree at most $`2s`$ and measure at most $`\varphi`$. Even summing over both signs, all lags and their at most $`2s`$ factors leaves $`O(2^{(1-\eta)n}\mathrm{poly}(n))=o(X/\ln X)`$ exceptional primes. This proves the exact assertion.

The exponent for the whole class is sharp even with the order cutoff $`\mathop{\mathrm{ord}}_p(y)>p^{1/3}`$. The golden ratio has reductions at the split primes in its quadratic field, a positive-density set. Every reduced support is at most its native support. The primes in a dyad with a root of order at most $`(2X)^{1/3}`$ divide the product of the nonzero norms of $`\varphi^j-1`$ for $`1\le j\le(2X)^{1/3}`$. Its log absolute value is $`O(X^{2/3})`$. Removing these primes and the transfer exceptions gives the original-width exponent $`\log_2\varphi+o(1)`$.

## Two points in a dilated Gaussian rectangle

At a split prime $`p\equiv1\bmod4`$ take either reduction of the Gaussian rationals $`u=(2+i)/(2-i)`$ and $`v=(3+2i)/(3-2i)`$. Let $`A`$ consist of sites $`u^a v^b`$ in any rectangle with both side lengths at most $`n`$. If two distinct powers among $`1,y,\ldots,y^{n-1}`$ are distinct sites of one nonzero dilation of $`A`$, then $`y^s=u^c v^d`$ for $`1\le s<n`$, $`|c|,|d|\le n`$, and $`(c,d)\ne(0,0)`$. Every such native ratio is a nonunit by its valuations at the Gaussian primes of norms five and thirteen. Its degree is at most two and its log Mahler measure is $`O(n)`$. Indeed its numerator and denominator are conjugate Gaussian integers of norm $`5^{|c|}13^{|d|}`$. Omitting $`p=5,13`$ ensures their reductions are defined.

The $`O(n^3)`$ choices of $`(c,d,s)`$ give $`B_X=O(n^4)`$. The transfer bound therefore gives $`K_n(y)\gg p/(\ln p)^6`$ simultaneously for all these multipliers on a density-one subset of the split primes. The same estimate applies at both choices of $`i`$.

The remaining question in Lehmer's finite-group formulation is a lower bound $`p^\delta`$ at **every** multiplier of order greater than $`p^{1/3}`$ on a density-one set of primes. The power-equation hypothesis gives a test at individual multipliers. For example a Salem number of degree greater than two has conjugates of modulus one as well as a conjugate greater than one. No positive power belongs to a CM or totally real field: in such a field $`\gamma\bar\gamma`$ having a conjugate equal to one would force $`\gamma\bar\gamma=1`$ at every embedding. The totally real trace of a Salem number has a different relation to the multiplier. [Lehmer's finite-field formulation](https://discreteanalysisjournal.com/article/8306-on-the-lehmer-conjecture-and-counting-in-finite-fields)

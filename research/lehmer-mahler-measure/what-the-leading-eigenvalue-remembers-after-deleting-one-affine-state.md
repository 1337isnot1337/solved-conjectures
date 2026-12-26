# What the leading eigenvalue remembers after deleting one affine state

Let $`p`$ be prime and let $`x\in\mathbb F_p^\times`$ have order $`q>\sqrt p`$. Write $`D`$ for the transition matrix of $`z\mapsto xz+d`$, with $`d=0,1,-1`$ of respective probabilities $`1/2,1/4,1/4`$. Delete row and column $`a`$ and let $`r_a`$ be the spectral radius of the remaining matrix. Put $`u_t=D^t(0,0)`$, the collision probability of two independent length-$`t`$ binary sums. Uniformly in the mark and the deleted state, as $`p\to\infty`$,

```math
 G_a=\sum_{t\ge0}\bigl(D^t(a,a)-1/p\bigr),\qquad
 1-o(1)\le G_a\le G_0\ll1,\qquad
 p(1-r_a)=G_a^{-1}+O(p^{-2/3}).                                      \tag{1}
```

Thus short closed words determine the first-order change of the leading eigenvalue. At the original width $`n=\lceil\log_2p\rceil`$ it is a different statistic of this same punctured matrix, its $`n`$-th trace, that recovers the collision exponent. The role of the local return sum in hitting times of mixing chains goes back to Cooper and Frieze. We give a uniform error estimate from geometric powers and compute the possible limiting coefficients. [Single-hole trace and coefficient identities](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#which-spectral-moment-detects-the-slow-generator) · [Manzo, Quattropani and Scoppola, First Visit Time Lemma](https://alea.impa.br/articles/v18/18-64.pdf#page=7)

## A uniform tail for the return probabilities

Put $`m=\min(q,\lfloor p^{2/3}/4\rfloor)`$ and $`F_t(h)=\prod_{i<t}\cos^2(\pi hx^i/p)`$, starting at $`i=0`$. Fourier inversion gives $`u_t-1/p=p^{-1}\sum_{h\ne0}F_t(h)`$ and $`|D^t(b,a)-1/p|\le u_t-1/p`$. For $`1\le t\le m`$, the distinct powers give $`u_t-1/p\ll t^{-3/2}`$. To recall the counting argument, put $`A_v=\{h:\sum_{i<t}\|hx^i/p\|^2\le v\}`$, with distance to the nearest integer. Orthogonality of the distinct powers gives $`|A_{ct}|\le4p/t`$ for small absolute $`c>0`$ by testing the real part of their character sum. The triangle inequality yields $`k A_v\subseteq A_{ct}`$ for $`k=\lfloor\sqrt{ct/v}\rfloor`$. Cauchy–Davenport now gives $`|A_v|\le1+O(p\sqrt v/t^{3/2})`$ for $`0<v\le ct`$ and $`t>4`$. Integration against $`4e^{-4v}`$ proves the estimate. [The short return bound](when-two-binary-affine-walks-first-meet-again.md#what-a-slow-bridge-contains-at-the-same-multiplier)

There is an absolute $`\theta<1`$ with $`F_m(h)\le\theta`$ for every $`h\ne0`$. If $`m<q`$, the $`m`$ distinct centered residues give $`\sum_{i<m}\|hx^i/p\|^2\gg m^3/p^2\gg1`$. If $`m=q`$, put $`H=\langle x\rangle`$. When $`2\in H`$ the identity $`1+z=(1-z^2)/(1-z)`$ on the nontrivial $`p`$-th roots of unity gives $`F_q(h)=4^{-q}`$. Otherwise $`hH`$ and $`2hH`$ are disjoint. If the mean real part of $`e^{2\pi i y/p}`$ on $`hH`$ exceeds $`1-1/16`$, the mean on $`2hH`$ is at least $`1-4/16`$ by the double-angle inequality. Parseval for the indicator of $`H`$, summed over those two frequency cosets, would give $`q^2[(15/16)^2+(3/4)^2]\le p`$, contrary to $`q>\sqrt p`$. The arithmetic mean of the squared cosines on $`hH`$ is therefore at most $`1-1/32`$, bounding their product as well.

Write $`v_t=u_t-1/p`$. Consecutive $`m`$-blocks give $`v_{jm+i}\le\theta^{j-1}v_m`$ for $`j\ge1`$ and $`0\le i<m`$. Thus for $`1\le k\le m`$,

```math
 \sum_{t\ge k}v_t(1+2/p)^t\ll k^{-1/2},\qquad
 \sum_{t\ge1}t v_t(1+2/p)^t\ll\sqrt m.                                  \tag{2}
```

In particular $`G_a\ge1-O(m/p+m^{-1/2})`$ by positivity through time $`m-1`$ and the tail bound. Let $`G_a(z)=\sum_{t\ge0}(D^t(a,a)-1/p)z^t`$. On $`1\le z\le1+2/p`$, (2) bounds $`|G_a(z)-G_a|\ll\sqrt m/p`$. The full resolvent has only its simple stationary pole on this interval, since the same geometric series converges for every centered entry. Its $`a,a`$ cofactor is $`1/[p(1-z)]+G_a(z)`$. The chain is irreducible because its affine permutations generate translations, so deleting $`a`$ gives radius less than one. The cofactor tends to minus infinity as $`z\downarrow1`$ and is positive at $`1+2/p`$. Its first zero after one is $`1/r_a`$ by Perron–Frobenius and the determinant identity. Evaluating at this zero gives (1). Since $`G_a(z)\le G_0(z)`$ throughout this interval, $`r_a\le r_0`$ for all sufficiently large $`p`$.

## The coefficient at zero and the short periodic words

Let $`g`$ be the shortest width of a nonzero signed relation with coefficients in $`\{-1,0,1\}`$. Then $`u_t=2^{-t}`$ for $`t<g`$, and monotonicity gives $`u_t\le2^{1-g}`$ thereafter. Using $`u_t\ge2^{-t}`$ and $`v_t\ge0`$ for the lower bound, and summing $`\min(2^{1-g},Ct^{-3/2})`$ through $`m`$ for the upper bound, gives

```math
 2-O((\ln p)/p)\le G_0\le 2+O(2^{-g/3}+p^{-1/4}).                      \tag{3}
```

If $`g\to\infty`$, the limiting coefficient $`p(1-r_0)`$ is $`1/2`$. If $`g`$ is bounded, a subsequence marks one fixed irreducible factor $`P`$ of a nonzero trimmed signed word. It is a nontorsion monic unit polynomial since $`q\to\infty`$. Write $`\alpha`$ for a root. At every fixed width each zero relation at $`\alpha`$ persists, and any other word difference has nonzero resultant with $`P`$, excluding all sufficiently large primes. By (2) the limiting coefficient is $`[\sum_{t\ge0}u_t(\alpha)]^{-1}<1/2`$ since at least one extra colliding pair occurs. Every such $`P`$ occurs at orders above $`\sqrt p`$ in a positive proportion of primes in each sufficiently large dyad. In particular the possible coefficients at zero form a finite set outside every neighborhood of $`1/2`$. [High-order reductions of fixed units](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

Call a sequence of marks generic if every fixed nonzero integer polynomial is eventually nonzero at $`x`$ modulo $`p`$. For a based digit word $`W=(d_1,\ldots,d_b)`$ put $`P_W(T)=\sum_{i=1}^b d_iT^{b-i}`$, and $`w(W)=2^{-b-\#\{i:d_i\ne0\}}`$. Write *primitive* for a word which is not a repetition of a shorter word. Along every generic sequence the complete limiting multiset of $`p(1-r_a)`$ away from one consists of

```math
   1-w(W)\qquad(W\text{ a primitive based word on }\{0,1,-1\}).         \tag{4}
```

In particular different rotations of a primitive word count separately. More precisely, for every fixed $`\varepsilon>0`$ distinct from the displayed word weights, the values below $`1-\varepsilon`$ eventually match one-to-one the words with $`w(W)>\varepsilon`$, with errors tending to zero.

Indeed the unique closed start of $`W`$ is $`P_W(x)/(1-x^b)`$ for $`q>b`$. For bounded lengths, genericity makes the modular equalities of these fractions exactly the identities of rational functions. Expanding at $`T=0`$ reads the reversed digit strings repeated forever, so the words closing at the start of a primitive $`W`$ at any fixed length are exactly its repetitions. By (2), $`G_a\to\sum_{j\ge0}w(W)^j=1/(1-w(W))`$ there. All holes with $`p(1-r_a)\le1-\varepsilon`$ must close at least one word of bounded length by (1)–(2), which also proves completeness. At fixed algebraic reductions the same rule groups words whose fractions coincide at $`\alpha`$ and sums their probabilities at each length before taking the reciprocal.

Finally any sequence with $`-\ln u_n=o(n)`$ at $`n=\lceil\log_2p\rceil`$ and $`q>\sqrt p`$ is generic. Otherwise a subsequence marks a fixed irreducible primitive $`P`$. For every signed word $`F`$ of width $`j\le c_P\ln p`$ its nonzero resultant has absolute value at most $`j^{\deg P}M(P)^j<p`$ for small enough fixed $`c_P>0`$, where $`M`$ is Mahler measure. Thus these binary partitions are native. A nontorsion unit root has a conjugate of modulus larger than one, so some fixed stride gives ratio at least two and a positive proportion of dissociated sites. If $`P`$ is not a unit polynomial, every binary word is distinct by the unit endpoints of a trimmed signed relation. A cyclotomic $`P`$ contradicts the order. Each possible case gives $`u_n\le e^{-c'_P n}`$ or excludes the mark. Fast generic marks also exist: averaging $`u_n`$ over $`x\ne0`$ gives at most $`2^{-n}+n/(p-1)`$ by counting roots of each nonzero word difference. Excluding orders at most $`\sqrt p`$ costs $`p^{1/2+o(1)}`$ marks by the divisor bound, and a slowly growing list of fixed nonzero polynomials costs $`o(p)`$ further roots. One can therefore take $`u_n=p^{-1+o(1)}`$ on a generic sequence. The limiting coefficients (4) agree in both regimes, while the original-width punctured trace distinguishes their collision exponents.

## Observing zero only at block endpoints

Take $`n=\lceil C\ln p\rceil`$ with fixed $`C>0`$. First raise $`D`$ to the power $`n`$, then delete the row and column of zero. Let $`s_n`$ be the spectral radius of this matrix. A path can pass through zero inside a block. Write $`v_t=u_t-1/p`$ and $`B_n=1/[p(1-s_n)]-1`$. There is an absolute $`A`$ such that at all sufficiently large primes and all marks of order above $`\sqrt p`$,

```math
 v_n\le B_n=\sum_{j\ge1}v_{jn}s_n^{-j}
     \ll_C (\ln\ln p)^A v_n.                                           \tag{5}
```

The cofactor for the sampled chain has stationary term $`1/[p(1-z)]`$ and centered term $`\sum_{j\ge0}v_{jn}z^j`$. The latter series converges through $`z=1+2/p`$ by the block contraction above. All its coefficients are nonnegative. Since $`v_0=1-1/p`$, the first real zero of the cofactor after one lies at $`1/s_n\le p/(p-1)`$. Evaluating there and moving the $`j=0`$ term to the other side gives the equality in (5). In particular $`s_n\ge1-1/p`$.

For an elementary upper estimate one can use (2) and monotonicity alone. Up to $`jn<m`$ we have $`v_{jn}\le\min(v_n,C_1(jn)^{-3/2})`$, with an absolute $`C_1`$. Summing this decreasing majorant by its integral gives $`O(v_n^{1/3}/n)`$. Each later interval of length $`m`$ contains at most $`1+m/n`$ observation times. The geometric contraction there, including the factor $`s_n^{-j}`$, bounds the whole remaining sum by $`O((m/n)v_m)`$, since $`n=o(m)`$. The inequality $`m v_m\le m\min(v_n,C_1m^{-3/2})\ll v_n^{1/3}`$ gives $`B_n\ll v_n^{1/3}/n`$.

For the sharper upper bound in (5), relative pointwise mixing of the ordinary binary walk gives a width $`T\ll(\ln p)(\ln\ln p)^A`$ at which $`\max_{h\ne0}F_T(h)\le1/2`$. Indeed relative pointwise error at most $`1/2`$ bounds the absolute value of each nonprincipal Fourier coefficient by $`1/2`$. The quoted mixing estimate applies with a fixed order constant, since $`q>\sqrt p`$. Consecutive blocks after the first $`n`$ sites then give $`v_{jn}\le v_n 2^{-\lfloor(j-1)n/T\rfloor}`$. Summing at $`1/s_n\le1+2/p`$ proves (5). [Uniform relative mixing, equation (7)](how-much-information-the-next-binary-power-adds.md)

In particular the uniform exponential-growth problem has a formulation using just this positive eigenvalue. Exactly,

```math
 s_n-(1-1/p)=\frac{B_n}{p(1+B_n)} .                                     \tag{6}
```

At $`n=\lceil\log_2 p\rceil`$, an upper bound $`s_n\le1-1/p+p^{-1-c}`$ for some absolute $`c>0`$ on every eligible mark on a density-one set of primes is equivalent to Lehmer's conjecture. Indeed (5) and (6) turn either bound into a power saving for the other quantity, with a possible decrease of the positive exponent, and $`u_n=p^{-1}+v_n`$. Even the elementary estimate suffices for this equivalence. The improvement in (5) shows that $`\ln B_n-\ln v_n=O_C(1+\ln\ln\ln p)`$ at the same prime and multiplier. The binary endpoint law on an odd prime field has dyadic probabilities and hence $`v_n>0`$. [Logarithmic collision criterion](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#which-spectral-moment-detects-the-slow-generator)

For doubling the comparison is asymptotically exact throughout the critical window $`n=\lceil\log_2p\rceil`$. Put $`N=2^n`$. Counting the binary interval in residue classes gives $`v_n=(N-p)(2p-N)/(pN^2)\gg p^{-2}`$ and $`v_{jn}\le p/(4N^{2j})`$ for $`j\ge2`$. Formula (5) and $`1/s_n\le1+2/p`$ now give $`B_n/v_n=1+O(1/p)`$. The uniform $`p^{-1-c}`$ control in (6) for arbitrary high-order multipliers remains open.

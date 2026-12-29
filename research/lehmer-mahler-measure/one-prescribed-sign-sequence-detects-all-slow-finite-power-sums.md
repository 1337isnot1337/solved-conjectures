# One prescribed sign sequence detects all slow finite power sums

For a prime $`p`$, multiplier $`x\in\mathbb F_p`$ and width $`n\ge1`$, write $`Y`$ for the number of distinct binary subset sums of $`1,x,\ldots,x^{n-1}`$. Take a fixed infinite binary reference word $`v`$ and put $`\sigma_i=1-2v_i`$. The fraction of subsets giving a zero sum for the signed list is

```math
  q_n(v;p,x)=2^{-n}\#\left\{J\subseteq\{0,\ldots,n-1\}:\sum_{i\in J}\sigma_i x^i=0\right\}.
```

There is a **single computable normal binary word** and an absolute $`C`$ such that, at every prime, every multiplier and every width,

```math
                               q_n(v;p,x)\ge Y^{-C}.                       \tag{1}
```

Indeed let $`I=-\ln q_n`$, and let $`c_n`$ be the probability that two independent fair binary sums on the original list agree. The same word satisfies

```math
              I\le 2\ln Y-\ln c_n+O(\ln(2n))
                   \le 3\ln Y+O(\ln(2n)).                              \tag{2}
```

Thus, even along an arbitrarily sparse sequence of changing prime–multiplier pairs and widths tending to infinity, $`\ln Y=o(n)`$ holds exactly when $`I=o(n)`$. Flipping the bits of $`v`$ on $`J`$ shows that $`q_n`$ is precisely the probability of the endpoint of the prescribed word under independent fair bits. If $`s`$ sites have distinct subset sums, conditioning on the other bits bounds every atom by $`2^{-s}`$. For the maximum such $`s`$, choosing lexicographically least representatives of the endpoints and applying Sauer–Shelah gives $`Y\le\sum_{j\le s}\binom nj`$. In particular $`I=o(n)`$ implies $`\ln Y=o(n)`$ for any reference. The converse follows from (1). [Proof of the subset-sum rank estimate](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

## Counting exceptions in all characteristics at once

The same notation for binary words and their endpoint laws applies at a complex scalar. For any finite endpoint law with $`R`$ atoms, a uniformly random reference lands on an atom of probability less than $`e^{-u}`$ with probability at most $`R e^{-u}`$. We bound how many such laws one must check for a given width.

First, when $`4T\le 2^n`$, at most $`8nT`$ complex scalars have $`Y\le2T`$. Take independent fair words of length $`m=\lceil\log_2(4T)\rceil`$ and subtract their polynomials. At each such scalar the shorter support has at most $`2T`$ elements. The chance the difference vanishes there is at least $`1/(2T)`$, by Cauchy–Schwarz, and the chance it is the zero polynomial is $`2^{-m}\le1/(4T)`$. A nonzero difference has at most $`m-1`$ complex roots. Summing the incidences proves the bound.

Now take dyadic $`T,Z`$ with $`T/2\lt Y\le T`$ and $`Z/2<1/c_n\le Z`$. We may assume $`4T\le2^n`$, since in the remaining bands $`I\le n\ln2\le\ln Y+O(1)`$. Call a marked pair exceptional in this band if it is a reduction of no complex algebraic integer of native width-$`n`$ support at most $`2T`$. Here reduction at $`x`$ means that its monic minimal polynomial vanishes at $`x`$ modulo $`p`$. There are at most

```math
                          O(n^3\ln(2n)\,T Z)                             \tag{3}
```

exceptional marked pairs over **all primes together**. The mark $`x=0`$ already has the native model zero. For $`x\ne0`$ choose two independent fair words of length $`l=\lceil\log_2(2Z)\rceil\le n`$. Their difference $`F`$ has probability at least $`1/(2Z)`$ of being nonzero and vanishing at $`x`$. Indeed convolution with independent digits cannot increase the collision probability, and $`2^{-l}\le1/(2Z)`$.

For any realized nonzero $`F`$, remove its initial power of the variable and normalize its leading sign. Each modular root under consideration is a root of at least one of the resulting monic irreducible integer factors $`P`$. Such a factor has degree $`d\le n`$ and $`M(P)\le\sqrt n`$, by the coefficient two-norm of the signed host. For exceptional marks, the native support at a root $`\alpha`$ of $`P`$ has size $`R>2T`$. Choose **one representative of each of the $`R`$ native endpoints**, and draw two representatives independently and uniformly. At a reduction with at most $`T`$ modular endpoints, the chance the representatives have different native values but the same modular value is at least $`1/T-1/R>1/(2T)`$.

On that event the difference polynomial $`G`$ has nonzero integral norm $`N(G(\alpha))`$ divisible by the relevant prime. Its coefficient one-norm is at most $`n`$, so

```math
                 1\le |N(G(\alpha))|\le n^d M(P)^{n-1}.
```

For any two distinct representatives, at most $`d\log_2|N(G(\alpha))|=O(n^2\ln(2n))`$ prime–root pairs can occur, since each prime admits at most $`d`$ roots of $`P`$. Equal representatives contribute zero incidences. This sampling of distinct native values also appears in the research note *Counting small binary supports at a fixed positive exponent*. Averaging therefore bounds the number of the exceptional pairs at $`P`$ by $`O(T n^2\ln(2n))`$. There are at most $`n`$ factors per realized $`F`$. Averaging over $`F`$ and using the lower probability $`1/(2Z)`$ proves (3).

Every remaining mark in the band is dominated by one of the at most $`8nT`$ native laws in the first count. Any native equality at that scalar reduces to a modular equality, so the modular probability of the prescribed endpoint is at least the native one. A random reference thus fails a threshold $`I\le u`$ somewhere in the band with probability at most $`O(n^3\ln(2n)T^2 Z e^{-u})`$. Taking $`u=2\ln T+\ln Z+16\ln(2n)`$ and summing over at most $`(n+1)^2`$ bands gives an effectively summable bound over all $`n`$. Dyadic rounding costs only an absolute additive constant. This proves (2) for almost every infinite reference, with an additive constant covering its finitely many exceptional widths.

## Choosing one computable word

The bad prefix event at a fixed width is decidable. Form all primitive irreducible factors of the nonzero signed differences through that width, retaining the variable itself when it occurs. For each prime dividing a nonzero resultant of two distinct factors, test all residues at that prime. For the remaining primes, either the word map is injective or the mark is a root of just one factor in the catalogue. In the latter case its entire partition is identical to that at a complex root of the factor. This is because every nonzero signed difference is a product of catalogue factors up to sign. Include all the native partitions in the test as well. The preceding native root count bounds the probabilities of the additional failures. All comparisons can use integer inequalities for the endpoint sizes, collision counts and powers of $`2n`$. [Resultant catalogue for signed word differences](https://arxiv.org/pdf/1810.13363#page=5)

To impose normality, at width $`n`$ also exclude prefixes for which, for some $`m\le\lfloor\ln(2n)\rfloor`$ and some offset modulo $`m`$, an $`m`$-bit pattern has empirical frequency more than $`n^{-1/8}`$ from $`2^{-m}`$ among the complete disjoint $`m`$-blocks at that offset. For fixed $`m`$, offset and pattern, the indicators are independent under fair bits. Hoeffding's inequality and the union bound over at most $`O((\ln(2n))^2 2^{\ln(2n)})`$ choices give another effective summable tail. Avoiding these exclusions for all sufficiently large $`n`$ gives ordinary binary normality.

Start the exclusions at a computable width where their total remaining probability is less than one half. In every prefix cylinder the absolute measure of paths avoiding all exclusions is computable to any desired precision by enumerating exclusions up to a finite cutoff and using their uniform effective tail bound. From a prefix of positive good measure search its two children until a positive lower bound is certified for one of them, choosing the first in a fixed dovetail order. Iteration produces a computable path. Its limit avoids every imposed finite-prefix exclusion. This is an existence algorithm with no efficiency claim.

To pass from (2) to (1), suppose $`x\ne0`$. Until the support fills the prime cycle, adjoining a nonzero summand increases it by at least one. Hence $`Y\lt p`$ implies $`n+1\le Y`$. If $`Y=p`$ and $`n\le p^2\ln(2p)`$, again $`\ln(2n)=O(\ln Y)`$. For larger $`n`$ each nontrivial Fourier coefficient of the fair endpoint law has modulus at most $`\cos(\pi/p)^n\le\exp(-\pi^2n/(2p^2))`$, since every power is nonzero. Fourier inversion gives every atom probability at least $`1/(2p)`$. At $`x=0`$ each of the two endpoint probabilities is $`1/2`$. Increasing one absolute constant handles the finitely many initial widths.

## An explicit sign pattern for the uniform conjecture

There is also a simple explicit choice for the uniform Lehmer question. Concatenate the positive integers in binary, starting $`1\,10\,11\,100\,101\,\ldots`$, and give digit zero sign $`+1`$ and digit one sign $`-1`$. With precisely these signs, take $`n=\lceil\log_2 p\rceil`$. Lehmer's conjecture is equivalent to the existence of a constant $`\delta>0`$ such that at every sufficiently large prime and every mark of order greater than $`\sqrt p`$,

```math
              \#\left\{J:\sum_{i\in J}\sigma_i x^i=0\right\}
                         \le 2^n e^{-\delta n},
              \qquad J\subseteq\{0,\ldots,n-1\}.
```

Indeed Lehmer gives uniform exponential support at high orders, which implies exponential decay of every atom by the rank estimate. Conversely, fix a nontorsion unit $`\alpha`$. Let $`h_m`$ be the Shannon entropy of its width-$`m`$ fair sum. The reference cost $`I_n`$ at $`\alpha`$ is subadditive under concatenation of reference blocks, since matching the endpoint in each block suffices. Split the prefix into disjoint $`m`$-blocks, allowing two partial end pieces, and average over the $`m`$ offsets. The two partial pieces cost at most $`2m\ln2`$. Every complete sliding $`m`$-block is then counted once with weight $`1/m`$. For any normal reference this gives $`\limsup_n I_n/n\le h_m/m`$. The displayed binary concatenation is normal. [Copeland and Erdős, *Note on normal numbers*](https://users.renyi.hu/~p_erdos/1946-01.pdf)

Counting the native sums in their conjugate embeddings gives $`h_m\le m\ln M(\alpha)+O_\alpha(\ln(2m))`$. Taking $`m`$ large proves $`\limsup_n I_n/n\le\ln M(\alpha)`$. Reduction at any prime can only enlarge the reference fiber, and this fixed unit has reductions of order greater than $`\sqrt p`$ on a positive proportion of the primes in every sufficiently large dyadic interval. Thus units with measure arbitrarily close to one violate every proposed $`\delta`$. For the explicit concatenation this proves the uniform equivalence. The all-mark inequalities (1)–(2) were established for the separately constructed word. The exponential upper bound in the displayed finite problem remains open. [High-order reductions and native counting](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Every-prime support criterion](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

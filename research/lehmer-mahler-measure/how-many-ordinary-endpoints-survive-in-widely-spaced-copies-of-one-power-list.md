# Ordinary endpoints on widely spaced copies of one prime-field power list

Let $`n=\lfloor\log_2 p\rfloor`$, and let $`S_n(y)`$ consist of the ordinary binary sums on $`1,y,\ldots,y^{n-1}`$ modulo $`p`$. Put $`K=|S_n(y)|`$ and let $`c`$ be the probability that two independent fair binary words have equal endpoints. Write $`u=c-2^{-n}`$ for the probability of a collision of different words. For an integer stride $`q`$ and number of blocks $`b`$, set

```math
  T_{b,q}(y)=\sum_{j=0}^{b-1}y^{jq}S_n(y).
```

Fix an integer $`C\ge2`$. There is an absolute constant $`D`$ such that, outside $`O_C(2^n/n^4)`$ primes per sufficiently large dyad, the following holds for every mark of order greater than $`2(n-1)^2`$ with $`u>0`$. Uniformly for

```math
 1\le b\le n^C,\qquad
 Q_n=\left\lceil Dn\frac{(\ln n)^4}{(\ln\ln n)^3}\right\rceil
 \le q\le n^C,\qquad
 \delta=\frac{n^{4C+6}}{2^n u},
```

the actual prime-field sumset satisfies

```math
                 |T_{b,q}(y)|\ge\frac{1}{K^{-b}+\delta}.                  \tag{1}
```

Thus along any such sequence with $`K^b/u\le p^{1-\varepsilon}`$ at fixed $`\varepsilon>0`$, the sum retains $`(1-o(1))K^b`$ distinct endpoints. A proportion $`1-o(1)`$ of the $`K^b`$ tuples then have a unique total, since every fiber of size at least two contributes at least half its size to the loss of cardinality. Under the stronger hypothesis

```math
              K^{b\log_2 3}/u\le p^{1-\varepsilon},                      \tag{2}
```

every tuple is distinguished for all sufficiently large primes. A separate estimate for the fair word law, with collision probability $`c_{b,q}`$ on these blocks, is

```math
                  c^b\le c_{b,q}\le c^b+\delta.                          \tag{3}
```

The error is exponentially small relative to the main term whenever $`c^{-b}/u\le p^{1-\varepsilon}`$. For a slow mark with $`K=p^{o(1)}`$ one can choose $`b=\lfloor(1-\varepsilon)\ln p/\ln K\rfloor`$ to get $`|T_{b,q}(y)|\ge p^{1-\varepsilon-o(1)}`$. Here $`c\ge 1/K`$ supplies $`u=p^{-o(1)}`$. The required windows extend past the original $`n`$ sites. These estimates control how much adding distant copies gains while leaving the fixed-band, original-width lower bound unresolved.

## When the different blocks are independent over a number field

Let $`P`$ be a nontorsion monic irreducible unit polynomial of degree $`d\le n`$, with root $`\alpha`$ and $`H=\ln M(P)`$. For a stride $`q\ge n`$ put $`g=q-n`$. The sum of the $`b`$ native block endpoints determines each individual endpoint whenever

```math
                        gH>d\ln(e q).                                    \tag{4}
```

Suppose two different tuples of endpoints agree in total. In the last differing block write $`W`$ for the difference of its words with the starting power removed. Its norm is a nonzero integer. At a conjugate $`z`$ of modulus $`r=e^v>1`$, the sum of all earlier different sites gives $`|W(z)|\le r^{-g}/(r-1)`$. The signed word also gives $`|W(z)|\le n r^{n-1}`$. If $`v\le1/q`$, this implies $`r^g|W(z)|\le en`$. If $`v>1/q`$, the earlier-site bound yields $`r^g|W(z)|\le q`$. At all remaining conjugates $`|W(z)|\le n`$. Multiplication yields $`1\le|\mathrm{Norm}(W(\alpha))|\le(e q)^d\exp(-gH)`$, proving (4). If only the first block differed, equality of the totals would itself contradict the choice of that block. [Lenstra, Section 2, on gaps in sparse polynomials](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1999a/art.pdf#page=4)

Dobrowolski's bound in Voutier's effective form gives $`H\gg(\ln\ln n/\ln n)^3`$ for every such $`d\le n`$, uniformly for large $`n`$. This uses eventual monotonicity of $`\ln\ln d/\ln d`$ and the positive minimum for the finitely many smaller degrees among nontorsion units of bounded measure. Enlarging the absolute $`D`$ ensures (4) at $`Q_n`$ since $`\ln Q_n\sim\ln n`$. The ratio $`(q-n)/\ln(e q)`$ increases thereafter. [Voutier, An effective lower bound for the height of algebraic numbers](https://arxiv.org/abs/1211.3110)

## A comparison valid for all high-order marks of a retained prime

Choose a random difference $`F`$ of two independent width-$`n`$ fair binary words. If it is nonzero, strip its initial monomial, normalize its leading sign, and list its distinct monic noncyclotomic irreducible factors $`P`$. There are at most $`n`$ of them, and each has $`d\le n`$ and $`M(P)\le\sqrt n`$ by Jensen and Parseval. At each mark of the stipulated order, every nonzero returning $`F`$ has a listed factor reducing to zero there. This follows from $`a\le2\varphi(a)^2`$ for the index of every removed cyclotomic factor. Indeed $`\varphi(a)^2/a`$ is a product of $`\ell^{v-2}(\ell-1)^2`$ over exact prime powers $`\ell^v`$ of $`a`$. Only the factor for $`2^1`$ is less than one, and it equals one half.

For each candidate $`P`$ fix one word for every member of the native support $`S_n(\alpha)`$ and one signed word for every member of its difference set. Each choice below produces a signed polynomial $`V`$ on the spaced blocks. Use three independent sampling rules, taking the root $`\alpha`$ to mean a root of the current $`P`$.

1. Sample two independent tuples of $`b`$ uniform native endpoints and take their difference using the fixed representatives.
2. Sample $`b`$ entries independently and uniformly from the native difference set and use their signed representatives.
3. Sample two independent collections of $`b`$ original fair words and take their difference.

For each rule charge its sampling probability at $`p`$ on the event $`V(\alpha)\ne0`$ and $`p\mid \mathrm{Norm}(V(\alpha))`$. For every particular nonzero native value,

```math
 \ln|\mathrm{Norm}(V(\alpha))|
   \le d\ln(bn)+((b-1)q+n-1)\ln M(P)
   \ll_C n^{2C}\ln n .
```

Indeed all $`bn`$ potential coefficients have modulus at most one, since the blocks are disjoint. Each such value costs $`O_C(n^{2C-1}\ln n)`$ dyadic prime divisors. Sum the charges over all three rules, the at most $`n`$ candidates of the sampled $`F`$ and all pairs $`(b,q)`$ in the stated range, and denote the result by $`Z_p(F)`$. For the identically zero word put $`Z_p(F)=0`$. The bound is uniform over the sampled $`F`$, so

```math
 \sum_{2^n\le p\lt2^{n+1}}\mathbb E_F Z_p(F)
         \ll_C n^{4C}\ln n .
```

Discard primes with $`\mathbb E_F Z_p(F)>n^{4C+6}/2^n`$. Their number is $`O_C(2^n\ln n/n^6)=O_C(2^n/n^4)`$. For each remaining prime and each eligible $`y`$ with $`u>0`$, condition on $`F\ne0`$ and $`F(y)=0`$, an event of probability $`u`$. Some such $`F`$ has $`Z_p(F)\le\delta`$. Select one of its factors $`P`$ with $`P(y)=0`$ modulo $`p`$. For this single $`P`$, all three charges for all the stated parameters are at most $`\delta`$. A sampled nonzero native value reducing to zero at $`y`$ is always charged, by its norm. This construction needs no choice of a preferred mark before the prime sieve.

## From the sampled bounds to ordinary endpoints

Put $`N=|S_n(\alpha)|\ge K`$ since reduction takes the full native support onto the modular support. By (4) the native total in rule 1 has exactly $`N^b`$ equiprobable readings. Its modular collision probability is therefore at most $`N^{-b}+\delta`$. Its support is $`T_{b,q}(y)`$, so Cauchy–Schwarz gives (1). The case $`b=1`$ also gives $`N\le K/(1-K\delta)`$ whenever $`K\delta<1`$. For rule 3 let $`c_P\le c`$ be its single-block native collision probability. By (4) its native collision is exactly $`c_P^b`$. The additional modular collision probability is at most $`\delta`$. Conversely equality block by block has probability $`c^b`$ modulo $`p`$. This proves (3).

For rule 2 write $`N_\Delta=|S_n(\alpha)-S_n(\alpha)|`$. If $`N_\Delta^b\delta<1`$, no nonzero native difference tuple can have modular total zero. Indeed each tuple is sampled with probability $`N_\Delta^{-b}`$, and its native total is nonzero by (4) since each coordinate difference is realized by two native endpoints. Distinct modular endpoint tuples with the same total would give such a tuple by lifting each endpoint. Thus all $`K^b`$ modular tuples are distinguished.

For every binary subset-sum set $`A`$ in an abelian group, the cube inequality gives $`|A-A|\le |A|^{\log_2 3}`$. One proof takes lexicographically least binary representatives, and counts their coordinate faces. Every least ternary representative on digits from zero to two for a point of $`2A`$ prescribes a face in the binary representatives by freely splitting its digits equal to one and forcing the bits at the other digits. Every binary splitting is least in its class, since an earlier one would improve the ternary word. The resulting face determines the ternary word. The number of faces of a binary family of size $`a`$ is at most $`a^s`$ for $`s=\log_2 3`$. Splitting into slices of sizes $`v\ge w`$ gives the inductive bound $`v^s+2w^s\le(v+w)^s`$, using the intersection for the crossing faces. Finally $`A-A`$ is a translate of $`2A`$ by digit complementation. [Cube inequality and proof](https://github.com/1337isnot1337/solved-conjectures/blob/a933ca8c9541695b48fbd94298d54e89fad3bed7/research/lehmer-mahler-measure/how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#how-many-signed-differences-a-binary-support-can-have)

Under (2) we have $`K\delta\le n^{O_C(1)}p^{-\varepsilon}`$ and $`b\le n^C`$. Therefore $`N_\Delta^b\delta\le K^{b\log_2 3}\delta(1-K\delta)^{-b\log_2 3}=o(1)`$. This proves the complete recovery claim. The conditions in (1)–(3) are uniform over the full polynomial ranges of strides and numbers of blocks. Ordinary support and fair-word collision use different sampling laws.

## A linear guard can still lose exponentially many endpoint tuples

Let $`\beta=1.176280818\ldots`$ be Lehmer's degree-ten Salem number. For every fixed $`\eta>0`$ there are constants $`\rho,\kappa>0`$ and a set of primes of positive relative lower density with the following property. Each sufficiently large prime in the set has a mark $`y`$ of order greater than $`p^{1/3}`$ for which

```math
 \ln\beta\le\frac{\ln K}{n}\le\ln\beta+\eta,\qquad
 |S_n(y)+y^{n+g}S_n(y)|\le K^2 e^{-\kappa n}
      \quad(0\le g\le \rho n,\ g\text{ an integer}).                     \tag{5}
```

Thus at a fixed positive support exponent even a small linear guard can leave an exponential loss. The constants depend on the chosen band. This example supplies bands near $`\ln\beta`$.

Write $`Y_\ell=|S_\ell(\beta)|`$. For some fixed $`C_\beta`$,

```math
             \beta^\ell\le Y_\ell\le C_\beta\beta^\ell(\ell+1)^8 .
```

At the expanding real embedding the consecutive gaps between binary sums have size at most one. Indeed on adding $`\beta^i`$ the two translates of the previous support have hulls separated by at most one since $`\beta^i\le1+\sum_{j<i}\beta^j`$. This gives $`Y_\ell\ge1+\sum_{i<\ell}\beta^i\ge\beta^\ell`$. For the upper bound use the ten-dimensional Minkowski lattice of $`\mathbb Z[\beta]`$. The expanding coordinate ranges over an interval of length $`O_\beta(\beta^\ell)`$, the contracting coordinate is bounded, and each of the other eight real coordinates is $`O(\ell)`$. Packing disjoint translates of a fixed small Euclidean ball about the lattice points gives the bound. [The polynomial and its real and unit-circle roots](https://mathworld.wolfram.com/LehmersMahlerMeasureProblem.html)

Fix $`0<\eta'<\min(\eta,\ln2/2-\ln\beta)`$. Choose $`M\ge10`$ sufficiently large that $`\ln Y_j/j\le\ln\beta+\eta'`$ for $`j=M,M+1`$. In each dyad choose two distinct primes $`s`$ strictly between $`n/(M+1)`$ and $`n/M`$ by the prime number theorem. If $`\alpha_s^s=\beta`$ with the positive real root, the degree of $`\alpha_s`$ over $`\mathbb Q(\beta)`$ is $`s`$ for all sufficiently large prime $`s`$. Indeed a smaller degree $`r`$ gives a relative norm $`v`$ with $`v^s=\beta^r`$. Since $`\gcd(r,s)=1`$ this would make $`\beta`$ an $`s`$th power in $`\mathbb Q(\beta)`$. The free part of its unit group excludes all sufficiently large $`s`$, since any such root must itself be a unit and $`\beta`$ has nonzero free part.

Native endpoints on the $`s`$ exponent residue classes are independent over $`\mathbb Q(\beta)`$. Each residue class contains $`M`$ or $`M+1`$ consecutive powers of $`\beta`$ after normalization. Thus the native width-$`n`$ support size $`K_s`$ satisfies $`\beta^n\le K_s\le\exp((\ln\beta+\eta')n)`$. At both candidate indices all distinct native endpoints of one block remain distinct at every reduction except at $`o(2^n/n)`$ primes of the dyad. In fact each nonzero difference norm has logarithm at most $`10s\ln n+(n-1)\ln M(\alpha_s)`$, with $`M(\alpha_s)=M(\beta)=\beta`$ by the relative degree and heights. Summing the count of dyadic prime divisors over the two sets of at most $`K_s^2`$ differences costs $`O(K_{\max}^2\ln n)=o(2^n/n)`$, where $`K_{\max}=\max_s K_s`$.

Use the positive-density set of primes splitting completely in the splitting field of the fixed polynomial of $`\beta`$. Outside a density-zero set every reduced root $`x`$ has order greater than $`p^{1/3}`$. A smaller order costs a prime divisor of some nonzero $`\mathrm{Norm}(\beta^j-1)`$, $`j\le2^{(n+1)/3}`$. The sum of the log norms is $`O(2^{2n/3})`$ by the product over conjugates. Primes with both candidate indices dividing $`p-1`$ lie in one residue class modulo their product, costing $`O_M(2^n/n^2+1)`$ integers per dyad. Choose a remaining index $`s`$ coprime to $`p-1`$ and the unique root $`y^s=x`$ in the prime field. Its order is at least the order of $`x`$. Evaluation at $`y`$ is a reduction of $`\alpha_s`$ since its integral presentation over $`\mathbb Z[\beta]`$ is given by $`T^s-\beta`$. By the preceding sieve, $`K=K_s`$ at every retained prime. [Fixed-field splitting and order estimates in the same setting](https://github.com/1337isnot1337/solved-conjectures/blob/9047cd9e82532c5352e24925b20d0ab5d6ae5afe/research/lehmer-mahler-measure/when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

Take $`\rho=1/(2(M+1))`$. The two physical blocks are separated by $`g<s`$. In each residue class the omitted consecutive sites therefore number zero or one, and each occupied interval has length $`M`$ or $`M+1`$. Lehmer's polynomial

```math
 P(T)=1+T-T^3-T^4-T^5-T^6-T^7+T^9+T^{10}
```

gives two distinct endpoint pairs with the same total in every such class. Place its first two exponents in the last two positions of the first occupied interval. The coefficient at exponent two is zero, so either possible guard permits the rest of the polynomial in the second interval. The first piece evaluates to a nonzero multiple of $`1+\beta`$. Splitting positive and negative coefficients into two binary readings proves the assertion for each class. Each class has at most $`Y_{M+1}^2`$ ordered input pairs, hence loses a fraction at least $`Y_{M+1}^{-2}`$ of its number of possible sums relative to that input count. Multiplication over the $`s`$ independent classes gives native support size at most $`K_s^2(1-Y_{M+1}^{-2})^s`$. Reduction only decreases this size. Since $`s>n/(M+1)`$, (5) follows with $`\kappa=Y_{M+1}^{-2}/(M+1)`$ for all the indicated guards at the same mark.

## The fixed-band question can be stated using width doubling alone

For $`0\le g\le n`$ there is a finite comparison at every prime and mark. The unguarded block of $`2n`$ sites and the two blocks with guard $`g`$ share $`2n-g`$ sites. Each extra piece is a single translated interval of length $`g`$. Writing $`K_g=|S_g(y)|`$ gives

```math
 K_g^{-1}\le
 \frac{|S_n(y)+y^{n+g}S_n(y)|}{|S_{2n}(y)|}
 \le K_g\le2^g .                                                         \tag{6}
```

Indeed the common subset-sum set is contained in both supports, and adding either omitted piece multiplies its size by at most $`K_g`$. Thus all sublinear guards have the same exponential rate as the unguarded $`2n`$ sites.

Lehmer's conjecture is equivalent to the following assertion. There exists $`0<a<\ln2/4`$ such that for every $`\varepsilon>0`$, on a set of primes of relative density one, every mark $`y`$ of order greater than $`p^{1/3}`$ with $`a\le(\ln K)/n<2a`$ satisfies

```math
                       |S_{2n}(y)|\ge K^2e^{-\varepsilon n}.             \tag{7}
```

To prove the forward implication, the finite-field equivalence of Breuillard and Varjú supplies an absolute positive lower support exponent at every such mark outside a relative-density-zero prime set, assuming Lehmer. Their width indexed by maximum polynomial degree differs from this site's width by a bounded number of digits, which costs only a bounded factor in the support. Choosing sufficiently small $`a`$ makes this band empty there. [Breuillard and Varjú, Theorem 4(c)](https://arxiv.org/pdf/1810.13363#page=3)

For the converse suppose Lehmer fails and fix any such $`a`$. For a nontorsion unit $`\gamma`$ define $`r(\gamma)=\lim_{\ell\to\infty}\ln|S_\ell(\gamma)|/\ell`$. The limit is the infimum by submultiplicativity. In the Minkowski lattice, the support is bounded above by $`O_\gamma((\ell+1)^{[\mathbb Q(\gamma):\mathbb Q]} M(\gamma)^\ell)`$ by the coordinate-box proof above. Thus $`r(\gamma)\le\ln M(\gamma)`$. Some conjugate of $`\gamma`$ has modulus strictly greater than one. Taking a sufficiently large power makes its modulus at least two and separates all binary words by their leading differing digit, so large powers have rate $`\ln2`$. Finally $`r(\gamma^2)\le2r(\gamma)`$ by inclusion of the even sites in a full block.

Failure of Lehmer gives a nontorsion unit with $`\ln M(\gamma)<a`$. Indeed a polynomial with measure strictly between one and two has an irreducible noncyclotomic factor of measure below two with leading and nonzero constant coefficients of modulus one, after removing initial monomials. Take the first dyadic power $`\beta`$ of $`\gamma`$ whose rate is at least $`a`$. Then $`a\le r(\beta)<2a<\ln2/2`$. A nonzero signed polynomial vanishes at $`\beta`$, since at a large fixed width there are fewer than $`2^\ell`$ endpoints. Strip its initial monomial so its constant coefficient is nonzero. Placing that coefficient in the last position of one block and the remaining coefficients in the next block yields a collision between two distinct endpoint pairs whenever each block is at least the degree of this polynomial.

Repeat the radical construction proving (5) with this fixed unit. Choose $`M`$ larger than the degree of the signed return and large enough that $`\ln Y_j/j<2a`$ for $`j=M,M+1`$; both rates are at least $`r(\beta)\ge a`$. The native one-block exponent is below $`2a<\ln2/2`$, so the same two-index prime sieve preserves the entire native single-block support on its positive-density set of split primes. For complex $`\beta`$ choose any complex $`s`$th root. The relative norm argument for the degree, the presentation over $`\mathbb Z[\beta]`$ and the Mahler measure identity all still hold, with the fixed degree of $`\beta`$ replacing ten. At guard zero, every lane loses at least one input pair by the signed return. Consequently the resulting high-order marks satisfy $`a\le(\ln K)/n<2a`$ and

```math
                      |S_{2n}(y)|\le K^2 e^{-\kappa n}
```

with one fixed $`\kappa=\kappa(\beta,M)>0`$. This contradicts (7) for $`\varepsilon=\kappa/2`$. By (6) the same construction gives an exponential loss for every guard up to $`\kappa n/(2\ln2)`$, with a possibly smaller exponent. The unresolved inequality in (7) concerns the change of the measured support between widths $`n`$ and $`2n`$ at the same mark.

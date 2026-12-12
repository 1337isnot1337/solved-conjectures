# How many multipliers can have binary support below the Lehmer number threshold?

Let $`\tau=1.176280818\ldots`$ be Lehmer's number, $`s=\ln\tau`$ and $`B=s/\ln2=0.234232521\ldots`$. At an odd prime put $`n=\lceil\log_2p\rceil`$ and let $`S_n(x)`$ be the set of sums of subsets of $`1,x,\ldots,x^{n-1}`$ in the prime field. Count the multipliers $`x`$ of order greater than $`\sqrt p`$ with $`|S_n(x)|\le p^B`$. On every sufficiently large dyad $`X<p\le2X`$, outside $`X^{2B+o(1)}`$ primes (at most $`X^{0.46847}`$), the count is at most

```math
                                p^{0.00472}.                              \tag{1}
```

At each counted multiplier the complete partition of the original binary words by their endpoint equals the partition at a root of one reciprocal irreducible monic unit polynomial $`P`$ reducing to zero at $`x`$. With $`d=\deg P`$ and $`H=\ln M(P)`$, the polynomial satisfies

```math
 d/n\lt0.054951,\qquad H\lt0.16237,\qquad
                  dH/(2\ln p)\lt0.00472.                                \tag{2}
```

The number among (1) whose label has $`M(P)\ge\tau`$ is at most $`p^{0.00000173}`$. Every multiplier with $`|S_n(x)|\le p^{0.2342190}`$ on these primes must have $`M(P)<\tau`$. The earlier small-rate catalogue gives a bound as the prescribed support exponent tends to zero. Here the support exponent is fixed numerically, and the count includes the full interval from zero to $`B`$. The bound $`O(\ln p)`$ for any fixed open interval inside this range remains open. [Earlier small-rate catalogue](the-density-of-slow-multipliers-at-orders-near-the-square-root.md#counting-native-labels-for-the-support-test) · [The interval criterion](counting-multipliers-in-one-interval-of-binary-subset-sum-sizes.md)

## Finding one label before preserving every endpoint

Write $`u_n(x)=\Pr(W(x)=0)`$, where $`W`$ is the difference of two independent fair binary polynomials of width $`n`$. The support hypothesis gives $`u_n(x)\ge p^{-B}`$ by Cauchy–Schwarz. Draw two independent differences $`W,W'`$. If neither is identically zero, form the monic squarefree part $`D`$ of their product after removing powers of $`T`$. Its degree is at most $`2n`$, and $`M(D)\le n`$ by Parseval and Jensen. For each such pair the number of marks on the dyad where $`D`$ has a repeated root is $`O(\ln(2n))`$. Indeed $`\ln|\mathrm{disc}(D)|\le (\deg D)\ln(\deg D)+2(\deg D)\ln M(D)`$ by the Vandermonde determinant bound. Distinct repeated linear roots cost separate factors of $`p`$, by the rank loss of multiplication by $`D'`$ in the power basis modulo $`p`$. Constant polynomials have no such roots. [Discriminant accounting](when-the-entire-binary-collision-bridge-lifts-at-the-original-width.md#one-sampled-polynomial-per-source)

Average this estimate over both words, separately at the at most two widths on the dyad. Discard primes having a mark where the joint probability of two nonzero returns and a repeated root exceeds $`(2X)^{-2B}/n`$. There are at most $`X^{2B+o(1)}`$ such primes. At a passing mark the conditional probability of a repeated root given two nonzero returns is $`o(1)`$, since the all-zero difference has probability $`2^{-n}`$. Assign each nonzero returning word one marked irreducible factor. Distinct assignments for the two words force a repeated root of $`D`$. The sum of squares of the label probabilities is therefore $`1-o(1)`$, so their largest probability is $`1-o(1)`$. At that label the native collision probability $`u_n(P)`$ is at least $`(1-o(1))p^{-B}`$, uniformly over the retained marks. A signed polynomial with its ends trimmed has leading and constant coefficients of modulus one. Its marked factor is a unit. It is nontorsion since a root of $`\Phi_j`$ reduces to order dividing $`j`$, and $`\varphi(j)\ge\varphi(\mathop{\mathrm{ord}}_p x)>n`$ for the orders in question.

For any nontorsion unit the native collision cost divided by $`n`$ satisfies, at every integer $`t\ge1`$,

```math
 -\frac1n\ln u_n(P)\ \ge\ A_t(H)+\min(d/n,1/t) C_t(H),\qquad
 A_t(H)=\frac{C_t(0)-C_t(H)}t,\quad
 C_t(H)=\ln\sum_{j\in\mathbb Z}\exp[-j^2e^{2tH}/t].                     \tag{3}
```

This is the finite reflected Gaussian inequality on all consecutive sites. Its rank term includes the relative degree when fields shrink on taking powers. In particular $`A_t`$ is increasing. Since $`A_3(0.16237)>0.1623606>s`$, all our labels have $`H<0.16237`$ for sufficiently large $`X`$. Smyth's nonreciprocal lower bound is larger than this cap in logarithmic units. Every label is therefore reciprocal. Also $`d\le(B+o(1))n`$ since its first $`d`$ power-basis bits are independent. The Dubickas–Konyagin reciprocal polynomial count for any fixed positive cap $`h`$ is at most $`\exp[(1/2+o_h(1))dh]`$ in degree $`d\to\infty`$. The bounded degrees contribute finitely many polynomials. Thus there are at most $`X^{0.028}`$ possible labels at this stage. [Finite reflected Gaussian bound (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression) · [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169) · [Dubickas–Konyagin, Theorem (ii)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)

For each candidate and width choose one representative of each distinct native endpoint, stopping after $`\lceil2(2X)^B\rceil`$ representatives if necessary. Write $`V`$ for their number. Each pair of different representatives has a nonzero difference norm of log modulus at most $`d\ln n+nH=O(n\ln n)`$. A merger at any field root forces $`p`$ to divide this norm. Summed over dyadic primes, the number of pairs merging at some root is $`O(V^2\ln(2n))`$. Discard each prime for which this number exceeds $`V/n`$ for any candidate. This costs $`X^{B+0.028+o(1)}`$ primes, since the charge was normalized by $`V`$. The retained marks have at least $`V(1-1/n)`$ different images. At a passing mark the cap cannot have been reached. Consequently the full native support $`Y_n(P)`$ satisfies $`Y_n(P)\le (1+o(1))p^B`$ before any requirement that individual differences be preserved.

## Counting labels by the product of degree and measure

Put $`z=d/n`$, $`q=\lfloor n/d\rfloor`$ and $`l=n-qd`$. The native support satisfies

```math
                     Y_n(P)\ge (q+1)^{d-l}(q+2)^l .                      \tag{4}
```

Indeed the number of distinct binary sums of a list of rational vectors is at least its number of independent sublists. On adding a nonzero vector, each occupied line parallel to it gains at least one point; these lines count the sums in the quotient. This gives the same deletion and contraction induction as for independent sublists. The first $`qd`$ vectors form $`q`$ disjoint bases, and the last $`l`$ vectors are independent. Fix a subset of $`i`$ of those last vectors and quotient by its span. Each of the $`q`$ original bases still spans this $`d-i`$ dimensional quotient. Retain a basis from each; any $`j`$ independent vectors have at least $`q(d-i-j)`$ possible continuations. Counting ordered extensions and dividing by factorials gives at least $`(q+1)^{d-i}`$ independent sublists. Summing over the subsets of the last $`l`$ vectors gives (4). [Deletion and contraction for binary sums](why-two-adjacent-power-bases-exceed-three-to-the-degree.md#independent-subsets-and-binary-sums)

The log lower bound in (4) divided by $`n`$ is the increasing piecewise linear function with values $`\ln(q+1)/q`$ at $`z=1/q`$. At $`z_0=0.054951`$ it is greater than $`0.1623580>s`$, proving $`z<z_0`$. To use the height and rank simultaneously, put $`a=\tfrac12\ln(4\pi)`$. Poisson summation gives $`C_4(0)\ge a`$ and $`C_4(H)\le a-4H+0.000043`$ throughout $`0\le H\le0.16237`$. Indeed the logarithmic remainder is at most $`2e^{-v}/(1-e^{-3v})`$ with $`v=4\pi^2 e^{-8H}`$. With $`t=4`$ the coefficient of $`C_4(H)`$ in (3) is $`z-1/4<0`$. It follows that

```math
 zH\ \le\ \frac{z(s+0.000043/4-az)}{1-4z}+o(1).
                                                                            \tag{5}
```

The rational function on the right increases through $`z_0`$: its derivative has numerator $`s+0.000043/4-2az+4az^2>0`$. Its value at $`z_0`$ divided by $`2\ln2`$ is less than $`0.004717`$. Partition the bounded height interval into fixed mesh intervals and apply the Dubickas–Konyagin count on each using its upper endpoint and the largest allowed degree. The mesh can be made sufficiently fine that the number of candidate polynomials, including their degrees as a root multiplicity bound, is at most $`X^{0.00472}`$, with a strict exponent margin. Pairwise resultants between distinct candidate polynomials discard at most $`X^{0.00944+o(1)}`$ primes by the bound $`\ln|\mathrm{Res}(P,Q)|=O(n^2)`$. Hence at any retained mark at most one candidate can reduce to it.

## How many signed differences a binary support can have

For elements $`a_1,\ldots,a_N`$ of any abelian group write $`S`$ for their binary subset sums and $`mS`$ for the sum of $`m`$ copies of $`S`$. For every integer $`m\ge2`$,

```math
       |mS|\le |S|^{\log_2(m+1)},\qquad
       |S-S|=|2S|\le |S|^{\log_2 3}.                                    \tag{6}
```

Indeed $`-S=S-\sum_i a_i`$. Choose the lexicographically first binary representative of each value in $`S`$, and denote their family by $`\mathcal F`$. For a lexicographically first representative $`v\in\{0,\ldots,m\}^N`$ of a value of $`mS`$, take all binary words $`w`$ such that $`v-w\in\{0,\ldots,m-1\}^N`$. Each belongs to $`\mathcal F`$: replacing it with an earlier word with the same sum would give an earlier representative of $`v`$ within the larger cube. These feasible words form a coordinate face. It prescribes zero where $`v_i=0`$, one where $`v_i=m`$, and both choices elsewhere. A face of dimension $`j`$ can arise from at most $`(m-1)^j`$ vectors $`v`$. Thus $`|mS|`$ is bounded by the sum of these weights over the nonempty faces contained in $`\mathcal F`$.

Put $`c=\log_2(m+1)`$. The weighted face count of any binary family is at most the $`c`$th power of its size. Splitting on a cube coordinate, the count is the sum of the counts for the two slices plus $`m-1`$ times the count for their intersection. Induction with slice sizes $`a\ge b`$ gives at most $`a^c+m b^c\le(a+b)^c`$. For $`b>0`$ the last inequality follows from the increase of $`(1+t)^c-t^c`$ for $`t=a/b\ge1`$, with equality at $`t=1`$. The empty slice and dimension-zero cases give the remaining induction endpoints. This proves (6). The standard coordinate basis attains equality at every $`m`$. More generally, equality in the face bound for a nonempty family forces a single coordinate subcube: the two slices must either coincide or include an empty one, and induction applies. If the group is torsion-free, the generators are all nonzero, and two binary words coincide in value, (6)'s first inequality is strict. Otherwise the canonical family would be a proper coordinate subcube containing the zero word. The free coordinates alone would then give all of $`S`$, although adding any omitted nonzero generator strictly enlarges that finite set. Fixed-dimensional face counts are also maximized by initial segments of binary order. [Subcubes of the binary cube](https://arxiv.org/abs/2405.19066)

Apply (6) only to refined candidates whose **full** native support has size at most $`\lceil2(2X)^B\rceil`$. The normalized sieve above shows that these include every passing mark. Choose one signed representative for each nonzero native difference. Its nonzero integral norm costs $`O(\ln(2n))`$ possible dyadic primes, as above. Thus any merger of unequal native endpoints at any root can be forbidden at a total cost of $`X^{B\log_2 3+0.00472+o(1)}`$ primes. This exponent is strictly below $`2B`$, as are both the normalized support sieve and the distinct-label resultant sieve. The first discriminant sieve therefore gives the asserted overall bound $`X^{2B+o(1)}`$. Every native equality already survives reduction, so the entire partition agrees and (1)–(2) follow.

## Labels at or above the known example

For $`H\ge s`$, the height term alone in (3) costs at least $`A_3(s)>0.16234828`$. Since $`C_3(0.16237)>0.63458`$, the joint bound gives $`z<0.00001472`$ for sufficiently large $`X`$. Applying the same reciprocal count with $`H<0.16237`$ gives at most $`p^{0.00000173}`$ such roots. Also $`A_3(s)/\ln2>0.2342190`$, so the exact support comparison excludes these labels entirely below the stated smaller exponent. All the numerical bounds from (3) may be verified by summing over $`|j|\le12`$; the discarded positive tail is at most $`2e^{-169/t}/(1-e^{-27/t})`$ for $`H\ge0`$.

There is a further exclusion at the inclusive cutoff $`p^B`$. Suppose $`\alpha`$ is a root of the label and $`\beta=\alpha^k`$ satisfies $`[\mathbb Q(\alpha):\mathbb Q(\beta)]=k`$. Write $`m`$ for the number of conjugates of $`\beta`$ outside the unit circle, counting both members of complex pairs. If $`mH\le\ln2`$, then $`Y_j(\beta)\ge e^{jH}`$ for every $`j`$. Indeed $`\ln M(\beta)=H`$ by multiplicativity of height and the relative degree. On the expanding real space of dimension $`m`$ the inverse multiplication has determinant of modulus $`e^{-H}`$ and a cyclic digit vector. The Hare–Sidorov determinant criterion gives positive volume to its two-digit attractor. Its level-$`j`$ cover by translates of its image of volume $`e^{-jH}`$ times the original proves the inequality. For $`m=1`$ it also follows because the two copies cover an interval. The $`k`$ residue classes of exponents are linearly independent over $`\mathbb Q(\beta)`$. Multiplying their support sizes gives $`Y_n(\alpha)\ge e^{nH}`$. Thus for $`H\ge s`$ such a label cannot pass: $`e^{nH}\ge 2^{nB}>p^B`$ at an odd prime. In particular this rules out every label in the upper height range with at most four expanding conjugates, and all full-degree radicals of Salem units in that range. [Hare–Sidorov, multidimensional Theorem 1.1](https://arxiv.org/abs/1506.08714) · [Expanding-space volume proof](the-width-of-a-single-collision-with-no-prime-square-lift.md#when-the-first-width-constant-is-exact)

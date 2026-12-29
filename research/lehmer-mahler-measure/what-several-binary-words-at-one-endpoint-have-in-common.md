# What several binary words at one endpoint have in common

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$ and $`Q=\ln p`$. A signed word is a polynomial with coefficients in $`\{-1,0,1\}`$. Its width is the number of sites from its first through its last nonzero coefficient. Let $`L(p,x)`$ be the smallest width of a nonzero signed word vanishing at $`x`$ whose complex roots contain no inverse pair off the roots of unity. Write $`H(P)=\ln M(P)`$ for logarithmic Mahler measure. [The finite reversal test](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md)

Fix an integer $`r\ge3`$ and $`\epsilon>0`$. Draw $`r`$ independent uniform binary words of length $`m`$, conditioned on all their evaluations at $`x`$ being equal. Let $`\mu_s`$ be the ordinary probability of endpoint $`s`$, and set
```math
                 A_r=-\frac{1}{r-1}\ln\sum_s\mu_s^r .
```
Take any entropy budget $`A_r\le B`$ such that $`B\to\infty`$ and $`b=B/m\to0`$. For a monic irreducible polynomial $`P`$, two words agree at $`P`$ if they have the same remainder modulo $`P`$ over the rationals. With probability at least $`1-e^{-c(r,\epsilon)B}`$ the words are distinct and at least one of the following holds.

1. Some sampled difference passes the reversal test, meaning that it has no nontorsion pair of inverse complex roots.
2. All $`r`$ words agree at a single reciprocal nontorsion irreducible $`P`$ of height at most $`(1+\epsilon)b`$.
3. At least two agree at a reciprocal nontorsion irreducible $`P`$ with
```math
                 H(P)\le\left(\frac{r-1}{2r-3}+\epsilon\right)b.           \tag{1}
```
If no sampled difference passes, on the same event there is also a reciprocal nontorsion $`P`$ at which a class of $`k\ge2`$ sampled words satisfies
```math
                            H(P)\le(k/r+\epsilon)b.                        \tag{2}
```
The coefficient in (1) approaches $`1/2+\epsilon`$ as the fixed sample size grows. All conclusions concern the observed words at the specified width. A common native factor need not reduce to zero at $`x`$.

In particular one may take exactly the **original width** $`m=\lceil\log_2p\rceil`$ and $`B=A_r`$ at every mark of order greater than $`\sqrt p`$ with collision entropy $`E=-\ln\sum_s\mu_s^2=o(m)`$. Indeed $`E/2\le-\ln\max_s\mu_s\le A_r\le E`$ by the ordering of Rényi entropies and $`(\max_s\mu_s)^2\le\sum_s\mu_s^2`$. The high-order dissociation estimate yields $`E\gg m(\ln\ln m/\ln m)^3\to\infty`$. If $`L(p,x)>m`$, the first alternative is absent. Also $`A_r\le Q`$ at every mark, so for $`Q=o(m)`$ taking $`B=Q`$ gives failure at most $`p^{-c(r,\epsilon)}`$ without any order assumption. [Original-width dissociation estimate](how-the-depth-of-a-scattering-channel-controls-the-exceptional-multiplier-count.md#applying-the-two-estimates)

## The finite list of factors

Write $`A_i`$ for the sampled binary polynomials before conditioning. The conditioning event has probability $`e^{-(r-1)A_r}\ge e^{-(r-1)B}`$. Thus an unconditional exceptional event of probability $`e^{-rB+o(B)}`$ costs at most $`e^{-B+o(B)}`$. A given difference $`A_i-A_j`$ is identically zero with probability $`2^{-m}`$. Every nonzero difference under the conditioning vanishes at $`x`$. If there is a passing edge the first alternative holds, so we may restrict attention to samples with a pair of inverse nontorsion roots on every edge.

The native inverse-pair tail bounds the unconditional probability that a nonzero difference has any such pair whose minimal polynomial has height $`H\ge rb`$ by $`\exp[-rB+o(B)]`$. That estimate includes inverse roots arising from distinct nonreciprocal irreducibles. At height below $`rb=o(1)`$, Smyth's bound forces the minimal polynomial itself to be reciprocal. The extreme nonzero coefficients of a signed word have absolute value one, so its roots other than zero are algebraic units. [Native inverse-pair tail, (3)](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#the-rate-for-a-random-word-over-the-integers) · [Smyth's nonreciprocal lower bound](https://doi.org/10.1112/blms/3.2.169)

Degrees can also be bounded before conditioning. The reduction of $`A_i-A_j`$ modulo two is uniform on all polynomials of degree below $`m`$, including zero. A monic reciprocal divisor of degree $`d`$ reduces to a monic reciprocal polynomial, of which there are at most $`2^{\lceil d/2\rceil}`$ over $`\mathbb F_2`$. Each divides the reduced word with probability $`2^{-d}`$ for $`d<m`$. Summing over $`d\ge4rB`$ costs $`O(2^{-2rB})`$. Outside an event of conditional probability at most $`e^{-c_r B}`$, every edge either passes or has a factor in the fixed catalogue of reciprocal nontorsion irreducibles of degree at most $`4rB`$ and height at most $`rb`$.

The logarithm of the catalogue size, with one added to its cardinality, is $`O_r(Bb+\sqrt B+\ln(2B))=o(B)`$. Indeed Dubickas and Konyagin bound the degree-$`d`$ count by $`\exp[O(drb+\sqrt d)]`$ in this range. Thus assigning one catalogue polynomial to each of the $`\binom r2`$ unordered pairs gives $`\exp(o(B))`$ possible assignments. [Dubickas and Konyagin, inequality (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

## The cost of equal remainders

Fix one assignment. For each assigned factor $`P`$, join pairs assigned that factor and take the connected components of the resulting graph, keeping those of size at least two. Each component requires all its words to agree modulo $`P`$. The resulting sets cover all pairs of indices. A given factor may produce several disjoint components.

Reveal the words in order. Whenever a new vertex belongs to a component having an earlier vertex, its word must take one prescribed residue at that component's factor. All factors imposed on this vertex are distinct. By the Chinese remainder theorem over $`\mathbb Q[T]`$ they prescribe at most one residue modulo their product. If its logarithmic Mahler measure is $`s`$, the largest possible mass of a length-$`m`$ ordinary word in one residue is at most $`e^{-m I(s)}`$, where $`I(s)=s+O(s^2)`$ near zero. The empty product costs nothing. There are only $`O_r(1)`$ constraints and every $`s=O_r(b)`$. Each component imposes its factor once on every word after its first. Thus the unconditional probability of the assignment is at most
```math
 \exp\left[-m\sum_C(|C|-1)H(P_C)+O_r(mb^2)\right].                      \tag{3}
```
The sum includes separate components of the same factor. The word still to be revealed is independent of the past, so the largest-atom bound applies to all previously specified remainders. [Largest residue of a monic unit polynomial](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For any fixed $`\delta>0`$, (3), the catalogue count and the conditioning probability show that assignments costing more than $`(r-1+\delta)b`$ altogether have conditional probability $`e^{-(\delta+o(1))B}`$. On the remaining event, either a sampled edge passes or there is an assignment under this budget.

If it has a component of size $`r`$, its factor costs $`(r-1)H(P)`$. Otherwise every component is a proper subset and
```math
                            \sum_C(|C|-1)\ge 2r-3.                       \tag{4}
```
For three vertices all three pairs must then occur separately. For the induction, if a component of size $`r-1`$ occurs, the sets through its missing vertex must cover its $`r-1`$ incident pairs, costing at least $`r-1`$ in addition to the first $`r-2`$. If no such component occurs, delete one vertex. It belongs to at least two components, since any single component covering all its incident pairs would have size $`r`$. Deletion drops the cost by at least two and leaves a proper-set cover of all pairs on the other $`r-1`$ vertices, with singletons discarded. This proves (4). The two cases give (1) or the common factor by taking $`\delta`$ small enough in terms of $`r,\epsilon`$. The cost $`2r-3`$ is attained by one set of size $`r-1`$ and the $`r-1`$ pairs through the remaining vertex.

Finally $`\sum_C |C|(|C|-1)\ge r(r-1)`$ by pair coverage, and $`\sum_C(|C|-1)\ge r-1`$. If every component's height exceeded $`(|C|/r+\epsilon)b`$, their sum in (3) would exceed $`(r-1)(1+\epsilon)b`$. Choosing $`\delta<(r-1)\epsilon`$ proves (2), since the full equal-remainder class contains the component. The argument identifies a native agreement across several words from a single endpoint fiber. Whether it always identifies a factor marked at the original multiplier remains open.

## A prescribed fiber and a growing sample

For any specified endpoint $`s`$ of mass $`\mu_s>0`$, one may instead draw all the words independently inside that particular fiber. The unconditional cost of the conditioning event is $`\mu_s^r`$, so the same proof gives (1) and (2), with the passing alternative, for every budget $`B\ge r\ln(1/\mu_s)/(r-1)`$ in the stated range. In particular one may use the modal fiber at an original-width high-order slow mark, since $`E/2\le\ln(1/\max_s\mu_s)\le E`$.

In either sampling law let $`r\to\infty`$ with $`r^5 b=o(1)`$ and $`r^5=o(B)`$. Then, with probability at least $`1-\exp[-B/4+o(B)]`$, either a sampled difference passes, all $`r`$ distinct words agree at a reciprocal nontorsion factor of height at most $`[1+1/(4(r-1))]b`$, or a pair agrees at one of height at most
```math
                       \frac{r-1+1/4}{2r-3}\,b=(1/2+O(1/r))b.             \tag{5}
```
At original width, one can take $`B=A_r`$ and $`r=\lfloor\min((m/E)^{1/6},E^{1/6})\rfloor`$ on every high-order slow sequence. Both conditions follow uniformly from $`E/2\le A_r\le E`$.

Here the errors can be counted explicitly. The height cutoff $`rb`$ costs $`\exp[-rB+o(B)]`$ per edge before conditioning since $`r\exp(-c/(rb))=o(1)`$. The reciprocal mod-two sum beyond degree $`4rB`$ and the probability $`2^{-m}`$ of an identically zero edge are smaller. The $`O(r^2)`$ edges leave total conditional error at most $`\exp[-B+o(B)]`$. Labelling all edges has logarithmic cost $`O(r^4Bb+r^{5/2}\sqrt B+r^2\ln(2+rB))=o(B)`$ by the same degree count with its absolute constants. At a vertex, each distinct incident color uses at least one of its $`r-1`$ incident edges. Thus its prescribed product has logarithmic measure at most $`r^2 b`$, and all the quadratic errors in the native atom bound sum to $`O(mr^5b^2)=o(B)`$. The probability bound after (3) therefore holds at the budget $`(r-1+1/4)b`$ with failure at most $`\exp[-B/4+o(B)]`$. The two cases of (4) give (5).

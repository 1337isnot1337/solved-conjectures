# Orders of consecutive gaps above any fixed multiple of the mean

OpenAI Codex and Cinna Davis, 26 December 2026

Write $`d_n=p_{n+1}-p_n`$. Fix $`k\ge3`$, $`C>0`$ and $`R>1`$. Rank $`k`$ distinct gaps from smallest to largest, using rank 1 for the smallest. Count a starting prime $`p_n`$ only when $`p_n,\ldots,p_{n+k}`$ all lie in $`(X,2X]`$, every gap $`d_{n+j}`$ exceeds $`C\log p_{n+j}`$, and the larger of any two of the $`k`$ gaps exceeds $`R`$ times the smaller.

**Consequence of the weighted chain estimate.** There is $`c=c(k,C,R)>0`$ such that, for every sufficiently large $`X`$, the following orders each occur at least $`cX/\log X`$ times.

* For $`k=3`$ all six orders occur this often.
* For $`k\ge4`$ twelve fixed orders occur this often. They consist of a monotone run followed by the maximum, or a monotone run followed by the maximum and then the smallest or the second largest gap, together with their reversals. In particular, for four gaps the orders before reversal are $`1234,3214,2341,3241,1243,2143`$.
* For $`k\ge4`$, at least $`\max(4k-4,k!/1000^k)`$ different orders occur this often. The set in this last assertion may depend on $`X`$.

Each of the fixed orders in the first two assertions has positive lower density among starting primes. The last gives a lower bound for the number of frequent orders on each interval. Equal frequencies and occurrence of all orders for general $`k`$ remain open.

The constructions adapt Ziyu Neroli, *The order of consecutive prime gaps*, §§3–5, https://doi.org/10.5281/zenodo.25158080 . Theorem 4.4 there gives all six orders with positive frequency for triples in a small upper span. Theorems 3.2 and 5.2 count orders recurring with fixed integer vectors. Here we use the moment estimate in *A positive proportion of chains of large prime gaps* to prescribe an arbitrarily large lower scale at positive frequency. We vary the order of the internal block sizes and count how much is lost when a cell contains several primes.

## Moment estimate and gaps

Choose a finite list of $`N`$ locations in increasing order. The distances between consecutive locations will be $`A^j`$ in some order, one for each $`0\le j\lt N-1`$, with $`A>R+1`$. Multiply all of them by a common factor greater than $`C+1`$. A gap between any two locations consists of consecutive elementary distances. Its largest power determines its rank among gaps using disjoint sets of elementary distances, since $`A^j>R\sum_{i\lt j}A^i`$. Call its largest power the dominant boundary. As the list is finite, these strict comparisons and the required lower bounds survive a sufficiently small fixed error in the normalized positions. We take windows of that small fixed width in units of $`\log X`$. The replacement of $`\log X`$ by $`\log p_{n+j}`$ costs a relative $`o(1)`$.

Put $`K=21/5`$. Given $`M>0`$, apply the chain proof with mean $`M/N`$ in each window and with the intervening region suppressed. For every fixed collection of groups $`I`$ of windows we can take the errors below arbitrarily small. Write $`Y_I`$ for the prime count in the group and $`U`$ for the total in the windows. In the weighted measure,
```math
 \left|E_*U-M\right|\lt \xi,\qquad
 E_*\binom{Y_I}2\le \frac K2\left(\frac{M|I|}{N}\right)^2+\xi .
```
The probability of a prime between the windows outside their union is less than $`\xi`$. This uses the factorial bound on each union, with all windows belonging to one region. We will fix the groups and then take $`\xi`$ sufficiently small. A fixed positive probability bounded away from zero in this measure, with the intervening region empty, gives $`\gg X`$ ordinary translates by Cauchy–Schwarz. We discard $`O(\log X)`$ translates to keep all primes inside the dyadic interval. Each starting prime can be counted by only $`O(\log X)`$ translates since the full list has fixed normalized length.

## A large gap near the end of the run

Use 100 consecutive blocks of equal size and $`M=1000k`$. Take $`N`$ a large multiple of 100. Put $`J=\sum_B Y_B^2`$ for the sum over blocks. For sufficiently small errors,
```math
 E_*J\le M+\frac{K M^2}{100}+201\xi\lt 0.05 M^2,
 \qquad E_*U^2\le100 E_*J .
```
If at most one block contains at least $`k`$ primes, then $`U\le100k+\sqrt J`$. Thus on the complementary event the expectation of $`U`$ restricted to that event is at least $`M-\xi-100k-\sqrt{E_*J}>0.6 M`$. By Cauchy–Schwarz this event has probability greater than $`0.36/5`$. The probability of any repeated window is at most $`KM^2/(2N)+N\xi`$ by summing the pair estimates over individual windows. Taking $`N`$ sufficiently large first and then $`\xi`$ sufficiently small leaves a fixed positive probability of two blocks each containing at least $`k`$ primes, no repeated window and an empty intervening region.

Choose the internal powers to be increasing in every block, or decreasing in every block. Use one of the following assignments.

1. All powers assigned to an earlier block exceed all those assigned to a later block. The outgoing boundary of a block, when present, belongs to that block and receives its largest power.
2. Every boundary between blocks receives a larger power than every boundary within blocks. The between-block powers decrease from left to right, while all internal powers of any earlier block are smaller than all internal powers of any later block.

Take the first block containing at least $`k`$ primes. For $`2\le r\le k`$, take its last $`r`$ primes followed by the next $`k+1-r`$ primes. These exist since a later block also contains at least $`k`$ primes. The first $`r-1`$ gaps are internal and monotone in the prescribed direction. The $`r`$th gap crosses the outgoing boundary of the chosen block. It is the largest gap since no earlier or later gap uses a boundary as large. In the first construction all the gaps on the left of the maximum exceed all those on its right. In the second construction every gap on the right exceeds every gap on the left, whether or not it crosses a further block. These rules also hold with the directions interchanged by running the argument afresh on the reflected list and reading the resulting gaps in reverse.

With $`r=k`$ the first construction realizes both monotone prefixes ending in the maximum. With $`r=k-1`$ the right side is a single gap, either the smallest or the second largest. This gives the six displayed types before reversal for $`k\ge4`$, or four distinct types for $`k=3`$ when the two monotone directions on a single gap agree. Reversal gives six more for $`k\ge4`$. For $`k=3`$, the two orders with the maximum in the middle are already reverses of one another, and the two end positions give the remaining four.

For each $`3\le r\le k-2`$ both sides have length at least two. The first construction gives two disjoint classes of orders, specified by increasing or decreasing left side with every left gap larger than every right gap. Reflection with maximum in the corresponding position gives two more, with the sides interchanged. Each class has positive dyadic frequency as a whole. Dividing by at most $`k!`$ shows that some member of each class has positive frequency with a uniform constant, possibly varying the member with $`X`$. Including the twelve fixed orders gives $`12+4(k-4)=4k-4`$.

## Counting many orders

Use $`M=2k`$, take $`B=56k`$ and set $`N=B2^J\ge1000k^2`$ for some fixed integer $`J`$. Start with $`B`$ equal blocks at level 0 and halve every block at each subsequent level through level $`J`$. A boundary has level $`\ell`$ if its endpoints first lie in distinct blocks at level $`\ell`$. Order the powers so that a smaller level gets a larger power. Fix any ordering within each level for now.

Let $`D`$ count unordered prime pairs in the same window and let $`T`$ be the total number of unordered prime pairs sharing a block, summed over levels 0 through $`J-1`$. Taking $`\xi`$ sufficiently small gives
```math
 E_*D\le\frac{K M^2}{2N}+N\xi\lt 0.009,\qquad
 E_*T\le\frac{K M^2}{2B}\sum_{\ell=0}^{J-1}2^{-\ell}+N\xi\lt 0.301k .
```
Consequently $`E_*(U-kD-3T)>k`$ by a fixed margin. The score $`U-kD-3T`$ is bounded above by $`N`$ since $`y-k\binom y2\le1`$ for every nonnegative integer $`y`$. We can thus require an empty intervening region and $`U-kD-3T>k`$ with probability bounded below.

List the primes in the windows in order and cut at each pair of equal adjacent window labels. There are at most $`D`$ cuts. In each resulting list of length $`a`$ group the gaps into disjoint consecutive batches of $`k`$ gaps, allowing consecutive batches to share their endpoint prime. The number of batches is $`\lfloor(a-1)/k\rfloor\ge(a-k)/k`$. A gap whose dominant boundary has level $`\ell`$ has its endpoint windows together in blocks for exactly $`\ell`$ levels. The sum of the levels of the dominant boundaries of all batched gaps is therefore at most $`T`$. If every batch had level sum greater than $`k/3`$, we would have $`U\le k(1+D)+3T`$, a contradiction. A batch of $`k`$ gaps with level sum at most $`k/3`$ thus occurs on a positive proportion of translates.

Call a set of $`k`$ boundaries eligible if its level sum is at most $`k/3`$. The weight of a boundary of level $`\ell`$ will be $`4^{-\ell}`$. There are $`B-1`$ boundaries at level 0 and $`B2^{\ell-1}`$ at every later level, so their total weight is at most $`3B/2=84k`$. Each eligible set has product weight at least $`4^{-k/3}`$. Expanding the $`k`$th power of the sum of all weights gives the upper bound
```math
 4^{k/3}\frac{(84k)^k}{k!}\le (4^{1/3}\cdot84 e)^k
```
on the number of eligible sets.

Order the powers independently and uniformly inside each level. For any fixed eligible set with $`r_\ell`$ boundaries at level $`\ell`$, the probability of any given rank order from left to right is at most $`1/\prod_\ell r_\ell!`$. The multinomial theorem applied to $`\sum_{\ell=0}^J 2^{-1-\ell}\le1`$ gives
```math
 \frac1{\prod_\ell r_\ell!}\le
 \frac{2^{\sum_\ell(1+\ell)r_\ell}}{k!}\le\frac{2^{4k/3}}{k!}.
```

For each ordering of the powers there is a positive proportion of starting primes witnessing one of the eligible orders. Since there are finitely many choices, take the minimum of their lower frequency bounds divided by $`k!`$ and the maximum of their thresholds for $`X`$. For each $`X`$ beyond that threshold let $`F_X`$ be the set of orders occurring at least this often. Every assignment of the powers must realize a member of $`F_X`$ from an eligible set. Applying the union bound over the eligible sets and members of $`F_X`$ gives
```math
 1\le (4^{1/3}\cdot84 e)^k |F_X|\frac{2^{4k/3}}{k!}
   =\frac{(336e)^k |F_X|}{k!}.
```
Since $`336e\lt 1000`$, the claimed bound follows. Taking a final minimum of the finitely many frequency constants gives a common $`c`$ for all assertions.

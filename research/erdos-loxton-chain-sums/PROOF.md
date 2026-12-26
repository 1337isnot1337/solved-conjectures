# Erdős and Loxton’s question on distinct sums of divisor chains of a primorial

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`m`$ be the product of the first $`h`$ primes. How many integers up to $`m`$ are sums of distinct divisors of $`m`$ that form a chain under divisibility? For every fixed $`0<\delta<1`$, at least $`m^\delta`$ integers have such a representation once $`h`$ is sufficiently large. We can require the chain to have the maximum possible length.

## 1. The question

For any integer $`m>1`$, write $`R(m)`$ for the number of **different integers** $`1\le n\le m`$ for which there exist $`k\ge1`$ and positive integers satisfying

```math
n=a_1+\cdots+a_k,\qquad a_1<\cdots\lt a_k,\qquad
a_1\mid a_2\mid\cdots\mid a_k\mid m.
```

Write $`R_k(m)`$ for the count with exactly $`k`$ parts. Length always means the number of parts. A chain can start above 1. The singleton $`(m)`$ is allowed.

P. Erdős and J. H. Loxton pose the question at the end of §2, p. 323 of *Some problems in partitio numerorum*, J. Austral. Math. Soc. (Series A) **27** (1979), 319–331, <https://www.renyi.hu/~p_erdos/1979-19.pdf#page=5>, <https://doi.org/10.1017/S144678870001243X>. They ask for estimates in general and, for the product of the first $`h`$ primes, ask whether $`R(m)\ge m^\delta`$ for some fixed $`\delta>0`$.

The distinction between chains and sums matters even at $`m=6`$. The chains $`(1,2)`$ and $`(3)`$ give the same integer. Erdős and Loxton obtain $`2^h`$ different integers from a single ordering of the prime factors, replacing the empty choice by the singleton $`(m)`$. We will vary the order and show how to tell the sums apart.

**Theorem 1.** Let $`p_1,p_2,\ldots`$ be the primes in increasing order and $`m=\prod_{i=1}^h p_i`$. As $`h\to\infty`$, for either $`A=R(m)`$ or $`A=R_h(m)`$,

```math
\log\frac mA=h\log\log h+O(h)
\sim \frac{\log m\,\log\log\log m}{\log\log m}.
```

All logarithms are natural unless a base is indicated. In particular $`A=m^{1-o(1)}`$ and $`A/m\to0`$.

## 2. Separating prime orders

We first allow repeated prime factors of $`m`$. Put $`h=\Omega(m)`$, the number of prime factors counted with multiplicity, let $`x`$ be the largest prime factor and put $`V=\prod_{p\mid m}\nu_p(m)!`$, where $`\nu_p(m)`$ is the exponent of $`p`$ in $`m`$.

**Finite bounds.** The maximum length is $`h`$, and

```math
\frac{h!\,m}{(2x)^h V}
\le R_h(m)\le R(m)
\le 1+(2^h-1)\frac{h!}{V}.
\tag{1}
```

Also $`R_h(m)\le h!/V`$ for $`h\ge2`$. For prime $`m`$ we have $`h=1`$ and $`R_1(m)=R(m)=2`$.

**Length and upper bounds.** For each ordering $`u_1,\ldots,u_h`$ of the prime factors, form the decreasing list

```math
\frac{m}{u_1},\quad\frac{m}{u_1u_2},\quad\ldots,\quad
\frac{m}{u_1\cdots u_h}=1.
```

Its sum is at most $`m\sum_{i=1}^h2^{-i}=m(1-2^{-h})<m`$. Reading backwards gives a chain of length $`h`$.

Every chain of proper divisors occurs, in decreasing order, as a subsequence of such a list. Start at $`m`$, visit its chain terms in decreasing order and finish at 1 if necessary. Factor each successive quotient into primes to fill in the intervening steps. The only chain containing $`m`$ with sum at most $`m`$ is $`(m)`$. This proves maximality and the upper bounds, since there are $`h!/V`$ lists, each with $`2^h-1`$ nonempty subsequences and just one subsequence of length $`h`$.

**Orders with distinct sums.** Group the prime factors into the intervals

```math
I_j=(x/2^{j+1},x/2^j],\qquad j=0,1,2,\ldots .
```

Use the nonempty groups in order from the smallest primes to the largest, in any order within each group. Compare two different orders at their first disagreement, say $`p<r`$. Let $`M`$ be $`m`$ divided by the product of their common initial factors. The next terms of their lists are $`M/p`$ and $`M/r`$.

Both choices are in the same group. Just before the disagreement the two orders have the same multiset left in this group, including both $`p`$ and $`r`$. In particular each has at least one more factor from the group after this choice. Let $`a`$ be the least prime in the group. Every subsequent factor is at least $`a`$, so the remaining sum starting with $`M/r`$ is strictly less than

```math
\frac Mr\left(1+\frac1a+\frac1{a^2}+\cdots\right)
=\frac{Ma}{r(a-1)}.
```

If $`a\ge3`$, both primes are odd. The interval gives $`r<2a\le a(r-p)`$, or $`pa<r(a-1)`$. Thus even this upper bound is smaller than $`M/p`$.

If $`a=2`$, the only possible disagreement is $`2,3`$. The remaining sum starting with $`M/3`$ is strictly less than $`2M/3`$. The other list reaches at least $`M/2+M/6=2M/3`$ in two terms, since its next factor is at most 3. This proves separation in all cases.

**Counting the orders.** Write $`b_j`$ for the size of group $`j`$, with multiplicity. The number of orders just used is $`\prod_j b_j!/V`$. Give group $`j`$ weight $`w_j=2^{-j-1}`$. The weights sum to 1 and $`w_j\ge p/(2x)`$ for $`p\in I_j`$. One term in the multinomial expansion over the occupied groups gives

```math
1\ge \frac{h!}{\prod_j b_j!}\prod_j w_j^{b_j}
\ge \frac{h!}{\prod_j b_j!}\frac{m}{(2x)^h}.
```

Dividing the resulting lower bound for $`\prod_j b_j!`$ by $`V`$ proves (1).

## 3. Proof of Theorem 1

We give the elementary prime estimates needed here. Write $`\pi(t)`$ for the number of primes up to $`t`$. Chebyshev’s bounds give $`\pi(t)\asymp t/\log t`$, where $`\asymp`$ denotes bounds above and below by positive constant multiples. Indeed, for an integer $`n\ge2`$,

```math
\frac{4^n}{2n+1}\le\binom{2n}{n}\le4^n.
```

The lower inequality follows because the middle term is largest. For each prime $`p\le2n`$, counting multiples of $`p^j`$ in the factorials gives an exponent $`\sum_{j\ge1}(\lfloor2n/p^j\rfloor-2\lfloor n/p^j\rfloor)\le\lfloor\log(2n)/\log p\rfloor`$. Thus the binomial coefficient is at most $`(2n)^{\pi(2n)}`$, giving the lower bound on $`\pi(t)`$ with $`n=\lfloor t/2\rfloor`$. Conversely every prime in $`(n,2n]`$ divides the coefficient. Summing the resulting bounds $`\sum_{n<p\le2n}\log p\le n\log4`$ for powers of two up to $`t`$ gives $`\sum_{p\le t}\log p=O(t)`$. The primes above $`\sqrt t`$ each contribute at least $`\tfrac12\log t`$, proving the upper bound.

Consequently $`p_i\asymp i\log i`$ for $`i\ge2`$, by taking $`t`$ to be small and large constant multiples of $`i\log i`$. For our primorial, $`V=1`$, $`x=p_h`$ and

```math
\log m=\log(h!)+h\log\log h+O(h).
\tag{2}
```

Indeed $`\log p_i=\log i+\log\log i+O(1)`$ for $`i\ge2`$. Replacing $`\log\log i`$ by $`\log\log h`$ in the sum costs $`o(h)`$. The difference tends uniformly to zero for $`h/\log h<i\le h`$, and the earlier terms cost $`O(h\log\log h/\log h)`$.

Comparing $`\sum_{i\le h}\log i`$ with its integral gives $`\log(h!)=h\log h-h+O(\log h)`$. Hence $`h\log(2x)-\log m=O(h)`$. Both bounds in (1) now give $`\log A=\log(h!)+O(h)`$. Subtraction proves the first estimate in Theorem 1. Since $`\log m\sim h\log h`$, we have $`h\sim\log m/\log\log m`$ and $`\log\log h\sim\log\log\log m`$, proving the second.

In particular, for each fixed $`0<\delta<1`$ there is an $`h_0(\delta)`$ such that $`R_h(m)\ge m^\delta`$ for every $`h\ge h_0(\delta)`$. A single positive exponent also works for $`R(m)`$ at **every** $`h\ge1`$. Start with $`\delta=1/2`$ and decrease it if needed to the minimum of the finitely many earlier ratios $`\log R(m)/\log m`$, all positive since 1 and $`m`$ occur. This answers the primorial question.

## 4. A sharper count for primorials

We now estimate how much is lost when chains with the same sum are counted only once. Let $`F_n`$ denote the ordered Bell number, the number of ways to partition a set of $`n`$ elements into a sequence of nonempty blocks, with $`F_0=1`$. Order within a block is immaterial.

**Theorem 2.** Take $`m,h`$ as in Theorem 1 and put $`x=p_h`$, $`L=\log x`$ and $`\lambda=\log 2`$. For all sufficiently large $`h`$,

```math
\begin{aligned}
0\le\log\frac{2F_h}{R(m)}
    &\ll \frac{h(\log L)^2}{L},
\\ 0\le\log\frac{h!}{R_h(m)}
    &\ll \frac{h\log L}{L}.
\end{aligned}
\tag{3}
```

Here $`\ll`$ means an upper bound up to an absolute constant factor. In particular

```math
R(m)^{1/h}\sim\frac{h}{e\log 2},
\qquad R_h(m)^{1/h}\sim\frac he.
```

**Counting representations.** For squarefree $`m`$, a chain of proper divisors starting at 1 gives an ordered partition of its primes. Take the primes in each successive ratio, including the last ratio up to $`m`$. Conversely the successive products starting at 1 and stopping just before $`m`$ recover the chain. Removing 1 pairs these chains with the proper chains omitting 1, including the empty chain. Replace the latter by $`(m)`$. By §2 every proper chain has sum less than $`m`$, so this counts exactly $`2F_h`$ representations. The number of length $`h`$ is $`h!`$ for $`h\ge2`$ since the whole list determines the order of removal.

This is the ordered factorization correspondence on p. 323 of Erdős and Loxton. For the classical counts see A. O. Munagi, *Labeled Factorization of Integers*, p. 2, <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r50/pdf#page=2>, and T. M. A. Fink on the factor of two, <https://arxiv.org/pdf/2307.16691#page=2>.

We first restrict to a set of large primes. On that set we will recover a positive proportion of the ordered partitions from their sums with only $`o(h)`$ extra bits. This bounds the number of those partitions giving any one sum. For permutations we give a shorter record.

## 5. Reading the blocks from the sum

Temporarily leave out the small primes. Put

```math
y=x/L^2,\quad G=\{p\text{ prime}:y\lt p\le x\},\quad
P=\prod_{p\in G}p,\quad g=|G|,\quad b=h-g,\quad
\rho=\frac{\log L}{L}.
```

By the prime bounds in §3, $`b=O(h/L^2)`$, $`g\asymp x/L`$ and

```math
\sum_{p\in G}\frac1p\ll\rho.
\tag{4}
```

Indeed $`(y,x]`$ is covered by $`O(\log L)`$ intervals $`(t/2,t]`$ with $`y<t\le x`$. Each contributes at most $`2\pi(t)/t=O(1/L)`$.

Choose an ordered partition $`(B_1,\ldots,B_k)`$ of $`G`$ uniformly, or choose a uniform permutation of $`G`$ and use singleton blocks. We work with either distribution separately. Define

```math
Q_i=\prod_{p\in B_i}p,\qquad N_{k+1}=0,\qquad
N_i=1+Q_iN_{i+1}\quad(1\le i\le k).
```

Thus $`N_1=1+Q_1+Q_1Q_2+\cdots+Q_1\cdots Q_{k-1}`$ is a proper chain sum below $`P`$, with the convention $`N_1=1`$ if $`k=1`$.

Suppose we know $`N_1`$ and have recovered all blocks before $`B_i`$. We know $`N_i`$ by successive exact division. Among the primes still unused, form

```math
D_i=\{p\in G\setminus(B_1\cup\cdots\cup B_{i-1}):p\mid N_i-1\},
\qquad e_i=|D_i\setminus B_i|.
```

Certainly $`B_i\subseteq D_i`$. At the last step $`N_k=1`$ and every remaining prime divides 0, so $`D_k=B_k`$. At other steps, the extra primes are exactly the later primes dividing $`N_{i+1}`$. Once we identify them we have $`B_i`$ and can pass to $`N_{i+1}=(N_i-1)/Q_i`$.

For example, take the ordered singleton blocks $`\{2\},\{5\},\{3\}`$. The sum is $`1+2+10=13`$. Both 2 and 3 divide 12, so $`D_1=\{2,3\}`$. Discarding 3 from this candidate set gives $`Q_1=2`$, hence $`N_2=6`$. Now $`D_2=\{5\}`$ and the last block must be $`\{3\}`$.

We will specify the first $`s=\lceil x^{9/10}\rceil`$ blocks in full for the objects we retain. This leaves enough freedom when estimating the expected number of extra primes in the other blocks. Our main estimate is

```math
\mathbb E\sum_{i>s} e_i\ll g\rho.
\tag{5}
```

## 6. A congruence estimate

Here is the point and line estimate we need. It is a weighted form of the elementary incidence bound over a finite field. Compare L. A. Vinh, Theorem 3, <https://arxiv.org/pdf/0711.4427#page=2>.

Let $`A,B,C,D`$ be independent nonzero elements of $`\mathbb F_p`$ chosen according to distributions in which each value has probability at most $`\eta`$. Let $`U`$ be independent of them with $`\Pr(U=0)\le\eta`$. Then

```math
\Pr\bigl(1+A(1+B(1+C(1+DU)))=0\bigr)
\le \frac1p+\sqrt{2p}\,\eta^2.
\tag{6}
```

Put $`W=1+DU`$. For fixed nonzero $`U`$ the map from $`D`$ to $`W`$ is injective. Allowing also $`U=0`$ gives each value of $`W`$ probability at most $`2\eta`$. Dividing by $`A`$ shows that the event in (6) occurs exactly when the random point

```math
(C,1+A^{-1})\quad\text{lies on the line}\quad Y=-B-BWX.
```

The point and the line are independent. Each point has probability at most $`\eta^2`$, and each line at most $`2\eta^2`$ since its intercept and slope determine $`B,W`$.

Write $`\mu(z)`$ and $`\nu(\ell)`$ for the two distributions and $`f(z)`$ for the probability that the line passes through $`z`$. Each line has $`p`$ points, so $`\sum_z f(z)=p`$. The sum $`\sum_z f(z)^2`$ is the expected number of common points of two independent lines with law $`\nu`$. Distinct lines share at most one point, giving

```math
\sum_z\bigl(f(z)-1/p\bigr)^2
=\sum_z f(z)^2-1
\le p\sum_\ell\nu(\ell)^2\le2p\eta^2.
```

Since $`\sum_z\mu(z)^2\le\eta^2`$, Cauchy–Schwarz applied to $`\sum_z\mu(z)(f(z)-1/p)`$ proves (6).

## 7. How often a later prime is extra

Condition on the block sizes, any positive integers summing to $`g`$. Fill their $`g`$ positions by a uniform permutation of $`G`$. Every partition of this shape has the same number $`\prod_i |B_i|!`$ of fillings, so forgetting the order inside each block gives the correct law. The same description applies to the permutation case.

Fix $`i>s`$ and a position in a later block $`B_j`$. Condition on the prime $`p`$ at that position. Since $`p\mid Q_j`$, we have $`N_j\equiv1\pmod p`$. We must bound the probability of

```math
N_{i+1}\equiv0\pmod p.
```

This is impossible for $`j=i+1`$.

**Distant positions.** Suppose $`j\ge i+5`$. Select one position in each of blocks $`i+1,\ldots,i+4`$ and one in block $`i+5`$ if $`j>i+5`$. Reveal every other position except those in the first $`s`$ blocks. Those initial positions have no effect on the congruence. The four or five selected primes are a uniform sample without replacement from the remaining pool, which has size at least $`s`$ and excludes $`p`$.

First sample independently from this pool. Conditioning on the selected primes being distinct gives the desired law. The conditioning costs at most a factor two in an upper bound for large $`x`$, since at most ten pairs can agree, each with probability at most $`1/s`$. This condition concerns the primes themselves, even when some residues coincide.

Every selected block product is its selected prime times a fixed unit modulo $`p`$. At most $`1+x/p`$ integers up to $`x`$ have one residue. Hence in the independent model each selected product is nonzero modulo $`p`$ and takes any given residue with probability at most

```math
\eta=\frac{1+L^2}{s}.
```

Use the first four products, in order, as $`A,B,C,D`$ in (6). Take $`U=N_{i+5}\bmod p`$. If $`j=i+5`$ then $`U=1`$. Otherwise $`U=1+Q_{i+5}N_{i+6}\bmod p`$ with $`N_{i+6}\bmod p`$ fixed. In either case $`U`$ is independent of the four products and $`\Pr(U=0)\le\eta`$, even when the fixed coefficient is zero. The recurrence for $`N_{i+1}`$ gives exactly the event in (6). As

```math
p^{3/2}\eta^2\le x^{3/2}(1+L^2)^2/s^2=o(1),
```

its probability is $`O(1/p)`$ after conditioning back on distinct primes, uniformly in all the revealed values.

**Near positions.** For $`2\le j-i\le4`$ select just one position in $`B_{i+1}`$ and again leave the first $`s`$ blocks unrevealed. All other positions are fixed. Now $`1+Q_{i+1}N_{i+2}\equiv0\pmod p`$ specifies at most one residue for the selected prime, so the probability is at most $`\eta`$.

**Summation.** Before conditioning on the marked prime or revealing other values, that prime is uniform on $`G`$ for the given shape. By (4) each distant pair of an index and a position contributes $`O(\rho/g)`$ on average. There are at most $`g^2`$ pairs. Each position is near at most three indices, so the near pairs contribute at most $`3g\eta`$. This proves (5) since $`\eta=o(\rho)`$. The estimate is uniform in the shape. At no point have we assumed that primes are uniformly distributed in residue classes.

## 8. Counting the information needed for recovery

Put $`K=\lceil L\rceil`$. In the ordered partition model the number of partitions with one marked block of size $`t`$ is at most

```math
(g+1)\binom gt F_{g-t}\le (g+1)F_g/t!.
```

Indeed we can choose the block, partition the rest and insert the block in at most $`g+1`$ places. The inequality follows by iterating $`F_n\ge nF_{n-1}`$ from partitions whose first block is a singleton. Thus the probability that some block is larger than $`K`$ is at most $`(g+1)\sum_{t>K}1/t!=o(1)`$ by the factorial estimate in §3. Permutations already satisfy the size bound.

Choose a large absolute constant $`C_0`$ and put $`T=\lceil C_0g\rho\rceil`$. By (5) and Markov’s inequality at least half the objects in each model satisfy both

```math
\max_i|B_i|\le K,\qquad \sum_{i>s}e_i\le T.
```

Restrict attention to these objects. They have more than $`s`$ blocks since $`sK<g`$ eventually. For each of the first $`s`$ blocks, record the increasing indices of its primes in the sorted list $`G`$, starting at index 1, then pad with zeros to $`K`$ entries. The logarithm of the number of possible initial records is at most

```math
sK\log(g+1)=O(x^{9/10}L^2)=o(g\rho).
```

Given $`N_1`$ and this initial record, we can start the procedure in §5 at $`i=s+1`$.

**Arbitrary blocks.** For each subsequent $`i`$, in increasing order on $`D_i`$, write a 1 for an extra prime and a 0 for a prime in $`B_i`$. Concatenate these strings. Their total length is at most $`g+T`$ and there are at most $`T`$ ones. Pad on the right with zeros to length $`g+T`$. At every step we know $`D_i`$ before reading the next $`|D_i|`$ bits. We stop as soon as all primes have been used. Thus the block sizes, the number of blocks and the padding length need no separate record.

There are at most

```math
\sum_{u=0}^T\binom{g+T}{u}
\le (T+1)\left(\frac{e(g+T)}{T}\right)^T
```

strings for large $`x`$, since $`T<g`$ and $`T!\ge(T/e)^T`$ by integration. Including the initial record, the logarithm of the number of possibilities is $`O(g\rho\log(1/\rho))`$.

**Singletons.** Instead record the rank of the chosen prime in $`D_i`$, starting at zero. Each rank takes $`\lceil\log_2 |D_i|\rceil\le |D_i|-1=e_i`$ bits, possibly none. Again each width is known when it is needed, so we may pad to $`T`$ bits. The total logarithmic cost is $`O(g\rho)`$.

For a fixed sum, the record determines the entire object among those retained. Dividing the number retained by the respective record bounds gives at least

```math
F_g\exp\bigl(-O(g\rho\log(1/\rho))\bigr)
\quad\text{and}\quad
g!\exp\bigl(-O(g\rho)\bigr)
```

distinct sums in the two models. This argument imposes no bound on the number of discarded objects with a given sum.

## 9. Returning to the whole primorial

Each sum in the first model already counts for $`R(m)`$ since $`P\mid m`$. For permutations we have chains of length $`g`$. If $`b>0`$, list the omitted primes in a fixed order $`q_1,\ldots,q_b`$ and append the $`b`$ terms

```math
P\prod_{r=1}^t q_r,\qquad 0\le t\lt b.
```

The final term is $`m/q_b`$. This extends each chain to $`h`$ proper divisors of $`m`$, still of sum below $`m`$ by §2. The added sum is the same for every permutation.

For completeness, the classical ordered Bell estimate $`F_n\asymp n!/\lambda^n`$ follows for $`n\ge1`$ from

```math
F_n=\frac12\sum_{r\ge0}r^n2^{-r}.
```

Count maps from an $`n`$-element set into $`r`$ ordered labels by their ordered nonempty fibers. Each partition with $`k`$ blocks has $`\binom rk`$ choices of labels and receives weight $`\tfrac12\sum_{r\ge k}\binom rk2^{-r}=1`$ by the binomial series. On $`[r,r+1]`$ the function $`t^n2^{-t}`$ lies between $`r^n2^{-r-1}`$ and $`(r+1)^n2^{-r}`$. Thus

```math
F_n\le\int_0^\infty t^n2^{-t}\,dt
=\frac{n!}{\lambda^{n+1}}\le4F_n.
```

It follows that both $`\log(F_h/F_g)`$ and $`\log(h!/g!)`$ are $`O(1+b\log h)=O(h/L)`$. Combining §8 with the upper counts in §4 proves (3). The root limits follow from $`\log(h!)=h\log h-h+O(\log h)`$.

One can express the answer more precisely in terms of $`m`$ by using the prime number theorem. The classical estimate $`p_i\sim i\log i`$ replaces the $`O(1)`$ for $`\log p_i`$ in §3 by $`o(1)`$, hence the error in (2) by $`o(h)`$. See O. Forster, *Analytic Number Theory*, Corollary 13.6, <https://www.math.lmu.de/~forster/v/ann/annth_13.pdf#page=4>. Substituting (3) gives

```math
\begin{aligned}
\log\frac m{R(m)}&=h\log\log h+h\log(\log 2)+o(h),
\\ \log\frac m{R_h(m)}&=h\log\log h+o(h).
\end{aligned}
```

The root limits leave open how large a fraction of the representations yield distinct sums.

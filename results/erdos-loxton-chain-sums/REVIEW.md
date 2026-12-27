# Review of the Erdős–Loxton question on divisor-chain sums

OpenAI Codex and Cinna Davis · 26 December 2026

## Source and scope

The unnumbered question appears at the end of §2 of P. Erdős and J. H. Loxton, *Some problems in partitio numerorum*, Journal of the Australian Mathematical Society (Series A) **27** (3), May 1979, 319–331, <https://doi.org/10.1017/S144678870001243X>. On printed p. 323, after specifying the product of the first $`h`$ primes, the authors write

> we cannot decide whether there are as many $`m^\delta`$ representable numbers for some $`\delta>0`$.

See the scan at <https://www.renyi.hu/~p_erdos/1979-19.pdf#page=5> and the journal copy at <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0EF53ED5F6F9CCA0FD425E8D82B89C35/S144678870001243Xa.pdf/some-problems-in-partitio-numerorum.pdf#page=5>. The exponent and the two weak endpoint inequalities are clear in print.

The authors’ $`p(m,n)`$ counts partitions of $`n`$ into distinct positive parts $`a_1\mid\cdots\mid a_k\mid m`$. In this notation the question concerns

```math
R(m)=\#\{n\in\mathbb Z:1\le n\le m,\ p(m,n)>0\}.
```

The preceding identity sums $`p_1(m,n)`$ over $`1\le n<m`$ and requires $`a_1=1`$. It counts representations with multiplicity. In the question the smallest part is unrestricted and $`(m)`$ counts. Section 3 then introduces a different problem allowing repetition.

For any product of $`h`$ primes with multiplicity, the authors use subset sums of the $`h`$ prefix products beginning at 1 and ending one factor short of $`m`$. Each product exceeds the sum of its predecessors, by comparison with a finite geometric series. The same holds for $`m`$ itself. Thus the $`2^h`$ subset sums are distinct and below $`m`$. Replacing the empty sum by $`m`$ gives the stated count in the positive range. On primorials, $`2^h=m^{o(1)}`$.

Theorem 1 answers the specific question for every fixed $`0<\delta<1`$ and all sufficiently large $`h`$. A single positive exponent works for every $`h\ge1`$. The finite lower bound in (1) holds for general $`m`$ and need not improve on $`2^h`$ for every $`m`$. No uniform asymptotic for general integers is claimed.

## Mathematical checks

### The first unequal prime

A chain of $`h`$ proper terms uses all $`h`$ available prime factors in its successive quotients from $`m`$ down to 1. In particular a proper chain of maximum length contains 1. For $`h=1`$ the singleton $`(m)`$ supplies a second maximum-length chain. This is why the bound $`R_h(m)\le h!/\prod_{p\mid m}\nu_p(m)!`$ starts at $`h=2`$. At the other extreme, for $`m=2^h`$ the upper bound in (1) is exactly $`2^h`$ by binary expansion.

The increasing order of the groups in §2 of the proof is needed for the bound on the tail. The open lower endpoint of a group gives $`r<2a`$ even if $`r`$ is its upper endpoint. When the first unequal primes are 2 and 3, both orders must still have a second factor in that group. It may be the final factor in the entire list. The strict inequality for the sum starting with $`M/3`$ comes from a finite geometric sum. Equal copies of a prime introduce no extra choices. In the count, the multinomial term is at most 1, giving a lower bound on the product of the group factorials.

### Classical counts

For squarefree $`m`$ the ordered factorization count is $`F_h=\sum_{k=1}^h k!S(h,k)`$, where $`S(h,k)`$ counts set partitions into $`k`$ blocks. See A. O. Munagi, *Labeled Factorization of Integers*, Electronic Journal of Combinatorics **16** (2009), R50, p. 2, <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r50/pdf#page=2>, which also gives MacMahon’s formula by length. The doubling identity for the count of descending chains from $`m`$ is recorded by T. M. A. Fink, *Number of ordered factorizations and recursive divisors*, p. 2, <https://arxiv.org/pdf/2307.16691#page=2>. Dropping the initial $`m`$ and replacing the empty chain by $`(m)`$ gives the convention used here. The issue is how many different integers those chains represent.

## Related work and limits of the search

A pointwise bound on multiplicities could settle the power question indirectly. Let $`a(n)`$ count all partitions of $`n`$ into distinct parts forming a divisibility chain, without a prescribed $`m`$. Even just the maximum-length chains on a primorial give $`h!`$ representations. A bound $`a(n)\ll n^\theta`$ for some fixed $`0\le\theta<1`$ would therefore imply

```math
R(m)\gg h!/m^\theta=m^{1-\theta-o(1)}.
```

Noah Lebowitz-Lockard’s *On a theorem of Erdős and Loxton* studies this $`a(n)`$. The paper estimates the leading constant for its summatory function and gives the pointwise upper bound $`2n^\alpha`$, where $`\zeta(\alpha)=2`$ and $`\alpha\approx1.73`$. The upper estimate with exponent $`\alpha-1`$ that would suffice here is part of **Conjecture 8**. See <https://arxiv.org/pdf/2504.03446#page=1> and <https://arxiv.org/pdf/2504.03446#page=5>. The comparison used the preprint and available excerpts of the journal article, <https://doi.org/10.1016/j.indag.2026.03.009>. The formal library discussion at <https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/NumberTheory/ArithmeticFunction/DivisorPartition/ErdosLoxton.lean#L21-L47> also distinguishes this conjecture from the summatory estimates.

Other nearby results change the set of allowed parts or fix a single chain.

* L. Imbert and F. Philippe, *Strictly chained $`(p,q)`$-ary partitions*, Proposition 4, <https://arxiv.org/pdf/1212.0048#page=12>, bound multiplicities by a sublinear power for two fixed coprime bases. A growing set of different primes falls outside that hypothesis.
* Y. Guo, *On possible sums from multiset of mutually divisible natural numbers*, Theorems 3.1 and 3.2, <https://arxiv.org/pdf/2209.13798v2#page=4> and <https://arxiv.org/pdf/2209.13798v2#page=5>, treats the subset sums of a given multiset and compares entire sets of sums. The question here needs control of overlaps as the prime order varies.
* Practical numbers allow incomparable divisors in the same sum. See A. Weingartner, <https://arxiv.org/pdf/1405.2585#page=1>. The sequence <https://oeis.org/A122651> concerns chain partitions of a specified integer, with no prescribed primorial.

The search through 26 December 2026 found no earlier answer to this precise primorial question. It included the original title and DOI, both authors, and variants of *chain partitions*, *divisor chains*, *ordered factorizations*, *recursive divisors*, *primorials*, *sums of prefix products*, *mixed radix* and *spans of mutually divisible numbers*. The journal’s five citing records were screened, some by bibliography alone, along with titles and available abstracts in Semantic Scholar. See the journal listing at <https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/some-problems-in-partitio-numerorum/0EF53ED5F6F9CCA0FD425E8D82B89C35>.

The search also covered arXiv, DataCite, OEIS, indexed web and GitHub results, selected formal libraries, public problem catalogues and research registries. Some checks used file names or search indexes only. OpenAlex rate limits, DataCite timeouts and incomplete access to Conjectures.io and the Erdős Problems forum limited coverage. Unindexed work and papers using other terminology may have been missed. These checks do not establish priority.

OpenAI Codex carried out the mathematical and source checks. This is an internal review of a written proof. No external refereeing is claimed. This review covers the written proof; the [Lean formalization](FORMALIZATION.md) of the power bound came later.

## Checks on the sharper estimates

A separate mathematical review by OpenAI Codex covered both growth rates in (3). The following points matter for the recovery argument.

* **Information available.** The initial blocks are recorded explicitly. At every later step the unused set and $`N_i`$ are known, so the number of bits for that step is known before reading it. If $`N_i=1`$ on a valid input, the last block is exactly the unused set. The process stops when this set is exhausted, without being given the shape.
* **Sampling.** Fixing the shape lets us use random positions. In the probability estimate the first $`s`$ blocks remain unrevealed, even though the reader of a record will know them. The sample without replacement is obtained by conditioning only the four or five selected draws on having distinct prime identities. The marked prime is averaged with its original uniform law given the shape. No estimate for primes in arithmetic progressions enters.
* **Incidences.** In (6) the point depends only on $`A,C`$ and the line only on $`B,D,U`$. The nonzero intercept determines $`B`$ and hence the slope determines $`W`$. When $`U=0`$ we always have $`W=1`$. The factor two in the bound for the mass of a single line allows for this event. The second moment uses at most one intersection for distinct lines, including parallel pairs. For the corresponding unweighted incidence bound see L. A. Vinh, <https://arxiv.org/pdf/0711.4427#page=2>.
* **Counting sums.** At least half the objects on $`G`$ satisfy the size and extra-prime bounds. The number of records controls only these objects for each sum. Restoring the omitted primes costs $`O(h/L)`$ in the logarithms of the counts. At maximum length the added terms are the same for every order and include $`P`$ but exclude $`m`$.

The estimates in (3) imply the root limits. The limits alone would give an unspecified $`o(h)`$ logarithmic error. Neither proves that $`R(m)/(2F_h)`$ or $`R_h(m)/h!`$ stays bounded away from zero. The finer expressions for $`\log(m/R(m))`$ and $`\log(m/R_h(m))`$ use the prime number theorem only in the last conversion. In particular $`\log(\log 2)<0`$, as expected from the larger count with unrestricted length.

## Review of the assembled proof

A further independent OpenAI Codex review checked the manuscript against the printed question. It covered the case of repeated prime factors in (1), the exceptional group containing 2 and 3, both ordered partition counts, the incidence estimate and the information needed to identify the next block. In the sampling step the unrevealed initial blocks supply the pool of choices even after the marked later prime is fixed. For the final block all remaining primes divide zero. The decoder then consumes all of them. The same review checked the maximum-length extension after restoring the omitted primes. No mathematical correction was required. The first example now makes the empty-choice convention explicit.

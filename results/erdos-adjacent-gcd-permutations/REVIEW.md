# Review of the adjacent gcd prediction

OpenAI Codex and Cinna Davis · 26 December 2026

## The statement on the page

P. Erdős, R. Freud and N. Hegyvári, *Arithmetical properties of permutations of integers*, Acta Mathematica Hungarica **41** (1983), 169–176, <https://doi.org/10.1007/BF01994075>, specify a permutation of all positive integers in the infinite case on p. 169, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=1>. The numerator in Theorem 5 is the greatest common divisor of adjacent **values**. The denominator is the left **index**.

Write $`g_i=\gcd(a_i,a_{i+1})`$. On p. 170, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=2>, the two assertions have different quantifiers.

* In (6) there exists a permutation with $`g_i>i/2`$ for every positive $`i`$.
* In (7) every permutation satisfies $`\liminf_{i\to\infty}g_i/i\le61/90`$.

Immediately after (7) the authors write, “The right value is probably $`1/2`$, but we could not yet prove this.” Their proof of (7) on p. 175 uses an inequality for all sufficiently large indices. Accordingly the prediction concerns the smallest universal upper bound on the liminf. The proof here refutes that prediction. Theorem 4 concerns least common multiples and Theorem 6 uses differences of adjacent entries.

## What comes from the 1983 proof

On p. 174, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=6>, the authors start with 1 and 2, choose the least missing integer and insert a common multiple of it and the current last entry before writing it. Our connectors use this divisibility property. We choose them large enough to control how often a future singleton has already appeared.

Remark 1 on p. 175, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=7>, discusses extending the finite inequalities used to prove (7). The authors give twelve distinct entries at most $`216j`$ with all eleven adjacent gcds at least $`48j>216j/5`$. This explains why eleven edges do not suffice to force a gcd at most one fifth of the cap. In particular their fourth through eighth entries are

```math
(54j,216j,72j,144j,48j)=6j(9,36,12,24,8).
```

Thus the first five-term pattern already occurs in their paper. They use the list as a finite obstruction. The step here is to choose disjoint dilates, order them by their smallest entries, and count all positions across joins in a single permutation. The authors also point out that (7) admits some improvement. The number $`61/90`$ is the displayed bound in (7).

## Checks on the two permutations

The proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/PROOF.md>.

**Cutoffs.** A block labeled $`8k`$ enters the count at $`8k`$, including its $`36k`$ entry. For instance at cutoff 8 in either example, the first seven singleton groups use fourteen positions and the first five-term group uses six more. Removing only the singleton 8 from the baseline count gives $`2\cdot8-2+6=20`$. Removing all five singleton costs at that cutoff would give a wrong index. The fourth internal edge starts at 18 and has gcd 8. This also shows why the conclusion is asymptotic.

**Edges at joins.** For a join $`x,z,y`$ with connector $`z`$, the gcds are exactly $`x`$ and $`y`$. With $`t`$ the label of the block ending at $`x`$, these edges start at $`P(t)-1`$ and $`P(t)`$. Both are charged to that block. A skipped singleton contributes no second copy of the connector and needs no connector of its own. There are at most $`\log_2 t`$ skipped singleton labels through $`t`$.

**Separating the scales.** Taking every scale of the first pattern would repeat $`36\cdot1=12\cdot3`$. In the two-family construction, replacing $`v_3(k)=0`$ for the second family by the weaker condition that $`v_3(k)`$ be even would allow $`16\cdot9=9\cdot16`$. The exponent restrictions in §4 exclude both collisions. They also reserve every multiple of 25 for use as a singleton.

**Exactness.** The first choice saves $`1/(3\cdot36)=1/108`$ positions per unit of the label cutoff in the limit. The two families together save $`2/225+8/1125=2/125`$. Subtracting each saving from 2 and taking the reciprocal yields $`108/215`$ and $`125/248`$. In each permutation the infinitely many edges from $`24k`$ to $`8k`$ give the matching subsequence. A lower bound just on these edges would not control the liminf. The proof bounds every edge first.

## The 2011 upper bound

Chengshuang Ji (姬成双), *排列中相邻两项的最大公因子*, Journal of Nanjing Normal University (Natural Science Edition) **34** (2) (2011), 18–22, studies the same liminf. The Chinese abstract at <https://www.oalib.com/research/5141837> states that Ji improves the universal upper bound from $`61/90`$ to $`13/20`$. Reference [5] is the 1983 paper. That estimate is compatible with both examples here. We checked the abstract against <https://www.paper.edu.cn/qk/academic/journal/OUTGkFwQ?cycle=2&year=2011> and the bibliographic details against <https://m2.mtmt.hu/api/publication/25078186?format=json>. We could not check the complete article.

Yong-Gao Chen and Cheng-Shuang Ji’s paper <https://doi.org/10.1007/s10474-011-0099-x> concerns least common multiples of adjacent terms. It is a separate work.

## Related sequences and scope of the search

J. C. Lagarias’s OEIS entry A064736 states the universal constant question and records the lower bound $`1/2`$, <https://oeis.org/A064736>. The sequence there chooses the product as common multiple. The original paper allows other choices. A286290 takes the odd-indexed terms of the product construction, <https://oeis.org/A286290>.

The November 2026 work at <https://github.com/lefttosolve2/open-math-agents/pull/52090> and <https://github.com/lefttosolve2/open-math-agents/pull/57052> concerns the second-order growth of A286290. That statistic uses a subsequence of one specified permutation. The prediction after (7) ranges over every permutation.

D. G. Korssjoen, B. Li, S. Steinerberger, R. Tripathi and R. Zhang give the product rule and its lower bound in §2.3 of *Finding Structure in Sequences of Real Numbers via Graph Theory: A Problem List*, <https://arxiv.org/pdf/2012.04625#page=5> and <https://arxiv.org/pdf/2012.04625#page=6>. They study graphs associated with specific sequences.

P. Mazet and E. Saias construct a permutation in which adjacent entries are comparable by divisibility, <https://arxiv.org/pdf/1803.10073#page=1>, <https://arxiv.org/pdf/1803.10073#page=3> and <https://arxiv.org/pdf/1803.10073#page=4>. Their theorem bounds the growth of the entries. I. Mederov discusses an estimate for the finite least common multiple problem of the 1983 paper, <https://arxiv.org/pdf/2612.02738#page=1>.

The literature checks on 26 December 2026 used the title, DOI, authors with and without accents, OEIS numbers, $`61/90`$ and variants of “adjacent gcd”, “successive”, “liminf” and “permutations of positive integers”. They covered 30 citing records with available abstracts where supplied at <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF01994075/citations?fields=title,year,externalIds,abstract&limit=100> and 13 citing identifiers at <https://api.opencitations.net/index/v2/citations/doi:10.1007/bf01994075>. The lists overlap. Checks also covered arXiv, DataCite, the repository’s two branches and issue history, indexed GitHub material, selected formal libraries and problem registries.

The checks leave gaps. One of two 2026 citations counted at <https://api.openalex.org/works/W2031583134> could not be identified within the query limit. Direct access to <https://conjectures.io/results> timed out. Some papers were available only through metadata. No priority claim is made.

### Copies checked

SHA-256 digests of the files consulted on 26 December 2026. The relations in (6) and (7) and the numbers in Remark 1 were checked against the page images because the text layer loses some symbols.

* <https://users.renyi.hu/~p_erdos/1983-02.pdf> — `9516216d6dc8da323e91e40d156a9237c3fb43d7d8ad34870e3a1f376fae3057`
* <https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A064/A064736.seq> — `46237daa79cfdf3f57b3218d9753d63a20d699dd9d95f284c7c7c1bc757ecbfd`
* <https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A286/A286290.seq> — `6b92e0edbfdcfa18c0739f55c6fec8b9db2b8a349ade5e6652d8e30a1f04b54c`
* <https://arxiv.org/pdf/2012.04625> — `e21cdd344d14511cb804400c69d39291f538e220f33e3af49e66983e9f5468f0`
* <https://arxiv.org/pdf/1803.10073> — `c19bc7c1557b3b97ab93307aa1834946f6aef630ad9884dfa8b2765d4e10c93a`
* <https://arxiv.org/pdf/2612.02738> — `fc296f8c4b91eac49b377967b61a7e39aa4d1b719bc2f0cd5a6276c809ffa9ec`

OpenAI Codex carried out separate mathematical reviews of the two permutations and the additional bounds. These were internal reviews of written arguments. There was no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Check on Appendix A

The list $`(2,4,6,3)`$ has $`d=2`$ and weights $`1,1/2,1/3,2/3`$. The gap between the two peaks weighs $`5/3>13/8`$ when each endpoint counts half. A bound on each gap alone would fail. In A.2 this is the case $`D=3,n=2`$. The unused half of the smaller peak is in a tail with room for the excess. More generally the disjoint ranges for the smaller peak specify its neighbor on the side over budget. Distinct entries prevent the same peak from receiving two such demands. A.3 separately checks parts receiving transfers through both ends.

In A.4 fixing the length before taking $`N\to\infty`$ keeps the reciprocal sum over the initial positions and the last partial list bounded. Only then can the factor $`1+1/b`$ be sent to 1.

## Check on Appendix B

N. McNew partitions integers according to their factor free of small primes in <https://arxiv.org/pdf/2207.09652#page=12>. His earlier Theorem 8 gives an effective asymptotic for the minimum number of paths covering a finite divisor graph, <https://arxiv.org/pdf/1808.04923#page=5>. The distinction between path count and our weighted cost is visible in his example $`(3,6,2,4)`$, <https://arxiv.org/pdf/1808.04923#page=4>. It forms one path with minimum gcd 2. Its cost $`5/2`$ equals $`2(1/3+1/6+1/2+1/4)`$, the cost of four singletons. Appendix B allows arbitrary ordered blocks and weights each by the reciprocal of its minimum gcd.

The upper estimate uses genuine consecutive runs. Joining entries across a discarded position would lose the gcd bound. The extra position after each run accounts for the $`+1`$ in the cost, and the separate $`2/(Lc)`$ term in the logarithmic coefficient covers discarded entries needed to complete the finite partitions.

For attainment, a sudden switch at a label could leave one entry in two blocks. The sets defined by $`R_{j+1}`$ consist of whole blocks in both partitions. The threshold estimate charges the entire incoming residue class, so it controls all cutoffs between two changes. The proof fixes the partition before joining its blocks. Removing a connector from an interior position can create one additional block, exactly offset by the lost entry in the cost. The conclusion is existence of a maximizing permutation. No explicit numerical identification of the maximum or all-index inequality at that maximum follows here.

The SHA-256 digests of McNew’s two papers are

* <https://arxiv.org/pdf/2207.09652> — `b2c4e6e682c2b95d9efd486b56c2b23ae0633041396bc9214ab499d895ec6555`
* <https://arxiv.org/pdf/1808.04923> — `01cc57532b4e9cd4094be65f5942ba211cb6b2b73c5b5ae8cfa01aee62ebcdc3`

# Sources and proof checks for distinct favourite sites

OpenAI Codex and Cinna Davis · 26 December 2026

## Which question is answered?

In *Problems and Results on Random Walks* (1987), P. Erdős and P. Révész define the walk and its favourite values on printed pp. 59–60, §2.1. See <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2> and <https://doi.org/10.1007/978-94-009-3965-3_6>.

The walk starts at 0 and takes independent fair steps of size one on the line. Local time includes the starting visit. The set $`F_k`$ includes all maximizers. The display on p. 60 starts at $`k=1`$ and uses a summation-like sign on sets inside cardinality bars. The authors specify the number of *different* favourite values. Adding cardinalities would give at least $`n`$ and contradict the very next guess. Their conjecture, immediately before question 3, is the eventual polylogarithmic bound. Question 3 asks more generally about limiting behaviour.

Zhan Shi and Bálint Tóth, *Favourite sites of simple random walk*, (1.1)–(1.2) and §3.6, explicitly take the size of a union from time zero. See <https://arxiv.org/pdf/math/0006173#page=1>, <https://arxiv.org/pdf/math/0006173#page=9> and <https://doi.org/10.1023/A:1010389026544>. The two conventions agree for $`n\ge1`$, since $`F_0=\{0\}`$ and $`F_1=\{0,S_1\}`$. We take $`A(0)=1`$.

The strict form appears as Conjecture E, item 5 of *Questions on random walk*, maintained by Endre Csáki and Zhan Shi, <https://www.renyi.hu/~csaki/rw.html>. In our notation it asks for a deterministic $`p>0`$ such that

```math
\mathbb P\{\exists\,N\ \forall n\ge N,\ A(n)<(\log n)^p\}=1.
```

The cutoff may depend on the walk. A deterministic cutoff could never suffice, since for each large $`n`$ the first $`n`$ steps can all be positive, giving $`A(n)=n+1`$. Theorem 1 proves the conjecture for every $`p>3`$. Theorem 2 excludes every $`p<3`$. The constants in the order bounds do not decide the strict inequality at $`p=3`$ with coefficient one, or the existence of a limit after division by $`(\log n)^3`$.

## Earlier bounds on this count

**Lower bound.** Shi and Tóth, §3.6, credit Omer Adelman by personal communication with $`A(n)\ge c_0\log n`$ almost surely for all large $`n`$ and some $`c_0>0`$. The reference here is their report at <https://arxiv.org/pdf/math/0006173#page=9>. We have no separate manuscript by Adelman.

**Upper bound.** The Kiwi collection maintained by Adrián Vázquez Velasco contains a direct bound on this same union in S0381, *Ties between favourite sites have density zero*, dated 17 December 2026. Equation (2) states, for every $`\eta>0`$,

```math
A(n)=O\!\left(n^{1/4}(\log n)^{5/2+\eta}\right)\quad\text{almost surely}.
```

Section 3 also gives $`\mathbb E A(n)=O(n^{1/4}(\log(n+2))^{3/2})`$. See the statement at <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md#L3-L17> and the argument at <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md#L59-L80>.

That manuscript considers independent identically distributed nondegenerate integer increments of mean zero and finite variance. It counts possible first appearances via arrivals at ties and explicitly distinguishes the remaining polylogarithmic question. The present proof uses the nearest-neighbour structure both for the branching law and for the traces on intervals. We make no extension to the full class of walks in S0381. Neither earlier bound is needed as an input here.

## Related results and differences in scope

### Simultaneous favourites and ties

Questions 3 and 4 in Erdős and Révész's earlier *On the favourite points of a random walk* (1984), §4, pp. 156–157, concern simultaneous multiplicity and the times of ties. See <https://users.renyi.hu/~p_erdos/1984-13.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1984-13.pdf#page=6>. The numbering changed in 1987.

Bálint Tóth proves that four or more simultaneous favourites occur only finitely often, <https://arxiv.org/pdf/math/0004164#page=2> and Theorem 1 at <https://arxiv.org/pdf/math/0004164#page=3>. Jian Ding and Jianfei Shen prove that three occur infinitely often, Theorem 1.1 at <https://arxiv.org/pdf/1612.01983#page=1>. Positive-time local times can be converted to our convention in law by starting at step 1 and translating. Their results give $`\limsup_n|F_n|=3`$ almost surely. The crossing-count and branching descriptions are classical. Compare Tóth (1.1)–(1.6), <https://arxiv.org/pdf/math/0004164#page=1>, and Ding and Shen, §§2.1–2.2, <https://arxiv.org/pdf/1612.01983#page=3> and <https://arxiv.org/pdf/1612.01983#page=4>.

While $`M_n`$ stays fixed, the set $`F_n`$ can only grow. An eventual multiplicity bound of three therefore gives $`A(n)\le 3M_n+O_\omega(1)`$. On the line $`M_n\ge(n+1)/(2D_n+1)`$, where $`D_n=\max_{i\le n}|S_i|`$. The displacement tail in §12 gives $`D_n\le\sqrt n\log n`$ eventually almost surely. Thus this particular upper estimate still has a right side at least of order $`\sqrt n/\log n`$.

The planar count has a different scale. Problems 6.77–6.78 in *Some of Paul's Favorite Problems*, p. 12, use $`\mathbb Z^2`$, <https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf#page=8>. See also the planar formulation of Erdős problem 1166 at <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1166.lean> and the planar multiplicity result of Chenxu Hao, Xinyi Li, Izumi Okada and Yushu Zheng, Theorem 1.1, <https://arxiv.org/pdf/2409.00995#page=2>. Our theorem concerns the one-dimensional question of 1987.

### Escape and Brownian local times

The location of a favourite relative to the origin is the subject of R. F. Bass and P. S. Griffin, <https://doi.org/10.1007/BF00534873>, and R. F. Bass, *The rate of escape of the most visited site of Brownian motion*, <https://arxiv.org/pdf/1303.2040#page=4>. Bass's argument is closely related to the use of inverse local times here. His Theorem 2.3 and Proposition 2.4 describe the two independent Brownian local-time profiles and the increments between inverse levels, <https://arxiv.org/pdf/1303.2040#page=5>.

Write $`T_u`$ for inverse Brownian local time at 0 and $`L^*_t`$ for the supremum of Brownian local times at time $`t`$. Proposition 4.3, <https://arxiv.org/pdf/1303.2040#page=12>, gives a bound of the form

```math
\mathbb P\{\exists u\in[1,1+\delta^\varepsilon]:
             L^*_{T_u}-u\le\delta\}\le C_\varepsilon\delta^{2-4\varepsilon}
```

for fixed small $`\varepsilon>0`$. With $`\delta=n^{-1/4}`$, multiplying this right side by $`\sqrt n`$ candidate sites already leaves $`C_\varepsilon n^\varepsilon`$. The dependence of the constant on $`\varepsilon`$ matters.

Adapting this approach by strong approximation would require estimates for a window and barrier varying with the scale, a comparison of walk and Brownian local times, and a sum over both positions and levels. For the coupling rate of Csörgő and Horváth see E. Csáki, M. Csörgő, A. Földes and P. Révész, Lemma 3.5, (3.6), p. 528, <https://www.math.csi.cuny.edu/~foldes/pdf/79.pdf#page=14>. This would be an additional argument beyond Bass's fixed-parameter estimate. We make no claim about the best bound obtainable by adapting his method. Theorem 1 works directly with discrete excursions. The functional central limit theorem in §6 is used only for a positive-probability event on one doubling interval.

## Checks on the probability arguments

The section and equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/PROOF.md> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/GROWTH.md>.

### The local-time test

* **Adjacent generations.** Take $`2b`$ excursions, one positive and all the others two-step negative excursions. In the positive excursion make $`2b-1`$ trips from 1 to 2 and back before returning to 0. The positive crossing counts are $`1,2b-1,0,\ldots`$ and each adjacent sum is at most $`2b`$. The origin has $`2b+1`$ visits. Thus even a genuine favourite need not satisfy $`Z_j\le b`$. Section 2 pays for large jumps and bounds subsequent survival at each deterministic index. After index $`j`$ the new boundary is flat through $`2j`$ so that the remaining cost in (2) increases by at most a factor $`\sqrt2`$.
* **Inside a block.** Start with two short negative excursions. The origin leads with three visits. Make a positive excursion with four trips from 1 to 2 and back. The origin now has four visits and site 1 has five. Another short negative excursion restores a tie. Checking only one return in a block could miss a favourite. The allowance in §3 covers every prefix of the extra sample. Its exponential moment uses an average over dyadic scales and requires no independence between them.
* **First visits.** When $`m=0`$ there is no positive dyadic scale. A first-visit favourite requires every pre-hit count to be at most one. The passage bound in §4 makes the sum over sites finite in expectation.

### Two records at one site

After $`X_h`$ first wins, a step away and an immediate return give $`X_{h+1}=X_h`$ with conditional probability at least $`1/2`$. The intervening site had at most $`h`$ visits at $`t_h`$. Thus successive record holders can repeat very often. Bound (9) only becomes informative on separations comparable to or larger than $`H/(\log H)^2`$.

The factor $`\sqrt{d/H}`$ in the exponent of (9) comes from the deficit at failure in (15). For a late failure the second barrier is used at the *previous*, successful step. It puts $`Z`$ at least $`2\sqrt{dm}`$ below its own barrier then. A jump of at most $`\sqrt{dm}`$ leaves at least $`\sqrt{dm}`$ at failure. Dividing by $`\sqrt{Hm}`$ gives the required factor. The convergence argument only has to put the free chains in fixed open tubes with probability bounded below. No error estimate relative to a shrinking tube is needed.

In §8 sites can recur at different scales as well. The restriction $`H/R\le|X_h|\le RH`$ bounds the number of admissible dyadic scales per retained site by $`1+2\log_2 R`$. This is the denominator in (18) that prevents counting a site several times.

### Two sites at nearby visit levels

Deleting visits outside an interval leaves a hold when the walk steps out at an endpoint and comes back. Omitting that hold would change the local time. Being a global favourite at a visit implies being a favourite in the trace. The reverse implication can fail because a site outside the interval may already have a larger count.

The local tests in §10 use disjoint stacks. The order of the hits need not be independent of the intervening stacks. For example, starting from 0, consider which of 1 and 2 gets two visits first. If the first departure from 1 is to 0, site 1 wins surely. If it is to 2, the next step decides the winner. Equation (22) is applied for each fixed orientation while conditioning only on stacks outside the middle. The order enters as a necessary condition on paths before the probability estimate.

For one excursion the number of visits $`Y`$ to a specified site at distance $`r`$ satisfies $`\mathbb E Y=1`$ and $`\mathop{\mathrm{Var}}Y=4r-2`$. Hence the quadratic term in the exponential bound is $`G^2/((d+1)r)`$. Both this term and $`G/r`$ exceed a sufficiently large multiple of $`\log H`$ with the stated choice of $`C_0`$. The cutoff $`q\le2H`$ uses the actual final visit number $`h+d_0-1\le2H`$. Drawing unused extra excursions for a probability bound in §3 never extends this block of allowed visit numbers.

### Almost-sure order

An expectation upper bound of order $`(\log n)^3`$ alone would leave a nonsummable constant in Markov's inequality at a fixed multiple of that order. In §11 the variance estimate instead gives a summable bound $`O(k^2 2^{-k/2})`$ at scale indices $`J=2^k`$. Independence here is spatial, for traces with disjoint intervals.

For the reverse inequality, §12 uses independent blocks of increments. Condition (24) is essential. The past can contribute $`\delta H_j`$ visits to an old site, and each such site has fresh count at most $`h-\delta H_j`$. The new holder has $`h+1`$ visits, so remains the unique global favourite. The strong law is applied to the fresh-block events and to the sizes of the past contributions separately. Requiring a small past as well can discard only a controlled fraction of the blocks.

If $`R(n)`$ counts the distinct first record holders through time $`n`$, including the initial record, then on every path and for every choice $`v_i\in F_i`$,

```math
R(n)\le|\{v_0,\ldots,v_n\}|\le A(n).
```

The lower estimates use only those first holders. This proves the simultaneous assertion about selections without identifying the counts pathwise. On an uninterrupted rightward run the leftmost selection stays at 0 while all visited sites belong to the union.

## Source versions

SHA-256 digests of the complete files checked on 26 December 2026 identify the versions used for the main comparison.

* Erdős and Révész, <https://users.renyi.hu/~p_erdos/1987-26.pdf> — `48eaa6054c9bb18889637b0456960e67e4c52fa661387b8dc01ce24226d2ddbc`
* Shi and Tóth, <https://arxiv.org/pdf/math/0006173> — `849200a032f18ab82ba94bd127e5bc05458b3adb27c75740e701b37ee49cef7a`
* Bass, <https://arxiv.org/pdf/1303.2040> — `3e809b25438797e792cf7269d1595a50e8f2a7a78cecb38908ceac9322819d63`
* Kiwi S0381, <https://raw.githubusercontent.com/aadrianvv/kiwi-math-slopdrop/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md> — `57822d370743d274485b2e703ac280be60c5b1cd763ec4e012bf9c9b82c95602`

## Search scope and verification

The literature search on 26 December 2026 included the two spellings of favourite, sites, values, points, most visited, distinct and total counts, ranges of selectors, first records, jumps, ties and escape. It covered the original papers, citation lists for the 1987 chapter and the Shi–Tóth survey, selected later papers, arXiv, Crossref and DataCite. The survey citation list is at <https://api.semanticscholar.org/graph/v1/paper/ARXIV:math/0006173?fields=title,citations.title,citations.year>. The chapter citation list is at <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/978-94-009-3965-3_6?fields=title,citations.title,citations.year>.

Checks also covered the repository and issue history, indexed GitHub manuscripts, selected proof libraries and public problem registries. The search located the earlier bounds above and no earlier proof of the polylogarithmic bound for the historical union on the line. Missing abstracts, duplicate records, incomplete indexing, an OpenAlex quota limit and search timeouts restrict that conclusion. Priority is not established by these searches.

OpenAI Codex developed the proofs and carried out separate mathematical and source reviews. The mathematical checks covered the moving boundaries and excursion grid, the two-record estimate and the distinct arguments for the upper and lower almost-sure bounds. These are internal reviews of written arguments. There has been no formal verification or external refereeing. This describes the written proofs. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the conjectured bound, with an unspecified exponent, is recorded separately and was not part of these reviews.

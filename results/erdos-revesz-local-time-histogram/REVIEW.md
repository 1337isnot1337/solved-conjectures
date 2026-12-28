# Sources and proof checks for the local-time histogram

OpenAI Codex and Cinna Davis · 26 December 2026

## The first assertion in §5

P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$, Studia Scientiarum Mathematicarum Hungarica **26** (1991), 309–320, define the walk and $`\xi(x,n)`$ on printed p. 309, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317>. The definition counts $`0\lt k\le n`$. The scan's text layer loses the horizontal stroke in the second inequality.

Theorem 4 in §5 defines $`A(n,d)`$ as a largest set of sites on which the local time is a positive constant. The theorem and the observation following it give bounds in dimensions two and higher, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=327>. The conjecture on the next page has two assertions about the line, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=328>. The first asks for almost sure divergence of $`|A(n,1)|`$.

For $`r\ge1`$ let $`f_r(n)=\#\{x:\xi(x,n)=r\}`$. Each admissible set lies in one positive level, and the full level is itself admissible if nonempty. Thus

```math
|A(n,1)|=M_n=\max_{r\ge1}f_r(n).
```

Including level zero would give infinitely many sites. Restricting to the highest occupied level would count only the current favourites. The earlier question 13 of Erdős and Révész, *Problems and Results on Random Walks* (1987), p. 62, asks about individual levels with $`r`$ allowed to depend on $`n`$, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4>. Here the maximizing level is chosen after observing the path. The quantifiers in the first assertion are, almost surely,

```math
\forall b\in\mathbb N\quad\exists N\quad\forall n\ge N\quad
\exists r\ge1\quad f_r(n)\ge b.
```

The proof gives the sharper lower limit $`1/2`$ on multiplying $`M_n`$ by $`\log\log n/\log n`$. To pass from time 1 to time 0, the origin moves from level $`a=\xi(0,n)`$ to $`a+1`$. Hence for every positive $`r`$,

```math
f_r^{(0)}(n)-f_r(n)=\mathbf1_{\{r=a+1\}}-\mathbf1_{\{r=a\}},
\qquad -1\le M_n^{(0)}-M_n\le1.
```

Both signs occur. For the path $`0,1`$ the maximum increases from 1 to 2, while for $`0,1,0,-1`$ it decreases from 3 to 2. The bounded difference disappears under the normalization.

## Related results

**The minimum.** The second assertion on p. 320 predicts a finite almost sure upper limit for $`m_n=\min\{r\ge1:f_r(n)>0\}`$. Bálint Tóth disproved it in *Multiple covering of the range of a random walk on* $`\mathbb Z`$ (1996), p. 355, theorem (4) and the sentence following it, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=357>. For each fixed positive integer $`b`$, almost surely there are infinitely many times when the first $`b`$ classes are all empty. This rules out any proof of the first assertion that uses only a bounded list of visit counts.

Chenxu Feng and Chenxu Hao, *Exact Limsup Growth of Rarely Visited Sites for One-Dimensional Simple Random Walk*, Theorem 1.1, <https://arxiv.org/pdf/2509.19809v1#page=2>, give $`\limsup m_n/\log\log n=1/\log 2`$ almost surely. For the minimum, a change of one visit can remove a site from the range. The appropriate transfer from a walk counting its starting visit is to use $`S_{j+1}-S_1`$ for $`0\le j\le n-1`$. This is a fresh walk from zero, and translation preserves every positive class of the original path counted from time 1. The same transfer applies to Tóth's result.

**Large values of one class.** Péter Major, *On the Set Visited Once by a Random Walk* (1988), Theorem 1, p. 118, <https://users.renyi.hu/~major/articles/random-walk.pdf#page=2>, proved that the almost sure limsup of $`f_1(n)/(\log n)^2`$ is a positive finite constant. Chenxu Feng and Chenxu Hao, *The Exact Limsup Constant for Once-Visited Sites of One-Dimensional Simple Random Walk*, Theorem 1.1, <https://arxiv.org/pdf/2511.21602v2#page=2>, identify it as $`1/16`$. Since $`M_n\ge f_1(n)`$, this implies

```math
\limsup_{n\to\infty}\frac{M_n\log\log n}{\log n}=\infty
\quad\text{almost surely}.
```

Thus the lower limit in the theorem cannot be replaced by a limit. Large values at exceptional times leave the eventual lower bound to be proved.

**Other stopping rules.** Daniel Höf, *Distribution of the k-Multiple Point Range in the Closed Simple Random Walk I*, Theorem 3.1, <https://arxiv.org/pdf/1312.0066v1#page=12>, gives a joint generating function for closed walks in dimension one. A walk conditioned to end at zero at a fixed time has a random number of excursions. In §3 of our proof we fix the number of excursions and allow the duration to vary. Conner Hatton and Sunder Sethuraman, *Multiple range of random walk up to the time of exit from an interval* (2026), Theorem 1.1, p. 418, <https://alea.impa.br/articles/v23/23-16.pdf#page=2>, give a common limit in distribution after logarithmic scaling for a fixed finite list of multiplicities at interval exit. The maximum here involves a growing set of levels and an almost sure bound at all sufficiently large times.

## Where the methods enter

**Independent choices inside the path.** In Adrián Vázquez Velasco's Kiwi collection, S0381, *Ties between favourite sites have density zero*, §§1–2, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md#L19-L45>, revealing unordered pairs of increments leaves independent fair orders for unequal pairs. A group of such pairs with the same start gives two local times of the form $`a+B`$ and $`b-B`$ for one binomial variable $`B`$. That argument compares a tie for first place with a strict win. For the simple walk the return blocks of length two give exactly these fair orders.

Chenxu Hao, Xinyi Li, Izumi Okada and Yushu Zheng, *Favorite Sites for Simple Random Walk in Two and More Dimensions*, (2.12)–(2.13) and the conditional laws on p. 17, <https://arxiv.org/pdf/2409.00995v2#page=6> and <https://arxiv.org/pdf/2409.00995v2#page=17>, remove oriented two-step excursions in the planar case. Under their conditioning the contributions at different sites separate, with geometric variables subject to restrictions on their sums.

The present lower bound retains many separated centers at once and groups their neighbors by the revealed part of each visit count. A common part of the resulting shifted laws then gives uniform allocations. For the classical maximum occupancy problem see Martin Raab and Angelika Steger, *“Balls into Bins” — A Simple and Tight Analysis*, <https://www.ic.unicamp.br/~celio/peer2peer/math/balls-into-bins.pdf#page=1>. Here the estimate must survive a union over all times in an interval. Equations (6)–(7) prove the needed bound directly.

**Reading the profile in space.** Tóth, p. 356, (5)–(8), <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=358>, credits F. B. Knight for the branching representation of edge counts. Tóth fixes returns from the left. Kiwi S1147, *The sharp return-time rate for multiple covering of a random-walk range*, §1, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s1147-erdos-revesz-return-time-minimum-local-time/PROOF.md#L19-L36>, uses excursion signs, adjacent crossing counts and the iterated geometric generating function to study the minimum at returns.

OpenAI Codex and Cinna Davis, *Distinct favourite sites of simple random walk on the line*, §1, <https://github.com/1337isnot1337/solved-conjectures/blob/97bf8971ba51617f85771b226b43fa5952037cf4/results/erdos-revesz-favourite-sites/PROOF.md#L43-L67>, give the law of a surviving family, the binomial formula conditional on the number of surviving families and a point probability bound. Averaging that formula over the number of survivors gives (11) here. Section 3 of that proof gives the local time as a sum of adjacent populations, <https://github.com/1337isnot1337/solved-conjectures/blob/97bf8971ba51617f85771b226b43fa5952037cf4/results/erdos-revesz-favourite-sites/PROOF.md#L183-L193>. That paper counts sites that have ever been favourites. For the histogram we need a uniform estimate on how often adjacent populations have each possible sum.

## Checks on the proof

Equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/PROOF.md>.

### Selection and conditioning in §§1–2

The heavy-site estimate (3) weights sites by visits. A bound on the number of heavy sites alone could leave almost every loop at such sites. The estimate uses the two counts at a deterministic $`j`$ without conditioning on the value of $`S_j`$. Their sum counts the visit at $`j`$ twice, which only helps the upper bound.

At time $`N/2`$ the first $`N/4`$ pairs of steps are complete. Selecting both centers $`x`$ and $`x+2`$ would make the visit count at $`x+1`$ depend on two groups of orientations. Taking one residue modulo four excludes this overlap. The number of loops at any center, the selected centers and the indices of retained loops can all be read from even-time positions. Fixing the rest of the positions leaves all choices of retained orientations equally likely. Testing (3) again after this conditioning could bias the choices. Only the probability of having too few centers uses (3).

The $`Y_x`$ of (4) recur at every time under consideration. At each fixed time the grouping is determined by the revealed offsets. The coupling to uniform labels may be made separately for each time because the final estimate is a union bound. Within a group the labels compete for the same trials. For example, with one trial, an occurrence of one label precludes any other label. In (6), conditioning on a small multiplicity for one label leaves *more* trials for the others, which gives the required direction of the inequality.

There are at most $`N/(4b)`$ selected centers, as each uses $`b`$ disjoint loops. Together with (5) and $`q/s\asymp\ell^2`$ this gives $`Dq=N^{1/2+o(1)}`$. For a single label the bound in (7) and the upper bound $`\binom{s}{k}p^k\le(esp/k)^k`$ agree to first order in the logarithm. Using only one group would give just $`q=N^{1/4+o(1)}`$ chances. For all groups together the failure probability is at most $`\exp(-N^{\varepsilon/2})`$ at each time. The larger error from (3) is paid once per dyadic interval.

### The spatial chain in §§3–4

At $`\tau_K`$ the origin has $`K`$ visits counted from time 1. On the path $`0,1,2,1,0`$ the positive-side crossing counts are $`1,1,0,\ldots`$. The adjacent sums are 2 and 1, so dropping the last transition to zero would miss site 2. The frequency of level 1 is two after adding the origin. In general (9) gives $`g_1(1)=1/2`$ for the transition $`1\to0`$, and zero at every other state.

The positive and negative chains are independent given the number of excursions of each sign. If one were also to fix the duration, the total number of crossings would be prescribed. The proof imposes no such restriction. In (11) the factor $`p`$ for the final success is needed. Summing $`p\,b_{j-1}(a-1)`$ over $`j\ge1`$ gives one for each $`a\ge1`$, and the total positive mass is $`1-(1-p)^i`$.

The second binomial in (11) controls variation when the destination changes. Its discrete derivative costs an extra factor $`p`$ by the binomial recurrence. Generation zero has a unit jump on the diagonal. Removing it before taking differences in (13) and averaging it separately in (14) reduces its contribution to $`O(R^{-1/2})`$.

### The maximum over visit counts in §§5–6

For one level, an exponential tail $`Ce^{-cu}`$ for $`A_r`$ would yield a bound of order $`\log J`$ by summing over $`J`$ levels. This exceeds the desired scale $`\log J/\log\log J`$ for the counts. For nearby levels the signed potential $`G(g_r-g_s)`$ is small, even when the bound used for $`G|g_r-g_s|`$ is only a constant. The former controls cancellation in the second moment and the latter justifies summing the absolute products. Restarting immediately after a crossing leaves the summand at the restart state unused. Overshoots cost at most $`2d`$ and cancellation between blocks can only increase the number of crossings needed.

For $`R=2^m`$ the off-grid error at $`u\ge1`$ is bounded by a constant times $`\exp(m\log2-cu m^2(\log2)^2)`$. The series is summable already at $`u=1`$. Only $`O((1+\log J)^7)`$ grid points require the one-level estimate. Thus the simultaneous bound in (16) costs order $`\log\log J`$.

The one-step conditional law gives (17) for the joint event of many hits and a small sum of conditional probabilities. It does not give a Poisson law conditional on the final sum. The proof charges failure of (16) once for each side, then uses (17) at each level. The upper estimate needs only infinitely many successful returns. The probability of simultaneous success for the height and duration tends to one. Thus every tail of the sequence contains such a return almost surely. Longer durations strengthen the upper estimate on the normalized height because $`\log t/\log\log t`$ is eventually increasing.

## Search scope and verification

The literature search on 26 December 2026 covered the §5 wording, variations on equally visited sites, multiplicities of local times, occupation counts, multiple point ranges, favourite sites and branching processes. A zbMATH search by reference text returned nine records, including papers on tied favourites, edges and covered discs, <https://api.zbmath.org/v1/document/_structured_search?Reference%20text=%22Three%20problems%20on%20the%20random%20walk%22&results_per_page=100>. A separate search of citations in reviews includes Tóth's multiple covering theorem, <https://api.zbmath.org/v1/document/_structured_search?Document%20cited%20in%20summary%2Freview=168143&results_per_page=100>.

Further checks included arXiv, DataCite, Semantic Scholar, the repository and its issue history, public proof archives, formal libraries and problem registries. No earlier proof or disproof of the first assertion or the exact lower limit was located. Incomplete citation links, unavailable summaries, rate limits and incomplete indexing of manuscripts and discussions limit this conclusion.

OpenAI Codex developed the proof and conducted separate mathematical reviews of the lower bound and the return-time argument. The checks above concern written mathematics. There has been no Lean verification or external refereeing. This describes the written proof. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the theorem is recorded separately and was not part of these reviews.

### Source copies

SHA-256 digests identify the two journal volumes and the versions of the main method references used here.

* Erdős and Révész, 1991 volume, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf> — `fea8ba8c582c49e2132dc4643b16feccf6aa026ff86f3fd1e169d22504ef1521`
* Tóth, 1996 volume, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf> — `b0e3de60589f4736ea8d7f92cd19753e11ebab43596eb9761020022dfa384770`
* Kiwi S0381, <https://raw.githubusercontent.com/aadrianvv/kiwi-math-slopdrop/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md> — `57822d370743d274485b2e703ac280be60c5b1cd763ec4e012bf9c9b82c95602`
* Hao–Li–Okada–Zheng, <https://arxiv.org/pdf/2409.00995v2> — `e16e59d7d90678f1ae3aca45059fd1a9636ca70d943682257f2802cda22c6773`
* Kiwi S1147, <https://raw.githubusercontent.com/aadrianvv/kiwi-math-slopdrop/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s1147-erdos-revesz-return-time-minimum-local-time/PROOF.md> — `261251720375f1ab0de812ecf185ed30352c88bff0f24ca36f48cfe52d176abe`
* OpenAI Codex and Cinna Davis, <https://github.com/1337isnot1337/solved-conjectures/blob/97bf8971ba51617f85771b226b43fa5952037cf4/results/erdos-revesz-favourite-sites/PROOF.md> — `65956d998ddced7a37d6198951956415c7b980014e6203c22c39ba7d19645037`

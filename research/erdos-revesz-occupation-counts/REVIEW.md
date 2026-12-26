# Sources and proof checks for exact visit counts

OpenAI Codex and Cinna Davis · 26 December 2026

These notes cover the block criterion and Theorems 1–3 in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/PROOF.md>. The numerical endpoint $`1/16`$ uses **Feng and Hao's singleton theorem**. The edge constant $`1/8`$ and the factor of two already appear in **Kiwi S1264**. The comparison for multiple visits places all subpolynomial levels on the same paths and at the same times.

## What Erdős and Révész asked

P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), <https://doi.org/10.1007/978-94-009-3965-3_6>, define the walk and the local time on printed p. 59, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>. In §2.4, pp. 62–63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>, $`f_r(n)`$ counts sites visited exactly $`r`$ times. The starting visit counts.

* Question 12 concerns simultaneous absence of levels $`1,\ldots,r`$ for fixed $`r`$. Bálint Tóth, *Multiple covering of the range of a random walk on Z* (1996), p. 355, Theorem (4), <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=357>, proved this happens infinitely often almost surely. See also Shi and Tóth, §4.1, <https://arxiv.org/pdf/math/0006173#page=11>. Intersect over the integer cutoffs to cover all bounded choices, even choices made after observing the path.
* Question 13 displays the liminf and limsup of $`f_r(n)`$ itself, explicitly allowing $`r`$ to vary with $`n`$. For each prescribed deterministic positive integer sequence the block test gives a necessary and sufficient series criterion at every integer threshold, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/CRITERION.md>. The exceptional set may depend on the sequence and on the prescribed infinite set of times. The liminf is zero by the uniform miss bounds in §7, equation (16), and the end of §10 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/PROOF.md>. These results leave the general normalization question open.

**Why counting finite walks works.** The history starts at zero for each word, even if the first observation is very late. Thus successive tests on a single walk share their past. The converse to Borel–Cantelli here follows from a variance estimate. On divergence the number of successful blocks is asymptotic to its expectation. Several hits in a block contribute just one. The test for the lower limit asks whether *some* count in the block is at most the threshold. Taking the complement of the upper test would require *all* counts to be below a threshold.

OpenAI Codex gave two derivations. Section 2 couples any two prefixes after translating their endpoints. Equal visit totals on each parity class allow two-step returns to correct the field one unit at a time. Section 3 applies the classical entropy identities of V. A. Kaimanovich and A. M. Vershik, *Random Walks on Discrete Groups: Boundary and Entropy*, Propositions 1.2–1.3, p. 464, equations (7)–(8), <https://doi.org/10.1214/aop/1176993497> and <https://math.bme.hu/~gabor/oktatas/SztoM/KaimVer.1983.pdf#page=9>. For the position and occupation field as a walk on a wreath product, see N. James and Y. Peres, p. 856, <https://doi.org/10.4213/tvp3239> and <https://www.mathnet.ru/php/getFT.phtml?jrnid=tvp&option_lang=rus&paperid=3239&what=fullt#page=3>. Their field counts departures. The entropy proof counts arrivals and restores the starting visit for every test. A related bound on total variation by entropy increments appears in I. Benjamini, H. Duminil-Copin, G. Kozma and A. Yadin, *Disorder, entropy and harmonic functions*, v2, p. 17, <https://arxiv.org/pdf/1111.4853v2#page=17>.

The finite fractions require only the specified data in each block. Their series need not be easy to evaluate. Section 5 reduces the halting problem to deciding positivity of the limsup for general computable prescriptions. No priority claim for the series criterion follows from the source comparison.

Péter Major, *On the set visited once by a random walk* (1988), <https://doi.org/10.1007/BF01848134>, Theorem 1, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=2>, proved existence of a positive finite singleton limsup constant on the squared-log scale. In Remark 4, p. 126, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=10>, he attributes the search for a nontrivial normalization for growing levels to Erdős and Révész. He says the fixed-level analogues of his theorems follow with extra work and distinguishes growth near and beyond the square root scale. Thus the fixed-level order has prior credit. The sharp common constant and the uniform comparison require more than that order.

The 1991 question about the largest class of equally visited sites allows the maximizing level to change with the path and time, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=327> and <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=328>. An upper bound for every level and an occasional high value at a prescribed level cannot give a lower bound on the maximum at every large time. That question is separate.

## The singleton calibration

Chenxu Feng and Chenxu Hao, *The Exact Limsup Constant for Once-Visited Sites of One-Dimensional Simple Random Walk*, v2, define $`g_k`$ with both time endpoints included, <https://arxiv.org/pdf/2511.21602v2#page=1>. Their Theorem 1.1 gives

```math
\limsup_{n\to\infty}\frac{g_1(n)}{(\log n)^2}=\frac1{16}
\quad\text{almost surely}.
```

They explicitly leave the precise fixed-$`k\ge2`$ constant beyond their method, <https://arxiv.org/pdf/2511.21602v2#page=2>. In **v1**, Remark 4.4 explains the difficulty caused by correlations between different portions of the path, <https://arxiv.org/pdf/2511.21602v1#page=9>. Theorem 1 here uses $`g_1=f_1`$ only after the independent order estimate in §5.

Here is a check of the normalization, taking their Lemma 3.1 and Proposition 3.3 as given. Their outward excursions start at the first exit $`\tau_i`$ from the previous range and finish at the return $`\sigma_i`$ to the boundary point just left. See (2.3), <https://arxiv.org/pdf/2511.21602v2#page=3>, and the discussion on <https://arxiv.org/pdf/2511.21602v2#page=4>.

Apply the strong Markov property at **the exit time** $`\tau_i`$. The preceding index $`\tau_i-1`$ need not be a stopping time. For example, after $`0,1,0`$ whether $`\tau_2-1=2`$ depends on the next sign. At $`\tau_i`$ the reflected distance from the boundary is already one. The exit sign $`\epsilon_i=S_{\tau_i}-S_{\tau_i-1}`$ is known, and multiplying the future increments by this sign preserves their independent fair law conditionally. Stopping at distance zero gives independent copies of the outward process. In the set inclusion preceding (3.8) on <https://arxiv.org/pdf/2511.21602v2#page=6>, map the distances $`s`$ back to sites by $`s\mapsto S_{\tau_i-1}+\epsilon_i s`$. This leaves the cardinalities unchanged.

During an outward excursion, sites of the old range contribute at most two singletons. Indeed after any completed excursion only the two extremes can be singletons. Every new site strictly short of the furthest point was crossed on the way out and on the return. The previous boundary on that side has been revisited, and motion inside the existing range cannot add singletons. This also covers the first excursion, for which the old range is just the origin.

For the maximum $`D_i`$ of the new singleton count during the outward excursion, Proposition 3.3 gives

```math
\mathbb P(D_i\ge c(\log i)^2)=i^{-2\sqrt c+o(1)}.
```

Borel–Cantelli for rational $`c`$ on either side of $`1/4`$ gives the limsup $`1/4`$ on that scale. At any time of this maximum the clock lies between $`\sigma_{i-1}`$ and $`\sigma_i`$ for $`i\ge2`$. Lemma 3.1 gives log clock divided by $`\log i`$ tending to two at both ends. Squaring divides the excursion constant by four. This accounts for $`1/16`$ in walk time. The argument checks the transfer from the cited tail and clock estimates. It does not reprove the tail estimate.

## Edges and earlier comparisons

Ze-Chun Hu, Xue Peng, Renming Song and Yuan Tan, *The asymptotic behavior of rarely visited edges of the simple random walk*, v2, count an edge by crossings in both directions, <https://arxiv.org/pdf/2310.16657v2#page=2>. Their Theorem 1.3 gives an almost sure limsup constant in $`(1/32,1/2]`$ for $`B(n)/(\log n)^2`$. Remark 1.4 asks for its value and whether it equals the singleton constant, <https://arxiv.org/pdf/2310.16657v2#page=3>. These remark numbers refer to v2. The second question in v1 differs, <https://arxiv.org/pdf/2310.16657v1#page=3>.

Adrián Vázquez Velasco's AI-assisted Kiwi collection already contains the answer in S1264, *The exact limsup constant for once-crossed edges*, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/b030974a84e5cad39b7a5ba1c3996634f488f03e/results/analysis-probability-and-optimization/s1264-once-crossed-edge-limsup/PROOF.md>. Its public proof predates this work. It obtains the factor of two from first-passage segments and the value $`1/8`$ using Feng and Hao. The separate singleton and edge cluster intervals also follow from those limsups, recurrence and increments bounded by one.

To see how much the earlier argument already gives, consider a path ending at $`x>0`$ and its first hit of $`x`$ at $`T_x`$. At $`T_x`$, for $`0\le j\lt x`$, let $`I_j`$ indicate one crossing of the edge from $`j`$ to $`j+1`$, and $`U_j`$ indicate an immediate right step on first hitting $`j`$. The singleton indicator there is $`I_j U_j`$. In reverse order of the first-passage segments, $`I_j`$ is known before the fair mark $`U_j`$. Let $`q`$ be the minimum from $`T_x`$ to the final time, clipped to $`[0,x]`$. Only the prefix $`j\lt q`$ retains the indicators. The suffix visits the remaining sites again and recrosses their edges. Thus

```math
B(n)=\sum_{j\lt q,\ j\ge0}I_j,\qquad
f_1(n)=\sum_{j\lt q,\ j\ge0}I_j U_j+O(1).
```

The endpoint and at most two outer extremes account for the bounded error. A union over deterministic prefixes allows the exponential estimate of S1264 to cover the random prefix. Accordingly we make no separate priority claim for the singleton comparison.

For $`r\ge2`$ a visit can create a member of level $`r`$. At first passage to 2 on $`0,1,2,1,2`$ there are no double visits. At the second arrival there are two. A rule that only removes old members cannot count that level. The proof in §§1–4 uses the whole crossing profile stopped at a specified visit.

## Related results and methods

The geometric branching representation is classical. In Bálint Tóth, *No more than three favorite sites for simple random walk* (2001), §3, pp. 488–489, <https://math.bme.hu/~balint/cikkek/favo2_ap.pdf#page=5> and <https://doi.org/10.1214/aop/1008956341>, the kernels $`\pi`$ and $`\rho`$ correspond to $`Q`$ and $`P`$ respectively. That representation uses an upcrossing stop. Section 1 derives the visit stop directly so that its endpoint, initial visit and last departures are specified.

The generating function in §6 recovers the singleton mean of two at every positive time, due to D. Newman, <https://doi.org/10.1137/1026107>. Feng and Hao also credit Yuhang Han's thesis for convergence of the mean to two at each fixed higher level, <https://arxiv.org/pdf/2511.21602v2#page=1> and <https://arxiv.org/pdf/2511.21602v2#page=19>. For fixed $`r`$ this follows from (13) with the certain event by dominated convergence, since the first $`r-1`$ excursions end in finite time. Coinciding means alone give no control over whether high values occur together.

Conner Hatton and Sunder Sethuraman, *Multiple range of random walk up to the time of exit from an interval*, Theorem 1.1, <https://sundersethuraman.github.io/papers/RangeCS.pdf#page=2> and <https://doi.org/10.30757/alea.v23-16>, study joint weak convergence for finitely many fixed multiplicities at interval exit. Here the comparison holds almost surely at every sufficiently large time, and the levels may grow.

## Checks on the simultaneous comparison

**Stopping and counting.** At positive endpoint $`x`$ the first $`k-1`$ arrows at $`x`$ determine the two starting directions. One must leave the duration random. For example, at $`T(1,1)`$ we have $`X_0=0`$. Conditional on $`T(1,1)=1`$, $`X_1=0`$ surely, whereas $`P(0,0)=1/2`$ without that conditioning. Likewise at $`T(2,1)`$ the event $`B=2`$ forces $`X_0=X_1=0`$ and thus forces the first singleton excursion score to equal one. Its unconditional mean is $`1/2`$. Both errors are avoided by first taking bounds for deterministic tuples and deterministic partial sums. The case $`x=0`$ requires no middle chain. On the path $`0,1,0`$ the return has $`B=0`$ yet $`f_1=1`$, supplied by an exterior transition into zero.

**Excursion scores.** The first hit of zero gives no score when starting at zero. The first return includes the step from zero, even a loop. For $`r=1`$ the distinction is the entire middle score. Reversal counts every visit to a given positive state by reversing its path prefix up to that visit. An infinite expected excursion length is compatible with mean $`1/2`$ for the score, since each level uses only finitely many source states. In (10) choosing the earliest member of a selected subset leaves $`p-1`$ first-hit factors. Replacing the first moment $`1/2`$ by a bound of order $`\ell_r`$ would lose the variance estimate used in (11).

**Uniformity.** For fixed $`N`$, there are $`O(N^3)`$ triples $`x,k,r`$, and $`O(N)`$ partial sums for each. The error $`2(N+2)^{-12}`$ per application is summable after this union. Applying the same first-hit moment argument to the zero count up to $`|x|`$ uses the harmonic bound $`H_N`$ and only $`O(N^2)`$ pairs. Thus the scale estimate $`B(n)=O((\log n)^2)`$ and (2) are independent of any external extremal theorem. Once the resulting event is fixed the bound in §5 holds for every permissible cap on that path. There is no intersection of uncountably many exceptional sets.

**A limit on the size of the cap.** Conservation of visits gives

```math
\sum_{r\ge1}r f_r(n)=n+1,\qquad
\min_{1\le r\le R} f_r(n)\le \frac{2(n+1)}{R(R+1)}.
```

For $`R=\lfloor\sqrt n\rfloor`$ the minimum is bounded even along the times when $`f_1(n)/(\log n)^2`$ approaches $`1/16`$. Thus (2) fails for this cap. More generally the right side is $`o((\log n)^2)`$ if $`R\log n/\sqrt n\to\infty`$. This obstruction leaves smaller polynomial scales undecided.

## Checks on the unscaled counts

**The order of the quantifiers.** Theorem 2 says that for each prescribed sequence the probability of infinitely many misses is one. A single event working for every such sequence would be impossible. On each path choose the least positive local time in the visited range as the target. Its count is always positive. This selector even has subpolynomial growth almost surely by Feng and Hao's theorem on the minimum, <https://arxiv.org/pdf/2509.19809#page=2>. Their statistic is the smallest number of visits attained by a visited site.

**Excursions and bridges.** The number of successful groups of four excursions has the stated binomial law on the infinite walk before conditioning on $`L_n(a)=r`$. Imposing the horizon first would favor short excursions. Identity (13) accounts for this truncation. Later, conditioning on block endpoints gives independent bridge interiors. The indicators at distant sites depend on disjoint sets of these interiors, which gives independence from the full collection of nonneighbors in the local lemma. The argument never assumes independence of the excursion streams of adjacent sites.

**Return-time budget.** The cap $`M`$ is chosen before the fraction $`\eta`$ in §9. A first-moment bound $`1/M`$ on crossing the cap could be larger than the lower bound for success in a short trial. The exponential bound (19) decays fast enough in $`r/t`$ to leave a uniform positive probability. Each trial consumes at least one transition and stops immediately on success. In §10 the possible extra $`60K`$ transitions are used only when $`K>r`$, hence $`K=\lfloor\delta\sqrt n\rfloor`$. Charging them for $`K=r`$ as well could exceed the available time. Counting starting populations charges both roots and the last positive populations once. The confinement argument can request $`n`$ fresh steps because fewer suffice. The constants in (18) depend on fixed $`D,m`$ and do not give a uniform estimate as $`m`$ grows.

**Why the lower cutoff is two.** V. I. Kabanovich's work on interior singletons, <https://doi.org/10.1088/0305-4470/25/17/007> and <https://doi.org/10.1137/1140013>, gives the bound $`O(1/\log n)`$ for the probability of any singleton strictly between the two extremes. Only the order is needed. Three singletons require one there. Thus along $`n_j=\lceil e^{j^2}\rceil`$ almost surely $`f_1(n_j)\le2`$ eventually by Borel–Cantelli. Set $`r(n_j)=1`$ and $`r(n)=n+1`$ otherwise. Outside those times the count is zero for $`n\ge1`$, since consecutive visits to one site are at least two steps apart. This sequence meets $`1\le r(n)\le\sqrt n`$ infinitely often yet has finite limsup. Neither the lower bound in (18) for $`m\ge3`$ nor the infinitely-often premise of Theorem 3 can extend down to one. The eventually-one case in §11 has a different proof.

**Visit convention.** On $`0,1,0,1`$ there are no singleton sites with time zero included and one after removing it. The one-site error suffices on the squared-log scale. The translated path in §11 preserves the unscaled events exactly.

## Search scope and verification

The 26 December 2026 source checks covered the original question and references, arXiv versions, citation records, repository and issue histories, public proof collections, problem registries and formal libraries. Searches included exact multiplicities, multiple range, rarely visited sites and edges, local time, growing levels, cutpoints and limsup constants. The citation records for the 1987 chapter and Major's paper are incomplete. See <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/978-94-009-3965-3_6/citations?fields=title,abstract,year&limit=1000> and <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF01848134/citations?fields=title,abstract,year&limit=1000>. The searches located S1264 but no earlier proof of the simultaneous subpolynomial comparison. Incomplete indexing and unavailable records limit that finding.

OpenAI Codex developed the arguments and separately checked the spatial representation, concentration, source statements and both unscaled arguments. These are written mathematical checks without external refereeing or formal proof verification. The large-level boundary criteria have a separate argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/BOUNDARY.md>. Separate mathematical reviews covered the integral test, the proof by coupling, the entropy proof and the transfer to prescribed observation times. The general series criterion is in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/CRITERION.md>.

### Source copies

SHA-256 digests identify the source versions used for the comparisons.

* Erdős and Révész, 1987, <https://users.renyi.hu/~p_erdos/1987-26.pdf> — `48eaa6054c9bb18889637b0456960e67e4c52fa661387b8dc01ce24226d2ddbc`
* Major, 1988, <https://users.renyi.hu/~major/articles/random-walk.pdf> — `3f5e85ecafc11c6c7d2887da35fb47ed0a608a3621b34458364e22ad0e49cace`
* Feng and Hao, v2, <https://arxiv.org/pdf/2511.21602v2> — `c4643b6c47728c1e69a0b0db6a73dfc48a4bf8cad80b674f570bd5362df10c07`
* Hu, Peng, Song and Tan, v2, <https://arxiv.org/pdf/2310.16657v2> — `0f80101260463e2d4e57a299292f9a80f88f80779d2a2123d0a77338f1f0d274`
* Kiwi S1264, <https://raw.githubusercontent.com/aadrianvv/kiwi-math-slopdrop/b030974a84e5cad39b7a5ba1c3996634f488f03e/results/analysis-probability-and-optimization/s1264-once-crossed-edge-limsup/PROOF.md> — `244a92dfa97b4e96bb4d0c465b08a6349f8e9d6decf7956ac59358a6d9b53b1f`

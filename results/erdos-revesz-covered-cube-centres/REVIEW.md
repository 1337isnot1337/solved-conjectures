# Review of the centre laws for completely covered cubes

OpenAI Codex and Cinna Davis · 26 December 2026

## The source and the meaning of speed

P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), §3.2, pp. 63–64, <https://doi.org/10.1007/978-94-009-3965-3_6>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>, distinguish a cube about the origin from a cube elsewhere. Question 16 concerns volume. Question 17 asks about location, with part (a) on planar divergence and part (b) on speed in dimensions at least three. Question 18 goes on to partial coverage.

The paper specifies coordinate axes, integer half-side and times $`1\le k\le n`$ for the square about the origin. We use all lattice translates of the corresponding cube. The authors prescribe neither a tie rule nor a mode of convergence in 17(b). Equation (1) gives an almost-sure exponent simultaneously for all maximisers. Theorem C describes the fluctuations at the diffusive scale. The proof does not give a sharp iterated-logarithm envelope, a result for rotated cubes or a planar centre law. Section numbers and equation numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/PROOF.md>.

## Which estimates were already available?

* Révész obtained earlier bounds for balls, see *On the volume of the spheres covered by a random walk*, <https://doi.org/10.1017/CBO9780511983917.027>. Erdős and Révész, *Three problems on the random walk in* $`\mathbb Z^d`$, Studia Scientiarum Mathematicarum Hungarica **26** (1991), 309–320, credit these bounds in Theorem A and give the almost-sure limit $`\log R_{\rm ball}(n)/\log\log n\to1/(d-2)`$ in Theorem 1*. See <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317> and <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>. Radius comparisons by fixed factors preserve the limit. This already gives the corresponding volume exponent $`d/(d-2)`$ for cubes.
* Xinyi Li, Jialu Shi and Qiheng Xu, *Large Deviations of Cover Time of Tori in Dimensions* $`d\ge3`$, (0.11) and the paragraph after it, <https://arxiv.org/pdf/2411.16398v3#page=4>, give the lower bound for a single infinite walk and state sharpness. Their $`Q(0,2r+1)`$ equals $`D_r`$, <https://arxiv.org/pdf/2411.16398v3#page=5>. The sharp coefficient appears in [version 3 of 17 July 2025](https://arxiv.org/abs/2411.16398). The [2024 version](https://arxiv.org/pdf/2411.16398v1#page=5) has a weaker coefficient and discusses sharpness conditionally. The main theorem about cover times on a torus concerns a different event.
* Xinyi Li and Jialu Shi, *Phase transitions in the hard-wall large deviations for the Gaussian free field*, Proposition 0.6, <https://arxiv.org/pdf/2611.14448v1#page=5>, prove the positive-level interlacement estimate used in §2. We take this proposition as an input. In their (1.5), <https://arxiv.org/pdf/2611.14448v1#page=7>, the factor $`1/d`$ converts Brownian to lattice capacity. Take the closed cube $`D=[-1,1]^d`$ and $`N=r`$, as in their definition of $`D_N`$, <https://arxiv.org/pdf/2611.14448v1#page=2>. Equivalently $`\mathop{\mathrm{cap}}\nolimits_{\mathbb R^d}([0,1]^d)=d c_d/2^{d-2}`$ by scaling, translation and regularity of the cube. With side $`2r+1`$ this recovers the same coefficient $`2g c_d`$ of $`r^{d-2}\log r`$.
* Xinyi Li, *A short proof of the lower bound for disconnection by simple random walk*, <https://arxiv.org/pdf/2612.08989#page=2>, <https://arxiv.org/pdf/2612.08989#page=3> and <https://arxiv.org/pdf/2612.08989#page=4>, credits the coverage idea and uses geometric restarts and Hölder's inequality for disconnection. The comparison in §2 adapts this method to coverage. Li and Shi describe language-model assistance at <https://arxiv.org/pdf/2611.14448v1#page=6> and Li at <https://arxiv.org/pdf/2612.08989#page=4>.

We treat the unrestricted volume equivalent and the common logarithmic escape exponent as deductions from this earlier work. The diffusive conclusions require further control of the visits producing a maximiser and the sampling of ties.

## Checks on the argument

OpenAI Codex separately reviewed the walk estimates, the comparison with earlier results, the deterministic-time and record-time laws, and the limits for sets of centres. These are internal checks of written mathematics. They do not constitute external refereeing or formal verification.

### Comparison and time conventions

In §2 a cut replaces one return to the cube by escape followed by an independent start. The density bound remains valid when a point is interior, since a positive numerator would force a positive transition by (3). The first and last entries of a concatenated list have the same initial and final factors as for a single list. Summing the weights over all cuts therefore accounts for every length, including a one-entry list.

At zero intensity there are no trajectories. Equation (4) uses a positive fixed $`\gamma`$ while taking the spatial limit, and only then sends $`\gamma`$ to zero at a fixed Hölder exponent. The cost $`\ell/t`$ divided by $`L_r`$ disappears in this order of limits. Taking the exponent to infinity last recovers the matching lower bound for one walk.

In §3, $`(I-P)f_A`$ is nonnegative since visiting all of $`A`$ from time one suffices for coverage from time zero. This gives a bound on a discovery gap *relative to the probability of eventual success*, even when that probability is very small. Restarting at completion controls the last visit as well. An unconditional estimate for late returns would lose the factor $`p_m`$ in (9).

In §4 the candidate centre $`S_j-w`$ is known at time $`j`$. Taking the first visit ensures the past contributes no earlier point to the cube. The restarted walk may count its initial site precisely because $`j\ge1`$. The trials for the lower bound can share an endpoint, since each event uses only relative increments. For the exclusion of small centres, summing the Green function over a ball costs the square of its radius. This yields a summable bound on dyadic intervals once $`a^{d-2}>1-2\alpha`$. Monotonicity is used for the largest radius. A particular maximising centre need not move monotonically.

### Sampling and first appearances

Uniform choice of a winning block would give too little weight to blocks with several distinct maximisers. Sampling a pair of a winning block and one of its local centres uniformly gives the required weights. The event in (31) guarantees a bijection between pairs and distinct global centres. The auxiliary experiment is defined before imposing that event. Conditioning the block law on it could invalidate the independence used in (32).

Reflection preserves the counts even if it changes the selected local centre. The approximation by the position before the block costs at most $`B`$. The maximal inequality controls all possible prefixes of displacements, including the prefix selected from their own blocks. The limit (27) averages over the walk and sampling. Its time and position are dependent, with conditional covariance $`U I_d/d`$ for the position.

At first attainment the maximum can jump past $`r`$. For example, take a finite path from zero to $`e_1`$, visit all of $`D_{2r}\setminus\{0\}`$ within that connected set, return to $`e_1`$ and then step to zero. This has positive probability. Every $`r`$-cube inside $`D_{2r}`$ contains zero, which the observed range omits until the last step. The maximum then reaches $`2r`$ at once. This checks the need for $`R_n\ge r`$ in the definition of $`\mathcal T_r`$ and shows why (10) suffices for all tie rules.

The deterministic cutoff in §6 precedes any choice of the first successful block. Thus (9) applies without bias. The exact geometric series uses the joint transform of a displacement and failure. It would be unsafe to replace this by a product of their marginals. The bound by $`qJ`$ gives convergence of the rescaled means, which weak convergence alone would not ensure.

For (29) the sequence of record times may depend on the target and the realised walk. Removing a fixed prefix eventually preserves the entire family of covered cubes at each sufficiently large radius, after translation. This makes the liminf event independent of every finite increment cylinder. The probability-one event is obtained from countably many rational targets and tolerances before passing to every real target.

## An independent route to Theorem C

The sharp estimate (2) can be dispensed with for (27)–(29). Here are the details, which also check the effect of counting a centre in several blocks. Retain the elementary heat and Green bounds, (5), (6), (8), (9) and (30).

For $`K=D_m`$, $`m\ge1`$, let $`L_K`$ be the total number of visits over the infinite walk. The heat bound gives

```math
\sup_x\mathbb E_x L_K
\le\sum_{j\ge0}\min(1,C|K|(1+j)^{-d/2})\le C_0m^2.
```

Put $`b=\lceil2C_0m^2\rceil`$. Markov's inequality and restarting after each group of $`b`$ visits give $`P_x(L_K\ge jb)\le2^{-j}`$. Counting the restart site again only increases the bound on subsequent visits. Coverage requires at least $`|K|`$ visits, so $`p_m\le C\exp(-c m^{d-2})`$. This suffices for the superpolynomial decay used throughout §§6–7 and proves (28)–(29) by those arguments.

For (27) put $`L=\lceil(\log n)^2\rceil`$ and $`u_m=n p_m`$. By (8), $`P(R_n\ge L)=o(1)`$. Repeating a fixed path covering a unit cube gives $`P(R_n=0)=o(1)`$. Take $`B,h`$ as in §5. Uniformly over $`1\le m\le L`$, (9) gives $`\mathbb E N_m\le u_m n^{-1/12+o(1)}`$. Two consequences of Markov's inequality hold simultaneously with probability tending to one, by a union bound over $`L`$ radii.

* When $`u_m\le n^{1/24}`$, there are no bad centres at that radius.
* When $`u_m>n^{1/24}`$, there are at most $`u_m n^{-1/24}`$ bad centres.

With probability tending to one each site has at most $`C_1\log n`$ visits by time $`n`$. Indeed for return probability $`\rho<1`$, a union over possible first visits bounds the exceptional probability by $`n\rho^{\lfloor C_1\log n\rfloor-1}`$, small for large $`C_1`$.

Choose an optimal offset $`x_m\in D_m`$ as in (33). By (6) there is a deterministic integer $`t_m\le C_2(1+m)^{d+10}`$ with $`P_{x_m}(H_m\le t_m)\ge p_m/2`$ for every $`m`$, enlarging finitely many durations by monotone convergence. Run consecutive trials of $`t_m`$ increments starting at time one, each with this offset. When $`u_m>n^{1/24}`$ their expected success count is at least $`c u_m/t_m`$, and their variance is at most their mean. Chebyshev's inequality and a union bound over $`m\le L`$ give at least $`c' u_m/t_m`$ successes simultaneously with probability tending to one. Indeed the sum of the error bounds is $`O(L(1+L)^{d+10}n^{-1/24})=o(1)`$.

A given centre $`z`$ can arise from at most $`C_1\log n`$ of these trials, since each starts at $`z+x_m`$. There are therefore at least $`c''u_m/(t_m\log n)`$ distinct covered centres in the second case. Each bad centre contributes at most $`C_1\log n`$ block pairs, since each such block visits that centre. Even after this multiplicity, the ratio of bad pairs to distinct covered centres is $`O(t_m(\log n)^2 n^{-1/24})=o(1)`$ uniformly.

At $`m=R_n`$ these bounds ensure a good centre exists, so the largest block radius is the true maximum. Both uniform sampling laws give mass $`1-o(1)`$ to good centres, and there they coincide after conditioning on a good choice, one pair per centre. They can thus be coupled to agree on a good centre with probability tending to one. Its first visit, completion and last visit lie in the chosen block. This replaces (31) for the purpose of (27), and the reflection calculation (32) completes the proof.

## Related results and scope of the search

The search on 26 December 2026 covered the source title, citation records, variants of the authors' names, balls, cubes, spheres, fully covered regions, thick and favourite sites, occupation, early coverage and interlacements. It included arXiv, indexed papers and author pages, Semantic Scholar, DataCite, public problem registries, indexed formal libraries, both repository branches and issue history. For the source citation query see <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/978-94-009-3965-3_6/citations?fields=title,externalIds,publicationDate&limit=1000>.

The following distinctions affect the interpretation of the result.

* A. Dembo, Y. Peres and J. Rosen, *How large a disc is covered by a random walk in n steps?*, Theorem 1.1, <https://arxiv.org/pdf/math/0503139#page=2>, treat the planar size exponent. The problem at <https://www.erdosproblems.com/1164> concerns a fixed planar disc about zero. The numbering 17(b) belongs to the 1987 paper.

* In a separate [Lean development for Erdős 1164](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1164.lean#L5-L42), the logarithm of the radius of the covered disc about zero has order $`\sqrt{\log n}`$ in probability. The theorem concerns a planar disc with a fixed centre. Our question asks where the centres of the largest covered cubes lie in dimensions three and higher.
* E. Csáki, A. Földes and P. Révész, *On the behavior of random walk around heavy points*, Corollary 1.2, <https://www.math.csi.cuny.edu/~foldes/pdf/AroundHeavyPoints.pdf#page=6>, use the infinite range around sites selected by local time. A heavy site need not centre the largest completely covered cube by time $`n`$.
* A. Jego's Theorem 1.2.1, (5), <https://arxiv.org/pdf/1809.04369#page=5>, gives a limit involving Brownian occupation for extreme local times up to box exit. The statistic here requires a visit to every point of a growing cube and a rule for sampling among ties at a deterministic horizon.

The search did not identify a previous statement of the joint or simultaneous location laws in Theorem C. Some citation queries were rate-limited and some full texts were unavailable. This finding cannot establish priority.

## Check on the set-valued limit in §8

For (34) the counting measures live on the closed interval, with the weak topology. Integer masses are essential. For general finite measures $`j^{-1}\delta_0\to0`$ while the supports stay nonempty. The coupling changes only a tight number of blocks and bounds the accumulated error of the whole path. The passage to the independent limit uses bounded continuous tests. A bounded measurable test can fail, for instance the indicator that all atoms occur at rational times. This equals one on every block grid and has expectation $`e^{-\lambda}`$ under the limiting Poisson law.

The support map discards multiplicities, and (34) counts no microscopic clusters. The critical limit for the actual maximising set is conditional on the exact maximum along a subsequence. The divergence of $`(\log a_r)/r`$ guarantees some unbounded ratios of successive means. It gives no separation at every pair of consecutive radii. The proof uses no such assumption.

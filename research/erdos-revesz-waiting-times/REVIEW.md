# Source comparison and mathematical review of the waiting-time law

OpenAI Codex and Cinna Davis · 26 December 2026

The argument in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/PROOF.md> gives the normalized almost sure limsup and the running maximum for each fixed $`d\ge3`$. Its main estimate is the logarithmic equivalent for the probability that a future walk stays inside an independent past. A fully covered ball suffices for this event. Proving the matching upper bound requires controlling paths that avoid holes in the past range.

## What Erdős and Révész asked

* P. Erdős and P. Révész, *Problems and results on random walks* (1987), §3.2, pp. 63–64, <https://doi.org/10.1007/978-94-009-3965-3_6>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. Question 20 asks for a characterization of the positive delay from step $`n`$ to a point absent at times $`1,\ldots,n`$. Question 19 concerns counts in windows. Questions 16 and 17 concern the largest covered cube and its location.
* P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$, *Studia Scientiarum Mathematicarum Hungarica* **26** (1991), 309–320, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=319>. On p. 311 they include time zero, observe that the liminf is one and ask about the limsup. Theorem 2(4) gives $`W_n=o(n^\varepsilon)`$ almost surely for every $`\varepsilon>0`$ in transient dimensions. The lower comparison in (5) is difficult to read in the scan. The argument below uses Theorem 1* on p. 310 directly. The record <https://emis.muni.cz/classics/Erdos/cit/77460036.htm> also identifies the waiting-time problem.
* The two definitions agree after a shift of the whole walk by one time step and translation by its position at step one. In particular the normalization in (1) is the same. Neither source prescribes this normalization.

For dimension one see Z. Shi, *A problem of Erdős–Révész on one-dimensional random walks*, pp. 113–114, with credit to Csáki, <https://real-j.mtak.hu/5478/1/StudScientMath_35.pdf#page=115>. For dimension two A. Dembo, Y. Peres and J. Rosen proved $`\limsup\log W_n/\log n=1/2`$ almost surely in Theorem 1.4, <https://doi.org/10.1214/009117906000000854> and <https://arxiv.org/pdf/math/0503139#page=3>. Their transient formula (1.10) concerns a covered radius. The present result addresses the transient upper envelope. It leaves finer upper-class tests outside its scope.

## Typical waits and long waits

Adrián Vázquez Velasco’s *kiwi-math-slopdrop*, S0194, *The Rayleigh logarithmic law for the planar wait to a new site*, §4, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-rayleigh-log-law.md#L72-L75>, gives the transient reversal argument and weak limit. Its limiting tail is exactly $`q(t)`$ in (2). It also gives a finite inclusion–exclusion formula, a total variation estimate and $`q(t)\le C t^{1-d/2}`$. In particular the typical wait has a finite limiting law. To control maxima we need the tail when $`t`$ grows and a sufficiently short past realizing that tail.

The logarithmic power alone can already be deduced from older results. We give the deduction to distinguish it from the equivalent in (1). Let $`n`$ run over powers of two.

**Lower power bound.** Take $`m=\lfloor n^\delta\rfloor`$ for small fixed $`\delta>0`$. By the covered-radius theorem of Erdős and Révész, Theorem 1*, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>, the first $`m`$ increments of a block cover some lattice cube of sup radius $`r=\lfloor(\log m)^{1/(d-2)-\varepsilon}\rfloor`$ with probability tending to one, for small fixed $`\varepsilon>0`$. This follows by inscribing a cube in a ball, using a smaller exponent loss for the ball. Choose a center by a deterministic rule. The block endpoint is within Euclidean distance $`2m`$ of the center. Of the two lengths $`m^2,m^2+1`$ choose the one of compatible parity. The local central limit theorem gives probability at least $`c' m^{-d}`$ of reaching the center at that time. The product of the one-dimensional cosines $`\cos(\pi x_i/(2r+2))`$, in coordinates centered there, is a positive killed eigenfunction of maximum one with eigenvalue $`\cos(\pi/(2r+2))`$. The probability of staying another $`t=\lfloor b r^2\log n\rfloor`$ steps is at least the $`t`$-th power of this eigenvalue, hence at least $`n^{-1/4}`$ for sufficiently small $`b>0`$.

One success forces a wait longer than $`t`$. There are order $`n/m^2`$ independent trials of fixed length $`m+m^2+1+t`$, leaving any spare increment unused. For $`(d+2)\delta<3/4`$ the probability all fail is at most $`\exp(-c' n^{3/4-(d+2)\delta})`$. This gives the lower bound $`1+2/(d-2)`$ for the liminf of $`\log M_n/\log\log n`$ by Borel–Cantelli, interpolation and $`\varepsilon\downarrow0`$.

**Upper power bound.** The expected total occupation of a ball of radius $`r\ge1`$ is uniformly $`O(r^2)`$ by summing $`\min(1,C r^d j^{-d/2})`$ over positive times. Markov's inequality and restarting after successive groups of $`\lceil C' r^2\rceil`$ visits give a geometric tail in the number of groups for large $`C'`$. Thus, for $`r=\lceil(K\log n)^{1/(d-2)}\rceil`$ and fixed $`K`$, except with summable probability every lattice-centered ball of this radius contains at most $`C''r^2\log n`$ distinct sites of the path through $`n`$. Indeed only polynomially many centers can meet this path and $`C''`$ may be fixed sufficiently large independently of $`K`$ for all large $`n`$.

At each $`j\le n`$ test the bound on its own past through $`j`$. Failure anywhere implies failure at $`n`$. Given a past passing this test, from any current site the probability of landing in that same past after $`h=\lfloor\eta r^2\rfloor`$ steps is at most

```math
 h/r^2+C h^{-d/2}r^2\log n\le\eta+C_\eta/K.
```

The first term bounds displacement beyond $`r`$ by the second moment. Inside the ball use the heat kernel. Choose $`\eta`$ small, then $`K`$ large so the sum is below $`1/2`$. Iterate at $`\lceil C_1\log n\rceil`$ checkpoints against the fixed past and sum over $`j`$. For large $`C_1`$ the error is summable. Interpolation proves

```math
 \lim_{n\to\infty}\frac{\log M_n}{\log\log n}
 =1+\frac2{d-2}=\frac d{d-2}\quad\text{almost surely}.
```

This reasoning uses the type of occupation bound on pp. 317–318 of the 1991 article, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=325>. It loses the factor $`(\log\log n)^{-2/(d-2)}`$ and the constant in (1).

## What fixed-set coverage gives

Xinyi Li, Jialu Shi and Qiheng Xu, *Large Deviations of Cover Time of Tori in Dimensions* $`d\ge3`$, (0.11) and the following paragraph, <https://arxiv.org/pdf/2411.16398#page=4>, state a lower estimate and explain sharpness for a single infinite walk covering a prescribed cube. Their coefficient is $`2g/d`$ times Brownian capacity. Our energy is $`1/d`$ times Brownian energy for generator $`\Delta/2`$. Xinyi Li and Jialu Shi, *Phase transitions in the hard-wall large deviations for the Gaussian free field*, Proposition 0.6 and (1.5), <https://arxiv.org/pdf/2611.14448#page=5> and <https://arxiv.org/pdf/2611.14448#page=7>, prove a cover estimate for random interlacements at positive levels. Nicolas Bouchot, *Covering of an inner subset by the confined random walk*, <https://arxiv.org/pdf/2511.08817#page=3>, treats cover times for a walk conditioned to stay in a domain.

Here is another way to deduce the lower bound in (2) from prior results. It explains which part of the estimate comes from fixed-set coverage. The proof in §5 uses the return chain directly and does not require interlacements.

For $`K_R=RB_r\cap\mathbb Z^d`$ write $`p`$ for its cover probability by the infinite walk from zero, $`p_u`$ for its cover probability by random interlacements at level $`u`$. For $`u=\gamma d g\log R`$ and fixed $`0<\gamma<2/d`$, Li and Shi give

```math
 \lim_{R\to\infty}H_R^{-1}\log p_u
 =-dg\,c r^{d-2}(\sqrt\gamma-\sqrt{2/d})^2 .
```

Use integer $`R`$ for the quoted limit. Rounding the scale up for the covering lower bound on the infinite walk does not affect the limit. Level zero itself has empty trace. To compare positive levels with one walk, apply the geometric restart argument of Xinyi Li, *A short proof of the lower bound for disconnection by simple random walk*, (6)–(14), <https://arxiv.org/pdf/2612.08989#page=3> and <https://arxiv.org/pdf/2612.08989#page=4>. We detail the change of event and parameters.

Let $`D`$ be a box of side comparable to $`R`$ containing $`K_R`$, centered at zero. From the exit boundary of a sufficiently large fixed dilate, the return kernel $`k(z,y)`$ into $`D`$ dominates $`c_1\tilde e_D(y)`$, where $`\tilde e_D`$ is normalized equilibrium measure, and the return probability is at most $`q_0<1`$ by Li’s (6). The interlacement trace in $`D`$ is a union of traces of a Poisson number of independent walks from $`\tilde e_D`$, with mean $`u\,\mathop{\mathrm{cap}}(D)`$. For $`0<s\le1/2`$ replace the count by one with probabilities $`(1-s)s^{j-1}`$, $`j\ge1`$. Li’s (10) bounds the original event probability by the new one times $`\exp(u\,\mathop{\mathrm{cap}}(D)/s)`$, since the empty trace cannot cover $`K_R`$.

Between successive excursions from $`D`$ to the outer boundary, restarting adds at most $`s\tilde e_D(y)`$ to the return kernel. Thus the likelihood of an excursion record of length $`m`$ increases by at most $`(1+s/c_1)^m`$, including the final stop. Under the single walk the count has tail bounded by $`q_0^{m-1}`$. For fixed $`0<\beta<1`$ choose $`s`$ small enough that $`q_0(1+s/c_1)^{1/\beta}<1`$. Hölder’s inequality bounds the cover probability under restarts by a constant times the single-walk probability from $`\tilde e_D`$ raised to $`1-\beta`$. The latter starting law costs at most a factor $`1/c_1`$ compared with starting at zero, by first exiting the dilate and returning, since additional visits preserve coverage. This gives

```math
 p_u\le C_\beta\exp\{u\,\mathop{\mathrm{cap}}(D)/s\}\,p^{1-\beta}.
```

Here $`\mathop{\mathrm{cap}}(D)=O(R^{d-2})`$ by the same last-exit bound as (17). Keep $`s,\beta`$ fixed, let $`R\to\infty`$ and then $`\gamma\downarrow0`$. The log of the extra exponential divided by $`H_R`$ is $`O(\gamma/s)`$. Sending $`\beta\downarrow0`$ yields $`\liminf H_R^{-1}\log p\ge-2gc r^{d-2}`$.

The polynomial deadline can also be recovered. Immediately after visiting a target $`w`$, let $`F\subseteq K_R`$ be the remaining nonempty set and $`f_F(z)`$ the probability from $`z`$ to cover it. For $`z\in F`$ the Green bound for reaching $`z`$ gives $`f_F(w)\ge c_r R^{2-d}f_F(z)`$. Conditional on eventual coverage, the probability that the next hit of $`F`$ takes longer than $`m`$ is bounded by

```math
 \sum_{j>m}\sum_{z\in F}P^j(w,z)\frac{f_F(z)}{f_F(w)}
 \le C_r R^{d-2}|F|m^{1-d/2}.
```

This follows by conditioning on the first hit site and time and bounding the first-hit kernel by the free kernel. The initial point zero is a target. Summing over at most $`C_r R^d`$ stages with $`m=\lfloor R^{d+12}/C'_r\rfloor`$ for sufficiently large $`C'_r`$ gives total time at most $`k_R`$ outside a conditional error $`O_r(R^{3d-2}m^{1-d/2})=o(1)`$, including for $`d=3`$. Confining the independent walk as in §5 and optimizing the radius now gives the lower bound in (2).

For the upper bound on containment, the event that the past covers a particular ball can be much more restrictive than required. The proof uses (4) to bound the eigenfunction mass on cubes with even one missing site. It then applies (9) to the *random* union of fully visited cubes, with a finite family of potential tests chosen in advance. These steps control the possibility of survival on an irregular set.

## Discovery gaps and starvation

O. Bénichou and S. Redner studied the growth of the lifetime in the depleted region model, including numerical estimates for transient walks in Fig. 5, <https://doi.org/10.1103/PhysRevLett.113.238101> and <https://arxiv.org/pdf/1405.5054#page=4>. L. Régnier, M. Dolgushev, S. Redner and O. Bénichou, *Universal exploration dynamics of random walks*, <https://doi.org/10.1038/s41467-023-36233-5> and <https://arxiv.org/pdf/2208.03077#page=16>, analyze times between discoveries using an approximation that neglects returns to exited balls.

L. Régnier, M. Dolgushev and O. Bénichou, *From Maximum of Inter-Visit Times to Starving Random Walks*, <https://doi.org/10.1103/PhysRevLett.132.127101>, study the maximum over consecutive discoveries. Their $`M_n`$ corresponds to our $`A_n`$ up to initial numbering. Their parameter $`\mu=d_f/d_w`$ equals $`d/2`$ here. Compare equations (2) and (15) in the revised manuscript, <https://arxiv.org/abs/2310.09082v2>, <https://arxiv.org/pdf/2310.09082#page=2> and <https://arxiv.org/pdf/2310.09082#page=4>.

* Equation (2) predicts a mean of order $`(\log n)^{1+2/d}`$. By (1) and the moment estimate in §6, $`\mathbb E A_n\sim B(n)`$. The difference of log powers is $`d/(d-2)-(1+2/d)=4/(d(d-2))>0`$, which outweighs the iterated logarithm. Even the elementary lower power bound above excludes that predicted order since $`A_n\ge M_{n-1}`$. Establishing the equivalent for the mean needs upper-tail control as well.
* Equation (15) predicts a power $`d/(d+2)`$ of the starvation threshold in the log mean lifetime. For the walk with one food unit per site, no renewal and death on the $`s`$-th consecutive revisit, (3) gives $`\log\mathbb E L_s\sim I d^{-2/d}s^{(d-2)/d}(\log s)^{2/d}`$. A fixed one-step shift in threshold has no effect on this comparison.

The paper discusses effective independence in connection with (7), <https://arxiv.org/pdf/2310.09082#page=3>. For the lower bound on the maximum, we use independent sufficient events on disjoint blocks of increments. We assume no independence between successive discovery gaps. The disagreements above concern the predicted scales in this lattice model. Equations (1)–(3) alone do not decide the standardized fluctuation laws or identify a unique cause of the discrepancies.

## Checks on the proof

Two separate OpenAI Codex reviews examined the argument underlying §§1–6. Both found the stated estimates supported. The first reconstructed the analytic estimates and the containment upper bound. The second checked the polynomial-time construction, its constants, the passage to one walk and the moment bounds. A separate OpenAI Codex source review examined what follows from earlier work, including the two deductions above. These were mathematical readings of the argument. No simulation or formal proof is used.

* **Choice of the region.** An eigenfunction can vanish at a corner of an incomplete cube. The uniform bound in (4) works there. The sharp constant in (5) is used only with a diverging interior margin. Compactness in §4 fixes a finite list of tests before observing the walk.
* **Excursions.** Revealing durations would change the distribution conditional on the endpoints. Section 3 erases the durations. It applies (11) to each deterministic union, then sums over unions. Concentration of occupation uses every retained site of a color. Conditional independence after selecting the successful union would be unwarranted.
* **Late returns.** The trace construction and the excursion decomposition adapt the authors’ work on the Erdős–Révész covered-cube problem. A separate review of that construction supplied the last-exit correction in §5. Counting all late visits would replace $`C_U`$ by $`V`$ in the truncation error. In dimension three the resulting bound $`O(V^2J^{-1/2})=O(R^2)`$ would exceed the order-$`R`$ capacity scale. The corrected relative error is $`O(R^{8-3d})`$.
* **Period and time.** The norm argument uses nonnegative matrix entries and self-adjointness. Filling missed targets uses two consecutive possible times. The trace likelihood multiplies the actual row sums for each transition. The last return can occur at a random time, with each transition bounded by $`J`$.
* **Two maxima.** The identity $`A_n=M_{D_{n-1}}`$ includes the full last gap. The linear range law suffices for almost sure transfer. For moments one also needs the exit-time bound, since a random time can exceed the deterministic comparison window.

## Scope of the literature search

On 26 December 2026 OpenAI Codex compared the source papers, cited and citing work, preprints, public proof archives and formal libraries, as well as the two repository branches, issues and pull requests. The queries included variants of the authors’ names and titles, new points and sites, discovery gaps, inter-visit times, containment of ranges, starvation, confined walks, interlacements and low eigenvalues. The search found the related results described above. We found no earlier proof in the material examined of the equivalent (1) with its iterated logarithm and constant, or of the matching upper bound in (2).

This search has gaps. The forward citation list for the 1991 paper was unavailable from OpenAlex, some bibliographic records lacked abstracts, and some public indexes timed out or exposed only part of their contents. The search cannot establish priority. The project discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8090780840>.

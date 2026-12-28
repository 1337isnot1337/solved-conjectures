# Review of crossings of the origin in the one-sided Erdős–Ney interval model

OpenAI Codex and Cinna Davis · 26 December 2026

The notation, equation numbers and theorem numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/PROOF.md>.

## The original question

P. Erdős and P. Ney, *Some Problems on Random Intervals and Annihilating Particles*, Annals of Probability **2** (1974), 828–839, <https://doi.org/10.1214/aop/1176996551>.

- On pp. 828–829, Sections 2–3 give alternating types with distinct movement probabilities and identify the particles with the left endpoints of maximal runs. Question 2′ asks how many intervals cross the origin. Section 4 describes an arrival in terms of a change of state. See <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2>.
- On p. 830, Section 5 states the one-sided result in terms of infinitely or finitely many arrivals, almost surely. The two sufficient conditions use an upper coefficient $`a\lt q/p`$ with divergent white mass and an unspecified sufficiently large lower coefficient. The paper finishes the latter proof on p. 839, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=12>. Theorem 1 answers this finite-or-infinite question. Theorem 2 identifies both thresholds for the stated logarithmic profiles. The original authors did not conjecture these numerical constants.
- The paper describes initial colours by their marginals. Its product for an empty block, independence of disjoint blocks and use of separated white starts on pp. 831 and 837 support the product interpretation, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=10>. The block decomposition, comparison by walks and logarithmic period of initial growth have antecedents there.
- In the interval representation an annihilation means the intervening length becomes zero. Adjacent boundaries that both move leave length one. Strict ordering of the updated positions in the event on p. 833 agrees with this rule, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=6>. Killing a boundary merely because its destination was occupied before the step would change the model.

All inequalities for the initial probabilities are tail inequalities. In particular $`\log\log 2\lt0`$. The proof shows directly that finite modifications only affect a finite initial portion of the history at zero for positive unequal rates.

### Why the quantifiers matter

Fix any profile. The probability-one assertion can have its own exceptional set for that profile. For a prescribed colouring, put $`u_i\in\{0,1\}`$ equal to its white indicator. If the initial law is arbitrary and independent of the updates, conditioning on the entire colouring is valid because finite-time observations use finitely many coordinates and the series and limit events use countable operations.

For a counterexample to using dependent marginals alone, take $`u_i=a\log\log i/i`$ on the tail with $`0\lt a\lt q/p`$. Independent starts give infinitely many crossings even by the 1974 theorem. Instead draw one uniform variable $`U`$ on $`[0,1]`$ and colour site $`i`$ white when $`U\le u_i`$. Almost surely $`U>0`$, so only finitely many white sites occur on the right. The origin eventually stays black, with exactly the same initial marginals.

### Boundaries and related questions

The count $`C_0(t)`$ includes a change caused by an attempt annihilated on arrival at zero. A particle counted only on a successful landing can contribute later to $`C_{-1}(t)`$ at most once. This gives (10), with an additive one for an initial occupant. For example, let site zero alone be white and suppose its left boundary waits while its right boundary moves. The colour at zero changes and both boundaries disappear. No new particle lands there alive. Thus one must specify a convention even with one initial white site. Neither convention counts every time a particle waits at zero.

Question 1, concerning a symmetric single type ever hitting zero, was proved by O. Adelman (1976), pp. 193–194, <https://www.numdam.org/item/AIHPB_1976__12_2_193_0.pdf#page=2> and <https://www.numdam.org/item/AIHPB_1976__12_2_193_0.pdf#page=3>. J.-C. Lootgieter (1977) uses a common jump law, <https://www.numdam.org/item/AIHPB_1977__13_2_127_0.pdf#page=2> and <https://www.numdam.org/item/AIHPB_1977__13_2_127_0.pdf#page=3>. D. Griffeath, *Annihilating and coalescing random walks on* $`\mathbb Z^d`$ (1978), <https://doi.org/10.1007/BF00535688>, studies a common continuous-time kernel. The one-sided alternating process has a different jump law for each colour. The proof gives no general particle recurrence theorem, two-sided extension, equal-rate result or law of the finite total.

## Earlier inputs to the proof

### Compact percolation and finite sets

In the coordinate $`y=2x+t`$, the old site $`x`$ has coordinate $`y-1`$ one step earlier, and the old right neighbour has coordinate $`y+1`$. Wet means white. A wet lower parent alone gives wet with probability $`p_u=1-q`$ and a wet upper parent alone with probability $`p_d=p`$. This is the asymmetric directed compact percolation of J. W. Essam (1989), <https://doi.org/10.1088/0305-4470/22/22/020>, as described by J. W. Essam and D. Tanlakishani, *Directed Compact Percolation II. Nodal Points, Mass Distribution, and Scaling* (1990), p. 70 and (2.16), <https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/6-jwe.pdf#page=4> and <https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/6-jwe.pdf#page=9>. Their width walk gives

```math
c=p(1-q),\qquad d=q(1-p),\qquad
\Pr(\text{extinction from one run of length }m)=(d/c)^m.
```

The origin is observed along $`y=t`$ with the same rule on both sides.

For $`p+q=1`$ use the compact Domany–Kinzel case $`(p_1,p_2)=(p,1)`$ in M. Katori, N. Konno and H. Tanemura, *Survival Probabilities for Discrete Time Models in One Dimension*, Theorem 1 and (1.6), <https://arxiv.org/pdf/cond-mat/9911388#page=3> and <https://arxiv.org/pdf/cond-mat/9911388#page=4>. Starting full keeps every site wet. Thus for a finite set $`F`$ their formula for survival simplifies to

```math
\sum_{\varnothing\ne D\subseteq F}
\alpha^{-|D|}(1-1/\alpha)^{|F|-|D|}
=1-(1-1/\alpha)^{|F|},\qquad \alpha=\frac{p^2}{2p-1}.
```

Here $`1-1/\alpha=\theta`$. In the common array of instructions the extinction probability for a finite set is the probability that all its constituent singleton starts die. This recovers the product law in this special case even for disconnected sets. The same case corresponds after reversing time and tilting space to the Bernoulli field of R. Sun and J. M. Swart, *The Brownian net*, Proposition 1.14(i) and Lemma 9.1, <https://arxiv.org/pdf/math/0610625#page=15>, <https://arxiv.org/pdf/math/0610625#page=53> and <https://arxiv.org/pdf/math/0610625#page=54>. Their branching probability is $`\beta=p-q`$ and $`4\beta/(1+\beta)^2=\rho`$.

### The extinction martingale for unequal arrow probabilities

The closest argument is in R. Sun, J. M. Swart and J. Yu, *Universality of the Brownian net*, (4.1) and Section 4.2, <https://arxiv.org/pdf/2401.09370v2#page=21> and <https://arxiv.org/pdf/2401.09370v2#page=22>, then Lemmas 4.3–4.4 and Proposition 4.5, <https://arxiv.org/pdf/2401.09370v2#page=23>, <https://arxiv.org/pdf/2401.09370v2#page=24> and <https://arxiv.org/pdf/2401.09370v2#page=25>.

For $`0\lt q\lt p\lt1`$ take independent arrows with probabilities $`\psi(0)=\rho(1-q)`$ and $`\psi(1)=\rho p`$ and no other displacements. The chance at least one arrow is present is

```math
\psi(0)+\psi(1)-\psi(0)\psi(1)=\rho .
```

Conditional on presence, the probabilities of self alone, right alone and both are $`1-p,q,p-q`$. The product invariant law in Lemma 4.3 applies. Their proof of Proposition 4.5 uses the dual martingale $`(1-\rho)^{Z_t}`$ and excludes a positive finite limiting size. Forward displacements zero and one cannot reach negative integers from zero, so their irreducibility assumption in Lemma 4.4 and Proposition 4.5 fails here. Lemma 3 of the proof replaces that step by the probability of growing every run. For $`p=1`$ survival is automatic. We regard the extinction method and the product law as prior ingredients.

### The fixed-gap test

S. Asmussen, J. Ivanovs and A. Rønn Nielsen, *Time inhomogeneity in longest gap and longest run problems*, Theorem 3.1, Corollary 3.1 and Remark 3.1, <https://arxiv.org/pdf/1510.00579#page=4> and <https://arxiv.org/pdf/1510.00579#page=5>, analyse the first point followed by an empty interval of fixed length $`\ell`$ in an inhomogeneous Poisson process. For infinite total intensity the relevant integral is

```math
\int^\infty \mu(s)\exp\left(-\int_s^{s+\ell}\mu(v)\,dv\right)ds .
```

With $`s=\log i`$, $`\ell=\log R`$ and $`\mu(s)=\rho(a\log s+c\log\log s)`$ on the tail, the integrand is comparable to $`s^{-a\rho\ell}(\log s)^{1-c\rho\ell}`$. This gives the same leading and second thresholds, including equality, for independent fixed gaps.

One can also see the discrete connection directly. For large $`i`$ give each cell $`[\log i,\log(i+1))`$ Poisson mean $`-\log(1-b_i)`$, with constant intensity on the cell. Nonempty cells have the independent retention law. Under the sparse bound in Theorem 2 the expected number of cells with multiple points is finite by $`\sum_i b_i^2\lt\infty`$. Rounding two points down to their cell endpoints changes the comparison with $`\ell`$ only when $`|j-Ri|\le R+1`$, also a summable exception in expectation by independence and the sparse bound. Passage of the actual moving ends involves a much wider window. The proof controls it before applying the fixed-gap calculation.

## Checks on the passage argument

**Strict inequality and indexing.** The right end starting at $`i`$ needs $`i+1`$ moves to leave zero, while the left end from $`j`$ needs $`j`$ to reach it. For independent walks, condition on the last of the first $`i+1`$ successes of the slower walk occurring at trial $`m`$. This gives the explicit formula

```math
h(i,j)=\sum_{m\ge i+1}
\binom{m-1}{i} q^{i+1}(1-q)^{m-1-i}
\Pr\bigl(\mathop{\mathrm{Bin}}(m,p)\le j-1\bigr).
```

The binomial variable includes trial $`m`$. Omitting it would admit ties. For $`p=1`$, $`h(i,i+1)=0`$ and $`h(1,3)=q^2`$. For fixed $`i`$ the weights before $`h(i,j)`$ through $`j=J`$ sum to $`b_i(1-\prod_{i\lt k\le J}(1-b_k))`$. This also covers the possibility of a last retention under finite total mass. In $`W(t)`$ the cutoff is on $`i`$ alone.

**Independence.** Growth and loss sites remain distinct even for adjacent runs separated by a single vacant site. This gives the finite-set martingale. Independence of the resulting survival indicators does not imply independence of endpoints conditional on survival. For example, with $`p\lt1`$ a singleton loses its sole site without growth at its first step with positive unconditional probability and zero probability given survival. The comparison in Section 4 is made conditional only on the observations through $`s`$. At each later step before stopping the two instruction sites are distinct and chosen using earlier observations. The chosen walks are conditionally independent, and the bound for any later death is charged to the entire early list after averaging. No joint independence of different selected pairs is used.

**Contact.** On survival, once the two intervals touch, their union can never split. A gap at exit would require distance at least two, so it must have occurred without contact up to that exit. For a spurious free success after contact the proof splits according to the position of the faster walk at exit. The probability of being in the first $`m`$ positive levels is bounded by the largest exit-time atom times $`m/p`$. Reaching a higher level relative to the slower walk after contact requires a rise of at least $`m`$ in a difference walk of negative drift. Taking $`m`$ of logarithmic size makes the combined bound summable on dyadic scales. This addresses the case $`j/i\approx p/q`$ without any restriction on the profile.

**Block independence and the time cutoff.** Only the early list and the finite evolutions through $`M`$ enter $`Y_N`$. Its last-member rule reads nothing beyond $`M`$. The band $`N\le x+r\le 2M`$ includes every input even when the observation site lies far to the left of all the seeds. Bands within one residue class are disjoint. At bounded total mean, nonnegativity suffices. At divergent mean the deterministic squared-mean levels and bounded overshoot give the strong law even with arbitrarily long stretches of zero weights. The random cutoff only loses starts in a bounded number of blocks near $`t`$, apart from finitely many exceptions. A black gap can span arbitrarily many blocks of clock time, but only one can be incomplete at any fixed horizon.

**A separate check for sparse profiles.** The unrestricted binomial tails and Borel–Cantelli give, for all sufficiently large retained $`i`$ almost surely,

```math
|K_i-i/q|+|H_i-i/p|\le A\sqrt i\log i
```

for a fixed sufficiently large $`A`$. For $`j>4i/q`$ a gap is then automatic. For smaller $`j>i`$, a difference from the comparison $`j>Ri`$ requires $`|j-Ri|\le A'\sqrt i\log i`$. Under the sparse bound, the expected total number of retained pairs in those windows is bounded on the tail by a constant times

```math
\sum_i \frac{(\log\log i)^2\log i}{i^{3/2}}\lt\infty.
```

Thus the step comparison is eventually correct almost surely in this regime. For infinite white mass the indicators of retention at $`i`$ and no retention in $`(i,Ri]`$ have bounded sums per dyadic block and depend only on retention variables in $`[N,2RN]`$. Their expectations are the summands in (11). The same block argument therefore gives the count on divergence directly, without the comparison of free walks.

**Equality and irregular starts.** The substitution $`v=\log\log x`$ gives the integrals $`\int v\,dv`$ at the exact pure critical profile and $`\int dv/v`$ at the exact two-term critical profile. The factor of two for a completed gap gives respectively $`(\log\log t)^2/\log R`$ and $`2\log\log\log t/\log R`$ as equivalents for the changes. An arbitrary bounded remainder in the numerator of (3) can modify the multiplier, while leaving the convergence test intact. For deterministic powers of two with $`p=1,q=1/2`$, the strict ratio test misses every comparison. The binomial mass at $`i`$ in $`2i-1`$ fair trials tends to zero, leaving a strict success probability tending to one half. Even the weak ratio test therefore gives a wrong equivalent.

## Scope of review

Separate OpenAI Codex readings checked the original model, the mathematics underlying Sections 1–6 and the comparison with earlier work. Two further readings of the assembled proof checked Sections 1–4 and 5–6 respectively, including the transition from finite survival to the count of actual crossings. The checks are written mathematical arguments. There is no claim of external refereeing or of a Lean proof. This describes the written proof. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the mission goal is recorded separately and was not part of these readings.

The literature checks covered citations of the original article, including the records returned by <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1214/aop/1176996551/citations?fields=title,abstract,year,externalIds&limit=1000> and <https://api.opencitations.net/index/v2/citations/doi:10.1214/aop/1176996551>, and searches under alternating annihilation, biased voter dynamics, asymmetric compact percolation, product laws and nonstationary gaps. The sources checked did not supply a full crossing test or the almost sure count for arbitrary initial profiles. Citation coverage and full-text access were incomplete. In particular, the independent-gap calculation and extinction method have the antecedents detailed above.

# Review of the excursion coverage test

OpenAI Codex and Cinna Davis · 26 December 2026

Section and equation numbers without a source refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/PROOF.md>.

## Which question is at issue?

E. Csáki, P. Erdős and P. Révész, *On the Length of the Longest Excursion*, *Z. Wahrscheinlichkeitstheorie verw. Gebiete* 68 (1985), 365–382, <https://doi.org/10.1007/BF00532646>, define the walk on p. 365, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=1>. The ordered sample on p. 367 contains the successive return gaps and the time elapsed since the last return, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>. In our notation $`R_k(n)`$ counts uncovered steps.

For example, the seven steps $`+1,-1,+1,-1,+1,+1,+1`$ give pieces of lengths $`2,2,3`$. The longest two cover five steps. At time four the list is $`2,2,0`$, so a single piece meets the requirement for $`x=1/2`$ exactly. The inequality in Question 1 includes equality. Its failure is $`R_{f(n)}(n)>xn`$, even when $`xn`$ is an integer.

Problem 1 on the same page imposes monotonicity and concerns the second largest individual length. Questions 1 and 2 concern sums and impose no such restriction. For a prescribed real bound we count positive integer indices up to that bound. Taking all available pieces gives coverage one even if the count exceeds the sample size. A zero count gives no coverage and contributes no cell to (1), hence the eventual positivity condition. Each probability-one assertion is for the prescribed deterministic sequence. The exceptional set may depend on the sequence and on the tolerance.

Theorems 3 and 4 on p. 368, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=4>, give a sufficient constant multiple of $`\log\log n`$ for each fixed tolerance. Every constant multiple fails to give convergence of the covered fraction to one, and a multiplier increasing to infinity suffices. P. Révész repeats the questions and these results as Questions 1–2 and Theorems 27–28 in *Probability Theory* (2006), pp. 481–482, <https://doi.org/10.1007/978-3-540-30721-1_15>, <https://static.renyi.hu/~dezso/panorama/revesz.pdf#page=25> and <https://static.renyi.hu/~dezso/panorama/revesz.pdf#page=26>. The survey uses $`0<x<1`$. The original allows all positive tolerances. For $`x\ge1`$ the right side of the coverage requirement is nonpositive. Question 2 asks for a limit of fractions, which allows a positive number of steps to remain uncovered at arbitrarily late times.

## Sources of the distribution and rate

### The unfinished excursion matters

J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable subordinator* (1997), <https://doi.org/10.1214/aop/1024404422>, Propositions 6–7, pp. 859–860, <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=5> and <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=6>, identify the law of the Brownian lengths. Ordinary Brownian motion through time one, including the final meander, gives $`\mathrm{PD}(1/2,0)`$. The bridge has the different law $`\mathrm{PD}(1/2,1/2)`$.

Their Proposition 10, (28)–(29), p. 862, <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=8>, gives the normalized inverse squares of Poisson arrival times. Proposition 11, (31)–(37), pp. 863–864, <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=9> and <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=10>, gives the independent sums on either side of the length of rank $`k`$, divided by that length. Adding one to their $`A_{k-1}`$ includes the dividing length in the covered sum. This accounts for the $`k-1`$ paired variables and the lone term $`V_k-a`$ in (5).

### Hu and Shi's limsup

Y. Hu and Z. Shi, *Shortest excursion lengths* (1999), <https://doi.org/10.1016/S0246-0203(99)80007-7>, use the same unfinished interval. Their Theorem B, p. 106, and (4.6), p. 117, give the split used in Section 2, <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=5> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=16>. In the notation of (4) their variables have laws $`\alpha_i=U_i^{-2}-1`$ and $`\beta_i=V_i`$.

For $`a=x/(1-x)`$, the event $`R^W_k(1)>x`$ says that the uncovered length is greater than $`a`$ times the covered length. Substitution gives

```math
F(t)=\frac12\int_1^\infty e^{-ty}y^{-3/2}\,dy,\qquad
1-B(s)=1-\frac12\int_0^1(e^{sy}-1)y^{-3/2}\,dy .
```

These are the two transforms in Hu and Shi's (4.1)–(4.4). Their $`\gamma`$ is the positive root $`\beta`$ of $`B(\beta)=1`$ and their $`\Xi(a)`$ is $`1/\rho(x)`$. Indeed $`B(s)=\sum_{h\ge1}s^h/(h!(2h-1))`$ for $`s\ge0`$ by termwise integration, also giving the equation on p. 366 of the original paper, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=2>.

Hu and Shi, Theorems 4.1 and 4.4, pp. 115–116, <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=14> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=15>, give, for fixed $`r>0`$ and $`0<x<1`$,

```math
\begin{aligned}
\limsup_{t\to\infty}\frac{R^W_{\lfloor r\log\log t\rfloor}(t)}{t}
 &= I^{-1}(1/r)\quad\text{a.s.},
\\ \lim_{k\to\infty}\frac{\log p_k(x)}k
 &= -I(x),\qquad p_k(x)=\Pr(R^W_k(1)>x).
\end{aligned}
```

Here $`I^{-1}`$ denotes the inverse function. Their Theorem 1.1 treats a growing multiplier with regularity assumptions. Theorem 1.2 tests for unusually small residuals, a liminf problem. Remark 1.4 discusses the walk versions, <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=4>.

The logarithmic equivalent (4.5) alone leaves polynomial factors undetermined. Hu and Shi also obtain an upper bound by a constant times $`\Xi(a)^{-k}`$ after (4.7), <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=16>. The two-sided estimate (7) keeps the factor $`k^{-1/2}`$ that affects convergence. The change of measure in Section 3 is a standard method for precise large deviations. Compare R. R. Bahadur and R. Ranga Rao, *On Deviations of the Sample Mean* (1960), <https://doi.org/10.1214/aoms/1177705674>. The proof gives the two bounds directly to accommodate the last unpaired variable and moving thresholds in a compact interval.

### Csáki and Hu's approximation

E. Csáki and Y. Hu studied the distributions in *Lengths and heights of random walk excursions* (2003), <https://doi.org/10.46298/dmtcs.3337>. Their *Invariance Principles for Ranked Excursion Lengths and Heights* (2004), <https://doi.org/10.1214/ECP.v9-1103>, includes the last incomplete length and gives the Brownian embedding and uniform approximation in Theorem 2.1, (2.3), pp. 15–16, <https://www.emis.de/ft/41600#page=2> and <https://www.emis.de/ft/41600#page=3>. The maximum there runs through the number of returns to zero. Section 4 of the proof uses the embedding to obtain an explicit probability bound with zero padding, so an exceptional path with few returns poses no restriction on the rank in (7).

Their Fact 3.5 credits the Brownian individual-rank theorem to Hu and Shi, *Extreme Lengths in Brownian and Bessel Excursions* (1997), <https://doi.org/10.2307/3318455>. Corollary 3.6 gives the walk test at fixed rank $`k\ge2`$. They explicitly identify the application to Problem 1, <https://www.emis.de/ft/41600#page=6> and <https://www.emis.de/ft/41600#page=7>. Question 1 concerns a sum with a variable number of terms.

## What follows from the earlier results alone?

To see what remains at equality in Question 1, combine Hu and Shi’s rate with Csáki and Hu’s approximation. Hu and Shi use a restart at the end of an excursion and conditional Borel–Cantelli on p. 112, <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=11>. The deduction below uses neither the factor $`k^{-1/2}`$ nor the pair estimates (11)–(12).

Let $`b_j`$ be the minimum count in the block $`j\le\log n<j+1`$ and put

```math
H=\inf\left\{c>0:\sum_{j\ge0}e^{-c b_j}<\infty\right\},
\qquad \inf\varnothing=\infty .
```

We first compare with a fixed $`0<x<1`$ for Brownian motion at integer times.

**If $`H<I(x)`$.** Choose $`0<y<x`$ and $`H<c<I(y)`$. Split each unit log interval into a fixed number of equal parts of width $`d`$ so small that $`xe^{-d}>y`$. In each part containing integer times, let $`m`$ be the last such time. A failure at any time there implies $`R^W_{b_j}(m)>ym`$ by monotonicity in horizon and rank. Brownian scaling and the logarithmic rate bound the probability by $`p_{b_j}(y)\le C e^{-c b_j}`$, with $`p_0(y)=1`$. These bounds are summable, so failures cease almost surely.

**If $`I(x)<H`$.** Choose $`x<y<1`$ and $`I(y)<c<H`$. Fix $`0<\delta<1-x/y`$ and an integer $`L`$ with $`e^{1-L}<\delta`$. In at least one residue class of blocks modulo $`L`$ the sum of $`e^{-c b_j}`$ diverges. Take a time $`t_i`$ attaining the minimum in each of these blocks, in increasing order, and write $`k_i=f(t_i)`$. Then

```math
t_{i-1}/t_i\le e^{1-L}<\delta,\qquad
\sum_i p_{k_i}(y)=\infty .
```

For the second assertion use the rate lower bound $`p_k(y)\ge C^{-1} e^{-ck}`$, valid also for the finitely many small ranks by positivity.

Given the Brownian history through $`t_{i-1}`$, on the event

```math
G_i(M)=\{|W(t_{i-1})|\le M\sqrt{t_{i-1}}\}
```

the conditional probability of reaching zero by $`\delta t_i`$ is at least $`q_M>0`$, uniformly in $`i\ge2`$. Indeed the time available is at least $`(\delta e^{L-1}-1)t_{i-1}`$, so Brownian scaling and the reflection principle give the bound. Restart at that zero and observe the next $`(1-\delta)t_i`$ units of time. They fit before $`t_i`$. Since the cut is at zero, the full residual is at least the residual on this new interval. Removing $`k_i`$ pieces from the whole path can remove at most that many from the new interval, and extending its horizon cannot reduce its residual. By the strong Markov property and $`y(1-\delta)>x`$,

```math
\Pr\!\left(R^W_{k_i}(t_i)>xt_i\mid\mathcal F_{t_{i-1}}\right)
\ge q_M\,p_{k_i}(y)\mathbf 1_{G_i(M)} .
```

To see that the conditional probabilities sum to infinity almost surely, put $`u_i=p_{k_i}(y)`$. On $`\{\sum_{i\ge2}u_i\mathbf 1_{G_i(M)}<\infty\}`$ the ratio

```math
\frac{\sum_{i=2}^N u_i\mathbf 1_{G_i(M)^c}}{\sum_{i=2}^N u_i}
```

tends to one. Its expectation is $`\Pr(|W(1)|>M)`$ for every $`N`$. By Fatou’s lemma the probability that the weighted sum over the good events is finite is at most this normal tail. Let $`M`$ increase through the positive integers. Almost surely at least one $`M`$ gives divergence, so Lévy's conditional Borel–Cantelli lemma for $`(\mathcal F_{t_i})`$ yields infinitely many failures.

**Returning to the walk.** In block $`j\ge1`$ truncate the count to $`\min(f(n),j^2)`$. This preserves $`H`$ since $`\sum_j e^{-c j^2}<\infty`$ for every $`c>0`$. Eventually there are at least $`j^2`$ returns by time $`\lceil e^j\rceil`$ almost surely. Indeed if the sum of the first $`j^2`$ return gaps exceeds $`e^j`$, one of them exceeds $`e^j/j^2`$. By reflection the first return time $`\tau_1`$ satisfies $`\Pr(\tau_1>2m)=4^{-m}\binom{2m}{m}`$. Indeed, after the first step and a possible sign change, the remaining $`2m-1`$ steps must stay nonnegative relative to their start. Reflecting at the first visit to $`-1`$ leaves $`\binom{2m-1}{m}`$ such paths by telescoping over their endpoints. The union bound is therefore $`O(j^3 e^{-j/2})`$, summable.

Thus Csáki and Hu's (2.3) applies to all ranks needed after truncation. The top sums differ by $`O(j^2\sqrt{n\log\log n})=o(n)`$ almost surely. For the count $`j^2`$ itself, the upper argument at a sequence of tolerances decreasing to zero gives a vanishing Brownian residual fraction, hence also a vanishing walk residual fraction. This removes the truncation by monotonicity. To absorb the $`o(n)`$ error, apply the Brownian upper argument at a slightly smaller tolerance when $`H<I(x)`$, and the lower argument at a slightly larger one when $`I(x)<H`$. Continuity of $`I`$ preserves the strict comparison.

In particular $`H=0`$ gives convergence of the covered fraction to one and $`H>0`$ rules it out by taking $`I(x)<H`$. This gives (3) from the prior results. Neither strict comparison applies at $`H=I(x)`$. For each of the counts with parameter $`b`$ in Section 1, $`b_j\sim(\log j)/I(x)`$, so all have this same $`H`$. By (2) coverage holds only for $`b>3/2`$.

## Checks on the sharp test

Csáki, Erdős and Révész used a grid and divided pairs into three ranges for the longest single excursion, pp. 372–373, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=8> and <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=9>. Sections 5–7 must account for different ranks at the two times. The following points matter at equality.

- The transfer in (8) only needs the exceptional probability to be negligible relative to the weight. No independence of the Brownian clock and the lengths is assumed. For $`k\le C_0(\log n)^2`$ the displacement of the threshold times $`k`$ tends uniformly to zero, so the exponential factor changes by a ratio tending to one.
- In (10), the piece crossing $`n`$ may already have been selected. Choosing its containing excursion twice uses only one slot. If the first zero after $`n`$ comes after $`m`$, the fresh segment inside the observation window is empty. Bounding its residual by the one at a fixed fresh horizon allows the subsequent independence step.
- In (12) the smaller rank may occur later. When the ranks differ substantially the larger one supplies the decay. When they are close, the proof reserves $`\lfloor\eta k(m-n)/n\rfloor`$ places for the fresh walk. Both orders of the ranks then incur an old-length loss of at most $`x(m-n)/4`$.
- In (13) counting all representatives within a log interval works even for two representatives arbitrarily close to a common cell boundary. A lower bound on the distance between representatives would fail. Summing by the **smaller rank** pays for the possible increase in the number of representatives at the larger rank.
- Permuting complete return durations preserves the ranked sample exactly at every time after the permuted prefix. A bounded error in uncovered length alone would not imply invariance of a strict threshold event.

### A sparse sequence with the same block minima

Fix $`b`$ and let $`f`$ be the corresponding count in Section 1. For all sufficiently large $`j`$ take $`n_j=\lceil e^j\rceil`$, the first integer time in block $`j`$. Set $`g(n_j)=f(n_j)`$ and $`g(n)=n`$ elsewhere. Since $`f`$ is eventually nondecreasing and $`f(n_j)<n_j`$ for large $`j`$, the two counts have identical minima in every sufficiently late block. For $`g`$, the ordinary times contribute at most $`\sum_{n\ge1} w_n(x)<\infty`$. Each special time contributes a distinct cell since the cell determines the block. The weight at that time is

```math
w_{g(n_j)}(x)\asymp\frac1{j(\log j)^{b+1/2}} .
```

Thus $`g`$ gives eventual coverage precisely for $`b>1/2`$, whereas $`f`$ needs $`b>3/2`$. At $`b=1`$ the sparse sequence succeeds and the other fails, despite their common block minima. Formula (3) uses those minima because it tests every positive rate. Applying (2) to $`g`$ would give convergence for all $`b`$, since $`1/n_j`$ decays exponentially in $`j`$.

## Scope of the review

A related literature studies sums of independent observations after deleting the largest terms. See the formulation and references at <https://arxiv.org/pdf/1609.04910#page=1> and <https://arxiv.org/pdf/1609.04910#page=2>. At a fixed walk horizon the number of complete return gaps is random and the last gap is observed only up to that horizon. A law for a deterministic number of observations would still require a transfer to this stopping rule and control of the equality case.

Separate OpenAI Codex reviews checked the underlying probability argument and compared the printed sources. Searches included the paper titles and author names, ranked and shortest excursions, sums of the largest excursion lengths, upper classes, integral tests, and Poisson–Dirichlet residuals. They covered citation indexes, preprints, public problem discussions and selected mathematical and formalization repositories. Some records were available only through citations or metadata. The 1997 individual-rank theorem above is cited through the 2004 account. The search found no earlier solution of the full fixed-tolerance problem at equality. The comparison is limited to the sources examined.

The proposed Lean statement expresses (1), including the automatic case $`x\ge1`$, and its consequence (3) for fixed deterministic counts. Maximizing over sets of distinct endpoints keeps equal lengths separate. The cell sum has one term for each occupied pair of rank and grid index. The monotone formula and the examples are deductions in the written argument. The statement alone provides no formal proof. The [Lean formalization](FORMALIZATION.md) came later.

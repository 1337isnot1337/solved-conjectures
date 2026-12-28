# Review of the longest head-run multiplicity test

OpenAI Codex and Cinna Davis · 26 December 2026

Section and equation numbers without a source refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/PROOF.md>.

## Which ranks have to agree?

P. Erdős and P. Révész, *Problems and results on random walks*, in *Mathematical Statistics and Probability Theory*, Vol. B (1987), pp. 59–65, <https://doi.org/10.1007/978-94-009-3965-3_6>, give the fair independent model on p. 59, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>. Section 2.2 on p. 61, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3>, uses the first $`n`$ tosses and allows a head window to end at $`n`$. A window of maximum positive length is a maximal head block of the observed word. Any extension within that word would contradict maximality.

Question 8 considers the difference of the top two lengths and explicitly allows them to agree. Thus the ranked list includes repetitions. Question 9 requires equality through rank $`k_n`$ and imposes no inequality at the next rank. For example, three longest runs satisfy the requirement at rank two. Once there is a head, padding missing ranks by zero gives precisely $`M_n\ge k_n`$. The initial word without a head lasts only finitely long almost surely.

Question 9 asks for equality infinitely often with probability one. We take $`k_n`$ to be prescribed in advance. A pathwise choice of the largest tied rank at a single date would simply give $`M_n`$. Under the deterministic interpretation there is no greatest sequence, even allowing comparisons only from some date on. Section 1 gives a strict enlargement on infinitely many dates of any successful threshold sequence. Theorem 1 describes the whole class. Each probability statement fixes its own sequence, or in Theorems 2 and 3 its own family of sets.

## Earlier results

### Móri on multiplicity and on longest lengths

T. F. Móri, *On the multiplicity of the sample maximum and the longest head run*, *Periodica Mathematica Hungarica* 41 (2000), 195–212, <https://doi.org/10.1023/A:1010376707889>, defines the multiplicity by counting longest windows, <https://mori.web.elte.hu/cikkek/csakileg.pdf#page=1>. This agrees with the count above after the first head. His introduction refers to Problem 11 of the 1987 paper and mentions almost-sure limsup behavior, <https://mori.web.elte.hu/cikkek/csakileg.pdf#page=2>. We use the numbering in the original scan, where the displayed equalities are in Question 9.

Theorem 4.1 gives an oscillating marginal approximation, <https://mori.web.elte.hu/cikkek/csakileg.pdf#page=12>. Theorem 4.2, <https://mori.web.elte.hu/cikkek/csakileg.pdf#page=13>, gives for independent tosses with head probability $`p`$, $`q=1-p`$ and each fixed integer $`m\ge1`$, almost surely

```math
\lim_{t\to\infty}\frac{1}{\log t}
\sum_{n\le t}\frac{\mathbf{1}_{\{M_n=m\}}}{n}
=\frac{q^m}{m\log(1/p)}.
```

The pure head run is the case $`d=0`$ in §5.1, <https://mori.web.elte.hu/cikkek/csakileg.pdf#page=14>. Theorem 6.2 also treats the joint law of multiplicities and gaps, <https://mori.web.elte.hu/cikkek/csakileg.pdf#page=16>.

In particular every fixed positive multiplicity already occurs infinitely often almost surely. On the schedules in Section 8 the sum of $`1/n_j`$ is finite. Changing every observation on such a schedule leaves the displayed limit unchanged. A fixed-count limit of this form cannot distinguish the two schedules.

Móri also gave tests without monotonicity in *On long runs of heads and tails II*, *Periodica Mathematica Hungarica* 28 (1994), 79–87, <https://doi.org/10.1007/BF01876373>. Theorem 1, <https://mori.web.elte.hu/cikkek/Long_runs_2.pdf#page=3>, concerns the difference between the longest head and tail runs, the statistic in Question 7. Theorem 2, <https://mori.web.elte.hu/cikkek/Long_runs_2.pdf#page=7>, concerns the longest head-run length itself. Words with the same longest length can have very different numbers of ties.

### Kiwi S0804 on the full monotone case

Kiwi's *Record extremes of longest-run gaps and multiplicities*, in the earlier manuscript <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/efefa90a8bf3f97a9577299e45846f39e7c417e3/research/major-open-problems-2026-12-16/probability/erdos-revesz-head-run-gap-multiplicity-record-extremes.md#L5-L37> and S0804 <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/95751ea555f398bb035b11d60bb44df673457b4f/results/analysis-probability-and-optimization/s0804-erdos-revesz-longest-run-gap-multiplicity/PROOF.md#L5-L37>, gives the exact multiplicity test for every nondecreasing real threshold $`f(n)\ge1`$. For independent biased coins and the two-state chains of Section 2, the criterion for infinitely many crossings almost surely is

```math
\sum_{n\ge2}\frac{q^{f(n)}}{n}=\infty,
\qquad q=1-\Pr(H\mid H).
```

This includes the ordinary all-date limsup $`\limsup_n M_n/\log\log n=1/\log(1/q)`$ and the boundary for iterated logarithmic corrections. Kiwi also gives the running-extreme and marked Poisson peak laws and identifies the last tie when a longer record first reaches the previous maximum. Section 7 recovers the monotone result by summing over the initial segments on which each count is allowed.

In the passage from record index to date, S0804 bounds dates between two exponential functions of the index and compares thresholds at their endpoints, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/95751ea555f398bb035b11d60bb44df673457b4f/results/analysis-probability-and-optimization/s0804-erdos-revesz-longest-run-gap-multiplicity/PROOF.md#L65-L77>. A threshold low only at isolated dates can be arbitrarily high at both endpoints of such a range. A record peak somewhere inside it need never be observed at the prescribed date.

For example, take the fair coin, put $`m_j=\lceil\log_2 j\rceil`$ and set the threshold equal to $`m_j`$ at $`n_j=r m_j2^{j+1}`$ and $`n+1`$ elsewhere. For either $`r=1`$ or $`3/2`$, the series $`\sum_n 2^{-k_n}/n`$ converges by geometric comparison. Section 8 gives infinitely many successes at the first schedule and only finitely many at the second. The monotonicity restriction in S0804 is essential to using that series unchanged.

### Poisson approximation for long runs

Counting starts of long head runs by Poisson approximation is classical. See R. Arratia, L. Goldstein and L. Gordon, *Two moments suffice for Poisson approximations: the Chen–Stein method*, *Annals of Probability* 17 (1989), 9–25, Example 3, <https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf#page=8>. Section 3 needs a simultaneous construction for many lengths, retaining the start positions and full lengths even across the ends of observation intervals. It proves the required coupling directly.

## Checks on the argument

### One observation, one count and one successful length

Equation (2) counts a distinct multiplicity once at a given level in the continuous model. For an independent check of the subtraction, fix $`h,i`$, take $`n\in B_{h,i}`$, put $`b=b_{h,i}(n)`$ and condition on the $`i`$th arrival time $`s`$. The first eligible date at or after that arrival is $`n`$ precisely for $`v_h b<s\le v_h n`$. The next arrival must come after $`v_h n`$. Requiring the first $`i`$ marks to equal $`h`$ gives

```math
q^i\int_{v_h b}^{v_h n}
\frac{s^{i-1}e^{-s}}{(i-1)!}\,e^{-(v_h n-s)}\,ds
=\frac{q^i}{i!}e^{-v_h n}\big[(v_h n)^i-(v_h b)^i\big].
```

This works unchanged for the first date, for a singleton set and for a dense grid. Summing raw probabilities of the observed state at every date would repeatedly count a long interval with unchanged multiplicity.

There are three quantities at a fixed length. $`W_h`$ is an expected number of counts. $`P_h`$ is the probability of at least one such count in the continuous model. $`R_h`$ is the probability of success in the field that allows a current run to tie before passing the level. They have the same summability verdict. Only $`R_h`$ is used in (4).

To see the effect of the last toss, allow all dates and require at least $`m`$ ties at length $`h`$. In the field the first $`m-1`$ selected marks must be exactly $`h`$. The $`m`$th occupied position qualifies before its mark is inspected. Thus $`R_h=q^{m-1}`$. In the continuous model all of the first $`m`$ marks must be equal to $`h`$, so $`P_h\le q^m`$. Replacing the coefficient $`d`$ by $`qd`$ in the second line of (3) would lose the last possible success. At $`m=1`$ every positive length is visited, because the maximum tends to infinity and increases by at most one at a time.

### One coupling for all observation sets

For a stationary chain, the tail probability at one site is $`q/(\beta+q)`$. Multiplication by $`\beta`$ gives $`c`$, the probability of a run start. A further $`l-1`$ heads and a terminal tail give the intensity $`c q p^{l-1}`$ in Section 3. Initial conditions influence the synchronization estimate and the omitted margins, where only upper bounds on long runs are needed.

The bound on two starts in a piece only prescribes the first $`m_k`$ heads at the earlier one. Prescribing its exact length before conditioning at the later start could reveal letters beyond the conditioning time. With $`O(2^{2k/3})`$ pieces, each of length $`O(2^{k/3})`$, the sum of the second factorial moment bounds has order at most $`2^{4k/3}2^{-3k/2}=2^{-k/6}`$. The omitted sites cost $`O((k+1)2^{-k/12})`$. Both errors are summable even with the extra factor $`k+1`$ needed to count the affected levels up to $`b_k^*`$. Above that cutoff the direct tail bound is summable over all remaining lengths.

This yields a finite expected total discrepancy in (5). An almost-sure statement allowing an unspecified finite number of errors would suffice for a diverging normalization, but by itself would give no bounded expectation error in (4).

### Deletion, shifting and the final tie

For (6) the priorities must be reused after deleting all points of length at least $`\ell`$. Otherwise an occupied position with several surviving points could change its selected mark. When priorities are reused, loss of a first success at level $`h`$ requires deletion of the selected mark at that very position. The count is inspected first, so the conditional cost is bounded by $`p^{\ell-h}`$. In the other direction a gain can occur only if the first greater mark reaches $`\ell`$, with probability $`p^{\ell-h-1}`$. The estimate also covers adjacent levels, where the latter probability is one. Summing the covariance bounds gives a variance at most a constant times the mean. No independence between neighboring lengths is assumed.

The comparison in Section 5 shifts the observation grid after removing dates $`n<h`$. The probability of a union over counts need not be controlled just by the differences of their separate probabilities. Instead add $`t=(h-1)v_h`$ to the first interarrival of the entire process. The original and translated exponential densities overlap in mass $`e^{-t}`$. All other gaps and marks retain the same independent law. Hence the probability of any event of the whole process changes by at most $`1-e^{-t}`$. This compares probabilities, with no assertion that two events on a fixed realization must agree after translation.

### The threshold reduction and the sparse endpoint

At date $`n`$ and multiplicity $`i\ge k_n`$, the preceding eligible date is at least $`b_n`$. Equality holds for $`i=k_n`$. This explains why the spacing factor only needs the previous date with threshold **at most** the current one. For the reduction to that single rank, the lower bound on the active derivative in Section 6 is $`-\log\log(1/p)`$. Its positivity requires $`p>e^{-1}`$. For smaller $`p`$ and at equality, the proof uses the full series (2) or recurrence (3).

In the second part of Section 8, $`m_j=\log_2 j`$ is unrounded and the date is rounded down. The first example uses the ceiling of the logarithm instead, so the two calculations keep separate rounding conventions. At a tie of minimizing branches in (13), the larger $`x`$ has the smaller slope $`\log(2c/x)`$. A positive correction selects this smaller slope. A negative correction selects the larger slope and still gives divergence at $`c=c_r`$. The boundary exponent on $`\log j`$ is $`1/2+\gamma_r/(2\gamma_r)=1`$, hence the equality case diverges. Each sparse limsup is for a fixed scale $`r`$.

## Scope

OpenAI Codex developed the argument. A separate OpenAI Codex review checked the underlying probability estimates, quantifiers and comparisons with the cited works. The comparison concerns those sources and makes no claim of priority. The result counts successful lengths and determines whether there are infinitely many successful dates. It gives no general asymptotic for the number of successful dates. The proof is written mathematics without formal verification or external refereeing. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of Theorem 1 is recorded separately and was not part of this review.

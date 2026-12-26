# How often do the longest head runs tie?

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. A test for every threshold sequence

Toss a fair coin independently. In the first $`n`$ tosses let $`L_n`$ be the length of the longest run of heads and $`M_n`$ the number of runs of that length. Count maximal blocks in the observed word, including a block still growing at the right end. Set both variables to zero before the first head. For example, $`HHTHH`$ has two runs tied at length two. One more head leaves a single longest run of length three.

Erdős and Révész, *Problems and results on random walks* (1987), §2.2, Question 9, p. 61, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3>, ask how large $`k_n`$ can be if the first $`k_n`$ ordered head-run lengths are equal infinitely often with probability one. After the first head this means $`M_n\ge k_n`$. The question places no monotonicity condition on $`k_n`$.

Fix any deterministic sequence of positive integers $`k_n`$. Define

```math
\begin{aligned}
b_n&=\max\bigl(\{0\}\cup\{1\le m\lt n:k_m\le k_n\}\bigr),
\\ w_n&=\min\{1,k_n(n-b_n)/n\},
\\ \phi(y)&=y-1-\log y\quad(y>0),
\\ D_n&=\min_{h\ge1}\phi\!\left(\frac{n}{2^{h+1}k_n}\right).
\end{aligned}
```

All length indices are integers. Logarithms are natural unless a base is shown. To compute $`D_n`$ compare the two arguments bracketing one, or use the largest argument if all are below one.

**Theorem 1 (Question 9).** For each such sequence,

```math
\Pr(M_n\ge k_n\ \text{infinitely often})=
\begin{cases}
1 &\displaystyle\text{if }\sum_{n\ge1} w_n\,\frac{2^{-k_n}}{\sqrt{k_n}}\,
                    e^{-k_nD_n}=\infty,
\\ 0 &\text{if the series converges}.
\end{cases}
\tag{1}
```

To observe only on a prescribed set of dates put $`k_n=n+1`$ elsewhere. Real thresholds at least one can be rounded up. The probability-one set may depend on the prescribed sequence throughout this paper.

There is no literal largest admissible sequence, even under eventual domination. Given one, choose successive disjoint finite intervals, leaving at least one date between them, with probability greater than $`1-2^{-j}`$ of a success in interval $`j`$. Such an interval exists after any date by continuity from below. Keep the thresholds on the intervals and increase them by one elsewhere. Borel–Cantelli gives successes on all but finitely many intervals almost surely.

For nondecreasing thresholds the answer is already given by Kiwi S0804, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/95751ea555f398bb035b11d60bb44df673457b4f/results/analysis-probability-and-optimization/s0804-erdos-revesz-longest-run-gap-multiplicity/PROOF.md#L3-L33>, including biased coins and two-state Markov chains. For the fair coin its test is divergence of $`\sum_n 2^{-k_n}/n`$. T. F. Móri obtained the oscillating marginal distribution and the almost-sure logarithmic frequencies of fixed multiplicities, <https://doi.org/10.1023/A:1010376707889>. Section 7 recovers the monotone test. Section 8 shows why isolated dates need a different calculation. Even multiplying the observation dates by $`3/2`$ can change the answer.

We prove (1) through a count of distinct lengths. A run can tie the maximum for just one toss before exceeding it. We keep that toss in the count, then compare the resulting probabilities with a simpler series for the convergence test.

## 2. Prescribed dates for each length and multiplicity

We allow a homogeneous chain on $`H,T`$ with any initial distribution and

```math
\Pr(H\mid H)=p,\qquad \Pr(H\mid T)=\beta,\qquad 0\lt p,\beta<1.
```

Write

```math
q=1-p,\qquad c=\frac{\beta q}{\beta+q},\qquad v_h=c p^{h-1}.
```

Here $`c`$ is the stationary probability of $`TH`$. For independent tosses with head probability $`p`$ we have $`\beta=p`$ and $`v_h=q p^h`$.

For each $`h,i\ge1`$ fix an arbitrary deterministic set $`B_{h,i}`$ of positive integer dates. A success at $`n`$ means that $`(L_n,M_n)=(h,i)`$ and $`n\in B_{h,i}`$ for some such pair. Let $`b_{h,i}(n)`$ denote the previous member of that set, using zero for the first member. Define

```math
W_h=\sum_{i\ge1}\frac{q^i}{i!}
  \sum_{n\in B_{h,i}}e^{-v_h n}
       \left[(v_h n)^i-(v_h b_{h,i}(n))^i\right].
\tag{2}
```

**Theorem 2 (date sets).** For each fixed family $`B`$ one has $`0\le W_h\le q/p`$. Almost surely there are infinitely many successful dates if $`\sum_h W_h`$ diverges and only finitely many if it converges.

The choice $`B_{h,i}=\{n:k_n\le i\}`$ tests the inequality in Question 9. The choice $`B_{h,i}=\{n:k_n=i\}`$ tests exact multiplicity. A restriction on the longest length can be included in either set.

Call $`h`$ successful if there is at least one successful date with $`L_n=h`$. Write $`K_H`$ for the number of successful lengths through $`H`$. The maximum tends to infinity almost surely. Indeed, for each fixed length, successive disjoint blocks of that length have conditional probability bounded below by a positive constant of being all heads, starting after the first toss. Thus infinitely many successes in dates and in lengths are equivalent almost surely.

Here is a deterministic normalization for $`K_H`$. For each $`h`$ separately set

```math
C_s=\{i\ge1:s+h-1\in B_{h,i}\},\qquad d=1-e^{-v_h}.
```

Start with $`u_{0,0}=1`$, $`u_{0,i}=0`$ for $`i>0`$ and $`u_{s,i}=0`$ for $`i<0`$. Update the first line for $`s\ge1`$, $`i\ge0`$, and sum the first-success probabilities in the second line. Each row vanishes for $`i>s`$.

```math
\begin{aligned}
u_{s,i}&=\mathbf{1}_{\{i\notin C_s\}}
       \big((1-d)u_{s-1,i}+qd\,u_{s-1,i-1}\big),
\\ R_h&=\sum_{s\ge1}\sum_{i\in C_s}
       \big((1-d)u_{s-1,i}+d\,u_{s-1,i-1}\big).
\end{aligned}
\tag{3}
```

**Theorem 3 (count of successful lengths).** Put $`A_H=\sum_{h=1}^H R_h`$. For each fixed family $`B`$, $`0\le R_h\le1`$ and

```math
\mathbb E K_H=A_H+O(1),\qquad
\frac{K_H}{A_H}\longrightarrow1\quad\text{almost surely if }A_H\to\infty .
\tag{4}
```

The expectation error is bounded uniformly in $`B,H`$. If $`\sum_h R_h<\infty`$, only finitely many lengths succeed almost surely. The normalization counts each successful length once, however many dates witness it.

## 3. Coupling the starts of long runs

At position $`s`$ record the full length $`l`$ of the head run starting there, if any. A head at position one starts a run. We use the infinite sequence to determine the length, even when the run ends beyond the observation date. Compare these points $`(s,l)`$ with a field of independent variables

```math
Z_{s,l}\sim\mathop{\mathrm{Poisson}}(c q p^{l-1}),\qquad s,l\ge1,
\qquad N_h=\lceil p^{-6h/5}\rceil .
```

**Coupling lemma.** There is one coupling in which the expected number of $`h`$ with any discrepancy on $`s\le N_h,\ l\ge h`$ is finite. Agreement includes all lengths and point multiplicities.

**Proof.** Use independent uniform random variables at successive transitions of the chain. The next state is a head when the uniform is at most the applicable transition probability. For each $`k\ge0`$ divide the integer positions in $`[2^k,2^{k+1})`$ into pieces of length $`J=\lceil2^{k/3}\rceil`$ with a possible shorter last piece. Set

```math
m_k=\max\{1,\lceil(3/4)\log_{1/p}2^k\rceil\},\qquad
b_k^*=\max\{1,\lceil2\log_{1/p}2^k\rceil\}.
```

In each piece start a copy from an independent stationary state just before the piece, using the original uniforms inside it. The copies are independent across pieces. Take an extra independent uniform at position one for its copy. The first block will have no interior.

Remove $`D(k+1)`$ sites from each end of each piece, removing the whole piece if necessary. Choose a positive integer $`D`$ with $`D(k+1)>b_k^*+2`$ for all $`k`$ and $`2|p-\beta|^D<1`$. A uniform outside the interval between $`p`$ and $`\beta`$ puts the two chains in the same state, after which they agree through the piece. The probability that synchronization fails anywhere before an interior, including the preceding letter, is at most

```math
O\!\left(2^{2k/3}|p-\beta|^{D(k+1)}\right).
```

Keep starts in the interiors with $`m_k\le l\le b_k^*`$. Their preceding and terminal tails lie in the piece. The stationary copy has intensity $`c q p^{l-1}`$ at each such point. If $`F`$ is its number of retained points in one piece, then

```math
\mathbb E[F(F-1)]\le J^2 p^{2(m_k-1)}.
```

Two starts at distance at most $`m_k`$ are incompatible because the second needs a preceding tail. For a larger distance, require only the first $`m_k`$ heads at the earlier start, an event of probability at most $`p^{m_k-1}`$. By the time of the second start this event is known. Given the history through that position the required continuation has probability at most $`p^{m_k-1}`$. The Poisson count satisfies the same factorial moment bound by its mean.

For two finite point processes with matching intensities, the total variation distance of their laws is at most a constant times the sum of their second factorial moments of the total count. Indeed, configurations of size at least two have both probability and total contribution to the intensities bounded by the corresponding moment. Subtracting those contributions bounds the sum of the absolute differences of the singleton probabilities. The empty probabilities then follow by subtraction.

Couple each retained configuration to the product Poisson law with mismatch probability equal to that distance. One may condition a maximal coupling on its copy configuration, using independent extra randomness in each piece. Fill the other Poisson coordinates independently. The field has the required joint law. Since there are $`O(2^{2k/3})`$ pieces, the probability of any interior coupling error in the block is

```math
O\!\left(2^{2k/3} J^2 p^{2(m_k-1)}\right)=O(2^{-k/6}).
```

In the margins the probability of any start of length at least $`m_k`$ in either the chain or the field is $`O((k+1)2^{2k/3}p^{m_k-1})=O((k+1)2^{-k/12})`$. The probability anywhere in the block of length above $`b_k^*`$ is $`O(2^k p^{b_k^*})=O(2^{-k})`$. These first moment bounds allow any initial state. Thus if $`e_k`$ is the probability of a discrepancy at any length at least $`m_k`$ in block $`k`$, then $`\sum_k(k+1)e_k<\infty`$.

Whenever $`2^k\le N_h`$ we have $`m_k\le(9/10)h+O(1)`$, hence $`m_k\le h`$ for all sufficiently large $`h`$. The pairs with $`m_k\le h\le b_k^*`$ cost at most $`\sum_k b_k^* e_k<\infty`$ in expected discrepancies of levels across blocks. For $`h>b_k^*`$ bound the chance of any start of length at least $`h`$ in either process by $`O(2^k p^{h-1})`$. Summing first over these $`h`$ gives $`O(2^{-k})`$. This proves the lemma.

## 4. Counting lengths in the field

Attach independent uniform priorities in $`(0,1)`$ to the individual Poisson points. At level $`h`$ retain points with $`l\ge h`$. A position with at least one retained point is occupied. Use its point of least priority and call that point's length the mark. Use the same priorities for all levels. The occupied positions are independent Bernoulli trials with parameter $`d`$ from (3). Conditional on the occupancies the marks are independent, with

```math
\Pr(l=h)=q,\qquad \Pr(l\ge\ell)=p^{\ell-h}\quad(\ell>h).
```

Indeed the total Poisson mean at a position is $`v_h`$. Given the total, individual lengths have probabilities proportional to their intensities and are independent of the priorities.

At date $`s+h-1`$ a run has reached length $`h`$ exactly if it started at or before $`s`$ and has full length at least $`h`$. It has passed length $`h`$ exactly if it started **strictly before** $`s`$ and has full length greater than $`h`$. Thus use the following rule in the field. At position $`s`$ require that the count of occupied positions through $`s`$ belongs to $`C_s`$ and every mark strictly before $`s`$ equals $`h`$. No date before $`h`$ can succeed at this level.

Let $`F_h`$ be the event that the rule succeeds somewhere. Before inspecting position $`s`$, the probability of no earlier success, exactly $`i`$ earlier occupied positions and all their marks equal to $`h`$ is $`u_{s-1,i}`$. Inspect the count before reading the current mark. A fresh occupied position can succeed with either type of mark, giving the coefficient $`d`$ in $`R_h`$. After a failed inspection an occupied position permits continuation only with mark $`h`$, giving $`qd`$ in the update. Summing disjoint first successes proves (3) and $`\Pr(F_h)=R_h`$.

The probability of no mark greater than $`h`$ through $`N_h`$ is $`(1-dp)^{N_h}`$. This is summable in $`h`$, since $`d`$ is comparable to $`p^h`$ for the fixed chain. On agreement in the coupling lemma, a greater mark within this range bars every later position in both models, and all counts up to and including that position agree. Consequently

```math
\mathbb E\sum_{h\ge1}
\left|\mathbf{1}_{\{h\text{ successful in the chain}\}}-\mathbf{1}_{F_h}\right|
\le C(p,\beta)<\infty.
\tag{5}
```

The bound is uniform in the date sets. This gives the expectation in (4).

### Dependence between lengths

Fix $`\ell>h`$. Delete the points of length at least $`\ell`$ before selecting the least priority at level $`h`$. Call the resulting success event $`G`$. It uses only lengths in $`[h,\ell)`$, so is independent of $`F_\ell`$.

Consider the first mark greater than $`h`$ in the original level, which exists almost surely. If it is less than $`\ell`$, deletion leaves every occupied position and selected mark unchanged up through that mark, and neither process can succeed later. Conditional on being greater than $`h`$, the chance that this mark is at least $`\ell`$ is $`p^{\ell-h-1}`$. Hence $`\Pr(G)\le R_h+p^{\ell-h-1}`$.

On $`F_h\setminus G`$ the first successful position must itself be occupied with selected mark at least $`\ell`$. Every earlier selected mark was equal to $`h`$, so none of them could have been deleted. Given the occupancies and the past marks, first success at the current position is decided without inspecting its mark. Summing over the possible first successful positions gives $`\Pr(F_h\setminus G)\le p^{\ell-h}R_h`$. This term allows the final instantaneous tie. We get

```math
\Pr(F_h\cap F_\ell)
 \le R_h R_\ell+p^{\ell-h-1}R_\ell+p^{\ell-h}R_h .
\tag{6}
```

For $`Y_H=\sum_{h\le H}\mathbf{1}_{F_h}`$ the two geometric sums give $`\mathop{\mathrm{Var}}(Y_H)\le (1+2(1+p)/q)A_H`$. If $`A_H`$ diverges, take $`H_j`$ least with $`A_{H_j}\ge j^2`$. Its overshoot is at most one. Chebyshev's inequality and Borel–Cantelli give $`Y_{H_j}/A_{H_j}\to1`$ almost surely. Both sequences are nondecreasing and $`A_{H_{j+1}}/A_{H_j}\to1`$, so the ratio converges along all $`H`$. In the convergent case Borel–Cantelli gives only finitely many $`F_h`$. Equation (5) transfers both conclusions to the chain and proves Theorem 3.

## 5. From the count to the series

Fix $`h`$. In a rate-one Poisson process let the successive arrivals be $`S_1,S_2,\ldots`$. Each has an independent mark equal to $`h`$ with probability $`q`$ and greater with probability $`p`$. At time $`v_h n`$ ask whether there have been exactly $`i\ge1`$ arrivals, all marked $`h`$, with $`n\in B_{h,i}`$. Write $`P_h`$ for the probability that some date qualifies.

Given exactly $`i`$ arrivals by $`v_h n`$, their unordered times are independent and uniform up to that time. If all marks equal $`h`$ and $`n\in B_{h,i}`$, this is the first qualifying date for count $`i`$ precisely when at least one arrival falls after $`v_h b_{h,i}(n)`$. Indeed, otherwise the previous eligible date already saw the same count. Thus the probability of a first qualification at that count and date is

```math
q^i e^{-v_h n}\frac{(v_h n)^i}{i!}
  \left[1-\left(\frac{b_{h,i}(n)}{n}\right)^i\right].
```

It follows that $`W_h`$ in (2) is the expected number of distinct qualifying counts. It is at most $`\sum_{i\ge1}q^i=q/p`$. Conditional on first success at a given date, further distinct counts require further consecutive marks equal to $`h`$ before a greater mark. By independent increments their conditional expected number is at most $`q/p`$. Including the first success gives

```math
p W_h\le P_h\le W_h .
\tag{7}
```

### Comparing the two observation rules

Strengthen the field rule in Section 4 by requiring that even the current mark, if present, equal $`h`$. Write $`T_h`$ for its probability of ever succeeding. At the first original success a vacant position qualifies automatically and an occupied one qualifies with conditional probability $`q`$, since its mark has yet to be inspected. Hence

```math
q R_h\le T_h\le R_h .
```

Locate each retained point at time $`v_h(s-1+U)`$, where $`U`$ is its priority. These points form a rate-one Poisson process with the marks used above. The first point of each occupied cell is the selected one. Up to and including the first occupied cell whose selected mark exceeds $`h`$, the expected number of occupied cells is $`1/p`$. Their sizes are independent of the selected types and have the law of $`Z\sim\mathop{\mathrm{Poisson}}(v_h)`$ conditioned on $`Z\ge1`$. The chance that any of them has multiple points is therefore at most

```math
\frac{1}{p}\Pr(Z\ge2\mid Z\ge1)
=\frac{1}{p}\left(1-\frac{v_h}{e^{v_h}-1}\right)=O(v_h).
```

Outside this event the strengthened rule agrees with the continuous rule at times $`v_h(n-h+1)`$ for $`n\ge h`$. Later cells cannot contribute once a greater mark has appeared.

Removing $`n<h`$ from the rule defining $`P_h`$ costs at most $`(h-1)v_h`$ in probability, by the chance of a first arrival. On the remaining dates, observing at $`v_h(n-h+1)`$ is equivalent to observing at $`v_h n`$ after delaying **every** arrival by $`t=(h-1)v_h`$. Add $`t`$ to the first exponential waiting time and leave all subsequent gaps and marks unchanged. This changes the law of the entire input by total variation $`1-e^{-t}\le t`$, so it bounds the change in probability of the union over all dates and counts.

We have proved $`|P_h-T_h|\le C(p,\beta)h v_h`$, summable over $`h`$. Together with (7) and the bounds on $`T_h`$ this gives

```math
\sum_h W_h=\infty\quad\Longleftrightarrow\quad\sum_h R_h=\infty .
\tag{8}
```

Theorem 3 now gives Theorem 2. The comparison in (8) concerns convergence. For instance, with every date and positive count permitted, $`R_h=1`$ while $`P_h\le q`$ since even the first arrival must be marked $`h`$ in the continuous rule.

## 6. One term per date

Take $`B_{h,i}=\{n:k_n\le i\}`$. We show that for $`p>e^{-1}`$ the criterion (1) applies to the chain with $`2^{-k_n}`$ replaced by $`q^{k_n}`$ and with

```math
D_n=\min_{h\ge1}\phi(v_h n/k_n).
```

For every $`0<p<1`$ Theorem 2 remains available. In the following comparisons the constants can depend on the fixed chain, uniformly in the dates and thresholds.

For $`z>0`$ set

```math
F_n(z)=\min_{h\ge1}\left\{v_h n-z+z\log\!\left(\frac{z}{qv_h n}\right)\right\}.
```

For positive integer $`i`$ put $`g_{h,i}(n)=q^i e^{-v_h n}(v_h n)^i/i!`$. Then

```math
\sum_{h\ge1}g_{h,i}(n)\asymp \max_{h\ge1}g_{h,i}(n)
                     \asymp i^{-1/2}e^{-F_n(i)} .
\tag{9}
```

For the first comparison let $`a=\log(1/p)`$. The ratio of the term at $`h+1`$ to the one at $`h`$ is $`(p e^{q y})^i`$ where $`y=v_h n/i`$. The ratios decrease and the terms tend to zero. At a maximum, $`y\le a/q`$ and, if $`h>1`$, $`y\ge pa/q`$. After one step to the right all further ratios are at most $`p^{1-p}<1`$. After one step to the left all further backward ratios are at most $`p^{1/p-1}<1`$ wherever defined. This bounds both tails even at a tie. Stirling's bounds give the second comparison.

The same inequalities for $`y=v_h n/z`$ hold at a minimizing branch of $`F_n(z)`$ by comparing adjacent branches. The derivative of each active branch is

```math
\log\!\left(\frac{z}{qv_h n}\right)\ge-\log a=:\eta>0
```

since $`p>e^{-1}`$. On each compact positive interval only finitely many branches can minimize, as the expressions tend uniformly to infinity with $`h`$. Their pairwise differences are affine in $`z`$. Integrating on the successive pieces gives $`F_n(i)\ge F_n(k)+\eta(i-k)`$ for $`i\ge k`$.

Fix a date $`n`$, write $`k=k_n`$ and let $`b_i'`$ be the last earlier date with threshold at most $`i`$, or zero. Then $`b_k'=b_n`$ and $`b_i'\ge b_n`$ for $`i\ge k`$. Consequently

```math
1-(b_i'/n)^i\le (i/k)w_n,\qquad
1-(b_n/n)^k\ge(1-e^{-1})w_n .
```

The first bound uses $`1-(1-u)^i\le\min(1,iu)`$. For the second use $`(1-u)^k\le e^{-ku}`$ and concavity of $`1-e^{-t}`$ on $`[0,1]`$.

Sum (2) first at the fixed date, which is legitimate by nonnegativity. Keeping just $`i=k`$ gives a lower bound of order $`w_n k^{-1/2}e^{-F_n(k)}`$ by (9). The sum over all $`i\ge k`$ is at most a constant times that quantity, since $`\sum_{r\ge0}(1+r)e^{-\eta r}<\infty`$. Finally

```math
F_n(k)=k\log(1/q)+kD_n .
\tag{10}
```

This proves the claimed reduction. For the fair coin $`v_h=2^{-h-1}`$ and $`p=1/2>e^{-1}`$, proving Theorem 1.

## 7. The monotone case

Here is the reduction to Kiwi S0804 for all $`0<p<1`$. Suppose $`k_n`$ is nondecreasing and let $`N_i'`$ be the length of the initial segment on which $`k_n\le i`$, possibly zero or infinite. For a given $`h,i`$ the contribution to (2) lies between

```math
e^{-v_h}q^i\Pr(S_i\le v_hN_i')
\quad\text{and}\quad
q^i\Pr(S_i\le v_hN_i').
```

Indeed, when the $`i`$th arrival is in range, the next observation is at most $`v_h`$ later and still in range. The next gap is an independent exponential of mean one.

An infinite segment already forces divergence. For $`N=N_i'<\infty`$, $`\Pr(S_i\le v_h N)\le\min(1,v_h N)`$, whose sum over $`h`$ is $`O(\log(1+N))`$ by the geometric tail. Every $`h`$ with $`v_h N\ge2i`$ gives probability at least $`1/2`$ by Markov's inequality since $`\mathbb E S_i=i`$. There are at least $`\log(1+N)/\log(1/p)-O(\log(2+i))`$ such indices. The loss is summable against $`q^i`$ and $`e^{-v_h}`$ is bounded away from zero. Thus (2) diverges in sum exactly when $`\sum_i q^i\log(1+N_i')`$ diverges.

The harmonic sum through $`N`$ is comparable to $`\log(1+N)`$, also for the empty segment. Interchanging sums gives

```math
\sum_{i\ge1} q^i\sum_{1\le n\le N_i'}\frac1n
=\sum_{n\ge1}\frac1n\sum_{i\ge k_n}q^i
=\frac1p\sum_{n\ge1}\frac{q^{k_n}}n .
```

This is the monotone criterion, with rounding of real thresholds changing the last weights by bounded factors.

## 8. Sparse dates for the fair coin

### Two schedules differing by a constant factor

Let $`m=\lceil\log_2 j\rceil`$ at index $`j\ge2`$ and observe at $`n_j=r m 2^{j+1}`$ with $`r=1`$ or $`r=3/2`$. Almost surely,

- for $`r=1`$, $`M_{n_j}=m`$ infinitely often,
- for $`r=3/2`$, $`M_{n_j}\ge m`$ only finitely often.

For $`r=1`$ allow only these dates and their exact counts in (2). At $`h=j,\ i=m`$ the scaled time is $`m`$. The preceding eligible date for this pair is at most $`n_j/2`$. The contribution is therefore at least

```math
(1-2^{-m})\,2^{-m}e^{-m}m^m/m!\asymp 2^{-m}/\sqrt m.
```

The sum over $`j`$ diverges. For $`r=3/2`$ use (1) with $`k_{n_j}=m`$ and $`k_n=n+1`$ off the schedule. The off-schedule terms are summable. Every possible argument in $`D_{n_j}`$ lies in $`(3/2)2^{\mathbb Z}`$, where $`\phi`$ has a strictly positive minimum $`\epsilon`$ since one is missing and both tails tend to infinity. Thus the scheduled contributions are at most $`2^{-m}e^{-\epsilon m}`$, summable over $`j`$. This proves both assertions.

### The leading constant and the logarithmic correction

Now fix any $`1\le r<2`$ and use the unrounded $`m_j=\log_2 j`$. Put

```math
n_j=\lfloor r m_j 2^{j+1}\rfloor,\qquad \alpha=\log 2,\qquad
J_r(c)=\min_{x\in r2^{\mathbb Z}}\{x-c+c\log(2c/x)\}\quad(c>0).
```

Here $`c`$ is a threshold multiplier. Let $`c_r`$ be the unique positive solution of $`J_r(c_r)=\alpha`$. Take $`x_r`$ to be the largest minimizer at $`c_r`$ and put $`\gamma_r=\log(2c_r/x_r)`$. For each fixed $`r`$, almost surely,

```math
\limsup_{j\to\infty}\frac{M_{n_j}}{m_j}=c_r,\qquad
\limsup_{j\to\infty}\frac{M_{n_j}-c_r m_j}{\log\log j}
       =\frac{1}{2\gamma_r}.
\tag{11}
```

More precisely, for each fixed real $`\theta`$, the inequality $`M_{n_j}\ge c_r m_j+\theta\log m_j`$ holds infinitely often almost surely exactly for $`\theta\le 1/(2\gamma_r)`$. The endpoints in

```math
\frac{\alpha}{\alpha+\phi(\alpha)}\le c_r\le1
\tag{12}
```

are both attained. Equality on the right occurs only at $`r=1`$.

**Proof.** Write $`f_x(c)=x-c+c\log(2c/x)`$. The differences $`f_{2x}-f_x=x-c\alpha`$ increase along the lattice. By comparing both neighbors, $`x`$ minimizes exactly when $`\alpha\le x/c\le2\alpha`$. Only finitely many branches can be active on compact positive intervals and each active derivative $`\log(2c/x)`$ is at least $`-\log\alpha>0`$. Thus $`J_r`$ is continuous and strictly increasing. Since $`f_x(c)=c(\alpha+\phi(x/c))`$ and $`\phi(\alpha)=\phi(2\alpha)`$ is the maximum of $`\phi`$ on that interval,

```math
c\alpha\le J_r(c)\le c(\alpha+\phi(\alpha)).
```

This proves existence, uniqueness and (12). The upper endpoint requires $`1\in r2^{\mathbb Z}`$, which also suffices. For the lower endpoint take $`c_*=\alpha/(\alpha+\phi(\alpha))`$ and $`r=2\alpha c_*`$. Then $`r`$ and $`r/2`$ both minimize at $`c_*`$. Indeed $`r<2`$, and $`r>1`$ follows from $`\alpha>2/3`$ and $`\phi(\alpha)=\int_\alpha^1(1-y)/y\,dy\le(1-\alpha)^2/(2\alpha)<1/12`$.

For fixed $`c>0`$ and real $`\theta`$ put $`k_{n_j}=\lceil c m_j+\theta\log m_j\rceil`$ for all large $`j`$, and $`k_n=n+1`$ elsewhere. Again the off-schedule terms in (1) are summable. Since $`n_{j-1}/n_j\to1/2`$ and intervening thresholds exceed $`k_{n_j}`$, the spacing factor $`w_{n_j}`$ is eventually one.

Write $`A`$ for the minimizers of $`J_r(c)`$. We claim

```math
F_{n_j}(k_{n_j})=m_j J_r(c)
 +\min_{x\in A}\{\theta\log(2c/x)\}\log m_j+O(1).
\tag{13}
```

Indeed $`2^{-h-1}n_j=r m_j 2^{j-h}+O(2^{-h})`$. The index $`h=1`$ cannot minimize eventually since $`n_j/k_{n_j}\to\infty`$. The two bounds on $`y`$ in Section 6 force $`h=j+O(1)`$ at every minimum. There are only finitely many candidate values $`x=r2^{j-h}`$, and we may include every member of $`A`$ for large $`j`$. On each such branch the date rounding changes the expression by $`O(2^{-j})`$ since the derivative in the scaled time is bounded. Before rounding the date the expression is $`m_j f_x(k_{n_j}/m_j)`$. Taylor expansion costs $`O(1+(\log m_j)^2/m_j)`$ including the ceiling. Nonminimizing candidates have a fixed positive gap in $`f_x(c)`$, so the minimum gives (13), retaining both branches in a tie.

By (10) the series to decide is comparable on these dates to

```math
\sum_{j\ge2} j^{-J_r(c)/\alpha}
 (\log j)^{-1/2-\min_{x\in A}\{\theta\log(2c/x)\}} .
```

At $`c=c_r`$ every negative $`\theta`$ gives divergence. For nonnegative $`\theta`$ the smallest slope belongs to the largest minimizer $`x_r`$. At $`\theta=1/(2\gamma_r)`$ the series is $`\sum_{j\ge2}1/(j\log j)`$, still divergent. Above this value it converges. Taking countably many multipliers on either side of $`c_r`$ and corrections on either side of the boundary proves (11), since $`\log m_j=\log\log j-\log\alpha`$.

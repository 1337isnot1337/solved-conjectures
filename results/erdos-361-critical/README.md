# Erdős–Graham’s integer cutoffs for forbidden subset sums

**Written proof · No local Lean verification · No independent review of this argument**

[Integer cutoffs](PROOF.md) · [Inverse range and limit sets](RANGE.md) · [Two windows and a gap](GAPS.md) · [The sixth band](SIX.md) · [The fifth band](FIVE.md) · [The fourth band](FOUR.md) · [Small nondivisors](THREE.md) · [Through two sevenths](MIDDLE.md) · [Through one third](TRANSITIONS.md) · [Sources and verification](REVIEW.md) · [Finite checks](check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1412)

How many positive integers strictly below $t/k$ can one select without any subset summing to $t$? [Erdős and Graham](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=55) asked this on printed page 59 of their 1980 book. The following answer is exact for each fixed positive **integer** $k$ and all sufficiently large positive integers $t$.

Let $`N=\lceil t/k\rceil-1`$ and let $q$ be the smallest positive integer that does not divide $t$. For $k=1$ the maximum is $`\lfloor t/2\rfloor`$. For $k\ge2$ it is

```math
\begin{cases}
\lfloor N/q\rfloor+q-2 & q\le k,
\\ N-\left\lfloor(t-\binom{k+1}2)/(k+1)\right\rfloor+k-1 & q>k.
\end{cases}
```

For example, with $k=3$, use the even numbers if $t$ is odd. If $t$ is even and indivisible by three, take the multiples of three and one term of residue $-t$ modulo three. When six divides $t$, take $1,2$ together with all integers from $`\lfloor(t-6)/4\rfloor+1`$ through $N$.

The first case $q\le k$ uses the [earlier uniform theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md). The new argument addresses the obstruction when **every** integer through $k$ divides $t$. It also handles inclusive integer cutoffs and neighborhoods of all ratios $t/N=k\ge2$. For instance, the eventual maximum among the first $N$ positive integers avoiding a sum of $2N$ is $`\lceil N/3\rceil+1`$.

## Why the arithmetic matters

Even fixing $q$ does not always force convergence. For fixed $c$ sufficiently close to but above $1/3$, select from the first $`\lfloor ct\rfloor`$ positive integers. On the class $t\equiv6\bmod12$ we always have $q=4$. Yet the maximum divided by $t$ tends to $c/4$ along multiples of five and to the larger value $`(2c-1/4)/5`$ on the rest of that class. This answers the general convergence question in [Matijasevick, Problem 9.1](https://arxiv.org/pdf/2611.17205v1#page=15) negatively.

## Optimal range in the inverse theorem

[The companion proof](RANGE.md) answers [Matijasevick, Problem 9.2](https://arxiv.org/pdf/2611.17205v1#page=15). If $p$ is the smallest prime at least the prime power $q$, then the optimal range constant is

```math
\theta_q=\max\{q-2+1/q,\ (p-1)(2-p/q)\}.
```

For instance, this gives $25/4$ for $q=8$ and $70/9$ for $q=9$. [The gap argument](GAPS.md), [the sixth band](SIX.md), [the fifth band](FIVE.md) and [the fourth band](FOUR.md) determine all subsequential limits for $`0<c\le1/4`$ and $`3/4\le c<1`$. At $c=7/30$ the maximum divided by $t$ has exactly three limits even with $q(t)=8$ fixed. They are $2/55$, $9/260$ and $1/30$, according to divisibility by eleven and thirteen. The [two-window](gaps.py), [sixth-band](six.py), [fifth-band](five.py) and [fourth-band](four.py) checks use exact arithmetic, including the [interval certificate](four-windows.cpp).

[Small nondivisors in the third band](THREE.md) gives the limit on each class $q(t)=5,7$ throughout $`1/4\le c\le1/3`$ and determines **all** limits on $[1/4,31/120]$, $[19/60,1/3]$ and the reflected intervals. Its [certificate](three.py) uses exact fractions.

[The first middle crossing](MIDDLE.md) extends the complete lists to $`0<c\le2/7`$ and $`5/7\le c<1`$. In $[1/4,2/7]$ all multiples of 420 give the same limit $\max(1/20,c-13/56)$. The proof includes the residue reduction for two more crossings. See the [residue checks](middle.py), [exact solver](linear.py) and [interval checks](middle-windows.py).

[The next two crossings](TRANSITIONS.md) complete the lists for $`0<c\le1/3`$ and $`2/3\le c<1`$. At $c=67/220$ even targets with least nondivisor eight can give three different limits, namely $34/605$, $79/1430$ and $3/55$, depending on divisibility by eleven and thirteen. See the [exact arithmetic checks](transitions.py) and [interval checks](transitions.cpp).

Our results supply no effective starting threshold.

**External result.** [Zhuang, Li, Cai and Yang](https://arxiv.org/html/2612.28414v1#S1.SS2.p5.1) give all the limit points, including the middle third. Their [Theorem 1.1](https://arxiv.org/html/2612.28414v1#S1.Thmtheorem1) gives $`F_c(n)/n=\Gamma_n(c)+o(1)`$ as $`n\to\infty`$ for the inclusive floor cutoff. By [Corollary 1.3](https://arxiv.org/html/2612.28414v1#S1.Thmtheorem3) its leading coefficient is periodic in the positive integer $n$ for each fixed cutoff strictly between zero and one. Each residue class recurs infinitely often, so its value is a limit point. Every convergent sequence has a subsequence in one class, which gives the converse. This answers [Matijasevick’s Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15), tracked in [issue 1512](https://github.com/1337isnot1337/solved-conjectures/issues/1512). Our exact integer-cutoff results and the two endpoint conventions are separate from that asymptotic formula.

**Periodic approximation.** [Henriksson’s 8 December draft](https://zenodo.org/records/24966433/files/Erdos-361-forbidden-subset-sums.pdf#page=1) addresses the leading term and its dependence on residue classes. His [28 December revision](https://zenodo.org/records/25711444/files/Erdos361-updated.pdf#page=1) studies the best uniform periodic approximation. At $`c=17/36`$ and $`n=36s^2`$ it gives a lower bound of $`5s^2+2s`$, with leading term $`5s^2`$. The paper credits the construction in [Section 2 of the project proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/PROOF.md). This example shows why a leading term alone cannot replace an exact cutoff formula.

**Exact counts and external Lean proof.** [Plasma AI’s Theorem 3.1](https://github.com/plasma-ai/erdos-361/blob/6c786da6184443faad2d179ae1f33ed7e349e631/paper/forbidden_subset_sums.tex#L133-L159) credits the project’s reciprocal-cutoff formula. Its Lean theorem [`davis_exact`](https://github.com/plasma-ai/erdos-361/blob/6c786da6184443faad2d179ae1f33ed7e349e631/Erdos361/Exact/ReciprocalExact.lean#L73-L96) treats both strict and inclusive endpoints for each positive integer $`k`$ and sufficiently large targets. The same project reports [eventual exact values for every fixed positive real cutoff](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/integer_sequences/plasma_ai_2026_exact_values_for_forbidden_subset_sums/exact_counts.md) in the inclusive convention and supplies a [December replay record](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/integer_sequences/plasma_ai_2026_exact_values_for_forbidden_subset_sums/evidence/verify/replay_receipt.md). This entry’s own proof remains written.

An [Open Math Agents file credited to @dyzz](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos361.erdos_361.lean#L1-L30) gives an exact algorithm for arbitrary integer inputs. It cites the discrete model and this project’s proof. The file takes an inclusive integer bound. Here the strict bound at $t/k$ becomes $`N=\lceil t/k\rceil-1`$. The verification label above covers only this directory.

## Credit

OpenAI Codex developed this argument for Cinna Davis’s project. The [source record](REVIEW.md) credits the earlier results, constructions and methods used here. If you use this work, please credit its authors and cite both [Cinna Davis’s project](https://itsdavis.com/) and the [integer-cutoff proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/PROOF.md), [range proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/RANGE.md), [gap proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/GAPS.md), [sixth-band proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/SIX.md), [fifth-band proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/FIVE.md), [fourth-band proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/FOUR.md), [small-nondivisor proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/THREE.md), [middle proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/MIDDLE.md) or [proof through one third](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/TRANSITIONS.md) you used. For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

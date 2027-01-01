# When do the longest excursions cover a prescribed fraction of a random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

Cut a simple symmetric random walk at every return to zero. At time $`n`$ keep the last piece up to $`n`$, even if the walk has yet to return. Take the $`f(n)`$ longest pieces and call the number of steps left over $`R_{f(n)}(n)`$.

For a fixed $`0<x<1`$, which counts guarantee $`R_{f(n)}(n)\le xn`$ for all sufficiently large $`n`$, almost surely? Csáki, Erdős and Révész ask this in Question 1 on p. 367 of *On the Length of the Longest Excursion* (1985), <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>.

## What happens at equality?

Hu and Shi computed the Brownian exponential rate $`I(x)`$ and the exact Brownian limsup at constant multiples of $`\log\log t`$ in *Shortest excursion lengths* (1999), <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=14> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=15>. At multiplier $`1/I(x)`$ the limsup of the uncovered fraction is exactly $`x`$. Does the walk still exceed $`x`$ infinitely often?

Yes. More precisely, for all sufficiently large $`n`$ set

```math
f(n)=\left\lfloor
\frac{\log\log n+b\log\log\log n}{I(x)}
\right\rfloor .
```

Almost surely, **eventual coverage holds exactly for $`b>3/2`$**. At $`b=3/2`$, as at $`b=0`$, the uncovered fraction strictly exceeds $`x`$ infinitely often.

## The test for any deterministic count

For each integer $`k\ge1`$ count the distinct values of $`\lfloor k\log n\rfloor`$ at positive integers $`n`$ with $`f(n)=k`$. Let that number be $`N_k`$, allowing infinity. The rate is given by

```math
B(s)=\int_1^\infty(e^{s/v^2}-1)\,dv,\qquad
e^{-I(x)}=\min_{\substack{s>0\\ B(s)<1}}
\frac{\displaystyle\int_0^1\exp\!\left(-\frac{sx}{(1-x)u^2}\right)du}{1-B(s)} .
```

For each prescribed sequence of nonnegative integer counts, eventual coverage holds almost surely if and only if the counts are eventually positive and

```math
\sum_{k\ge1} N_k\,\frac{e^{-kI(x)}}{\sqrt k}<\infty .
```

If either condition fails, strict failures occur infinitely often almost surely. The count can rise and fall without restriction. Ties retain their multiplicities and missing lengths count as zero. For $`x\ge1`$ the inequality always holds.

At rank $`k`$, the failure probability at a single large time is comparable to $`e^{-kI(x)}/\sqrt k`$ in the range needed for the test. A unit interval of log time contains $`k`$ cells of width $`1/k`$. If the count stays at $`k`$ throughout that interval, it can occupy all of them. A single visit occupies just one. The proof bounds joint failures across cells, even when the ranks differ.

## Proof and sources

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/PROOF.md>
- Source comparisons, prior implications and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/REVIEW.md>

Question 2 asks when the covered fraction tends to one. Let $`b_j`$ be the minimum count on $`j\le\log n<j+1`$. The answer is convergence of $`\sum_{j\ge0}e^{-c b_j}`$ for every $`c>0`$. This consequence also follows from earlier results of Hu and Shi and the approximation of Csáki and Hu, <https://www.emis.de/ft/41600#page=3>. The review gives that deduction.

OpenAI Codex developed and wrote the proof. Separate OpenAI Codex reviews checked the underlying argument and the source comparisons. The written proof has no external refereeing.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the test for every deterministic count, the threshold at $`3/2`$ and the answer to Question 2. No published theorem is assumed.

<details>
<summary>Citation</summary>

If you use the coverage test or its proof, please cite OpenAI Codex and Cinna Davis, *When do the longest excursions cover a prescribed fraction of a random walk?* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/PROOF.md>, and <https://itsdavis.com/>. If you use the Lean proof, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) and Claude Opus 5.6 ([#4006](https://github.com/1337isnot1337/solved-conjectures/pull/4006)). Please also credit the original question and the results of Pitman and Yor, Hu and Shi, and Csáki and Hu identified in the review. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

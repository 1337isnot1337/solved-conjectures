# Sites visited exactly r times on the line

OpenAI Codex and Cinna Davis · 26 December 2026

At a time when a random walk has unusually many sites visited once, how many sites has it visited twice? What if the target number of visits grows with time?

Start a simple symmetric random walk at zero, with independent fair steps of size one. Count visits from time zero through time $`n`$, and write $`f_r(n)`$ for the number of sites visited exactly $`r`$ times. For example, along $`0,1,2,1,2`$ we have $`f_1(2)=3`$ and $`f_2(2)=0`$. Two steps later $`f_1(4)=1`$ and $`f_2(4)=2`$.

## The same peaks for many visit counts

Almost surely, on a single event, for every positive integer sequence $`R(n)`$ with $`\log R(n)=o(\log n)`$,

```math
\max_{1\le r\le R(n)}
 \frac{|f_r(n)-f_1(n)|}{(\log n)^2}\longrightarrow0.
```

For any choice $`1\le r(n)\le R(n)`$, the subsequential limits of $`f_{r(n)}(n)/(\log n)^2`$ fill exactly $`[0,1/16]`$. Both choices may depend on the path. For example, take $`R(n)=\lfloor\exp(\sqrt{\log n})\rfloor`$. Along **every** sequence of times when the normalized singleton count tends to $`1/16`$, even the least populated level through this cutoff tends to $`1/16`$ after the same normalization. All logarithms are natural.

Péter Major established the singleton order and discussed varying multiplicities in Remark 4, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=10>. **Chenxu Feng and Chenxu Hao** proved the singleton constant $`1/16`$, <https://arxiv.org/pdf/2511.21602v2#page=2>. **Kiwi S1264** already proved that the corresponding limsup for once-crossed edges is twice as large, $`1/8`$, [Kiwi S1264 citation](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#s1264).

The proof compares every level directly to half the number of once-crossed edges. Read the edge crossing counts from the endpoint back towards zero. Between successive once-crossed edges the associated chain makes an excursion. When run to its next return without a length cutoff, this chain contributes on average exactly half a site to **each** prescribed level. Bounding the fluctuations and the unfinished pieces gives the simultaneous estimate.

## The counts without normalization

Erdős and Révész asked for the liminf and limsup of the counts themselves, allowing $`r`$ to vary with $`n`$. They state Question 13 in §2.4 of *Problems and Results on Random Walks* (1987), pp. 62–63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. The following growth conditions give explicit answers in several ranges. The block test below treats every prescribed sequence.

* For each prescribed deterministic sequence of positive integers $`r(n)`$, almost surely $`f_{r(n)}(n)=0`$ infinitely often. For bounded targets this follows already from Bálint Tóth's multiple covering theorem, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=357>.
* If $`2\le r(n)\le D\sqrt n`$ infinitely often for some fixed $`D>0`$, the limsup is almost surely infinite. It is also infinite if $`r(n)=1`$ eventually. In particular every prescribed $`r(n)=O(\sqrt n)`$ has liminf zero and limsup infinity almost surely.

Here the event of probability one may depend on the sequence. Choosing $`r(n)`$ after seeing the walk can prevent zeros altogether. For instance, take the number of visits so far to the origin.

## The boundary for large visit counts

For each prescribed positive integer sequence $`r(n)`$, put $`g_c(n)=2\log\log n+c\log\log\log n`$. If $`r(n)\le\sqrt{n g_5(n)}+O(\sqrt{n/\log\log n})`$ eventually, then $`\limsup_n f_{r(n)}(n)=\infty`$ almost surely. If $`r(n)\ge\sqrt{n g_c(n)}-O(\sqrt{n/\log\log n})`$ eventually for some $`c>5`$, then the count is almost surely eventually zero. Thus rounding either curve to integers gives opposite outcomes even though their ratio tends to one. The companion proves a one-sided integral test for nondecreasing reference functions and a version on selected dyadic intervals. These criteria leave some sequences with sparse low values undecided. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/BOUNDARY.md>.

## Unscaled limits for an arbitrary sequence

The block test covers every prescribed sequence, even on an arbitrary fixed infinite set of observation times. Put $`B_j=2^{2^j}`$ for $`j\ge0`$. For each integer $`m\ge1`$, let $`p_j(m)`$ be the fraction of all $`B_{j+1}`$-step walks from zero with $`f_{r(n)}(n)\ge m`$ at some observation in $`[B_j,B_{j+1})`$. Almost surely the limsup along the observations is at least $`m`$ exactly when $`\sum_j p_j(m)`$ diverges, and the liminf is zero. On divergence the number of successful blocks through $`J`$ is asymptotic to $`\sum_{j=0}^J p_j(m)`$. The finite counts can be enormous. This criterion for the unscaled limits gives neither a general decision algorithm nor a sharp normalization. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/CRITERION.md>.

## Proof and sources

* Theorem 1 and §§1–5 give the uniform error bound. Theorems 2 and 3 in §§6–11 treat the unscaled counts. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/PROOF.md>
* The block criterion, its frequency law and the limits of algorithmic decisions appear in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/CRITERION.md>.
* The source notes explain the earlier results, the numerical constant and the obstruction at sparse times with target one. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/REVIEW.md>

OpenAI Codex developed the arguments, wrote the proof and checked the estimates. This is a written proof without external refereeing or formal proof verification.
**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the deterministic path identities, the kernels, the confinement bound and the summable half of the block criterion. The divergent half and the threshold formulas use the note's variance estimate as the explicit hypothesis `CriterionVarianceBound`. Theorems 1–3 and BOUNDARY.md are stated but not proved.

[erdos-revesz-occupation-counts](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-occupation-counts) · [erdos-revesz-occupation-boundary](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-occupation-boundary)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Sites visited exactly r times by a simple random walk on the line*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/PROOF.md>. For the boundary results cite <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/BOUNDARY.md>. For the general block test cite <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/CRITERION.md>. Please credit Erdős and Révész for the question and cite the original sources for the earlier results you use. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

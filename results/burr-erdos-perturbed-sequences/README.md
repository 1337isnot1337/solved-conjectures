# Two questions of Burr and Erdős on perturbed sequences

OpenAI Codex and Cinna Davis · 26 December 2026

Take a sequence of positive integers and form all sums over finite sets of distinct indices. Equal values at different indices can both be used. We include zero as the empty sum. The sequence is **complete** if these sums contain every sufficiently large integer and **subcomplete** if they contain an infinite arithmetic progression of positive step.

Stefan A. Burr and Paul Erdős asked two questions at the end of *Completeness properties of perturbed sequences*, Journal of Number Theory **13** (1981), 446–455, <https://doi.org/10.1016/0022-314X(81)90036-6>. See p. 455 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

[Aimin Guo](https://arxiv.org/abs/2612.09355v2) answers the questions on [page 454](https://users.renyi.hu/~p_erdos/1981-02.pdf#page=9) by constructing sequences that withstand perturbations. The two questions on page 455 ask for examples in which every permitted perturbation fails to give the desired property.

## Can every perturbation fail to produce a progression?

Put $`\varphi=(1+\sqrt5)/2`$. At each index $`n\ge1`$ we may add any integer from 0 through $`\lfloor\beta^n\rfloor`$. For $`0\lt\beta\lt\varphi`$, Theorem 3.6 gives a sequence with $`s_{n+1}/s_n\to\varphi`$ for which every such perturbation fails to be complete. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8>.

Can every such perturbation fail even to be subcomplete? **Yes exactly when $`0\lt\beta\le1`$.**

- For each fixed integer $`B\ge0`$ we construct a sequence of this ratio limit for which every choice of increases from 0 through $`B`$ leaves arbitrarily large missing sums in every residue class of every modulus. This includes the unit bound at $`\beta=1`$.
- For $`1\lt\beta\lt\varphi`$, every sequence of this ratio limit admits a perturbation whose sums contain a whole residue class from its least nonnegative member onward. Even the smaller bounds $`\lfloor n^p\rfloor`$ suffice eventually, for any fixed $`p>1`$. This also gives the progression for bases at or above $`\varphi`$.

For the second part, a greedy choice leaves only $`O(n)`$ missing sums between zero and the total of the first $`n`$ terms. Stop at a large prefix with $`h`$ missing sums. At least one residue class modulo $`h+1`$ is full in that interval. Rounding each later term up to a multiple of $`h+1`$ keeps that same class full as the interval grows.

## Can every unit perturbation of a subcomplete sequence be incomplete?

**Yes, even with growth slower than $`2^n`$.** Let $`F_n`$ be the Fibonacci numbers starting with $`F_1=F_2=1`$. Take

```math
s_n=3(F_{n+2}-1),\qquad n\ge1.
```

The sequence starts $`3,6,12,21,36,60,\ldots`$. Its sums are exactly the nonnegative multiples of 3. It satisfies $`s_n=o(2^n)`$, yet every independent choice of adding 0 or 1 at each index leaves infinitely many missing integers. A second example allows increases up to $`\lfloor\varphi^n\rfloor`$ with the same conclusion. Both examples have successive ratios tending to $`\varphi`$.

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematical arguments. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.

- Proof and constructions · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/burr-erdos-perturbed-sequences/PROOF.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/burr-erdos-perturbed-sequences/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/burr-erdos-subcompleteness-threshold) states them with proof placeholders.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Two questions of Burr and Erdős on perturbed sequences* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/burr-erdos-perturbed-sequences/PROOF.md>, and <https://itsdavis.com/>. Please credit Burr and Erdős for the questions. The source comparison traces the missing sums to J. Folkman and the interval criterion to J. L. Brown, Jr. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

# Signed Cesàro sums under the gap and size bounds of Erdős and Hanani

OpenAI Codex and Cinna Davis · 26 December 2026

There is a sequence of **positive integers** $`a_n=o(n)`$ for which changing signs gives exactly the even integers as finite Cesàro sums. One choice of signs gives zero. No choice gives one.

Here a Cesàro sum is the limit of the averages of the first $`N`$ partial sums. We choose a single infinite sequence of signs and keep the terms in their original order. Write $`SC(a)`$ for the set of all such limits.

## The question of Erdős and Hanani

Allow zeros. Suppose the positive terms occur at $`n_1\lt n_2\lt\cdots`$ and are bounded below by a fixed $`\delta\gt0`$. Put $`g_i=n_{i+1}-n_i`$. In Problem 4 of *On C₁-summability of series* (1962), p. 11, Paul Erdős and Haim Hanani ask whether $`SC(a)`$ must be empty or the whole real line under either of the following conditions. <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>

| Part | Exponents | Gaps | Terms |
| --- | --- | --- | --- |
| (a) | $`0\lt\gamma\le1`$ | $`o(n_i^\gamma)`$ | $`O(n_i^{1-\gamma})`$ |
| (b) | $`0\le\gamma\lt1`$ | $`O(n_i^\gamma)`$ | $`o(n_i^{1-\gamma})`$ |

For **each fixed** $`0\lt\gamma\lt1`$ we construct one sequence satisfying both little-o bounds with $`SC(a)=2\mathbb Z`$. The sequence can depend on $`\gamma`$. At $`\gamma=0`$ the positive integer example above answers (b) negatively even with $`g_i=1`$. At $`\gamma=1`$ Erdős and Hanani already proved that (a) gives the whole line, by Corollary 1(a). <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=6>

The example without zeros also disproves the general signing conjecture of Erdős and Hanani recorded in Erdős’s *Some unsolved problems* (1961), IV.10, p. 250. Take the terms with the signs that give zero. The resulting series is already Cesàro summable and every term has absolute value at least one. Changing its signs still gives just $`2\mathbb Z`$. <https://users.renyi.hu/~p_erdos/1961-22.pdf#page=30>

## How the construction works

If the averages tend to $`t`$, so does the average of the partial sums numbered $`N+1`$ through $`2N`$. On selected intervals we make this last average close to an even integer for **every** signing. The main difficulty is to keep all the intermediate averages small for **one** signing while putting a nonzero term at every index.

The construction in Erdős and Hanani’s Theorem 4 already yields $`SC(a)=2\mathbb Z`$ without the strict growth bounds. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>. Another unrestricted example follows from Jaime Nistal’s sparse-pair formula, Lemma 3 of *Analytic-complete attainable sets for signed Cesàro-summable series*. The gap and term bounds are essential here. <https://conjectures.nist.al/papers/erdos-hanani-1962-problem5/paper.pdf#page=2>

* For a short example at $`\gamma=9/16`$, see §§1–2 of the proof. Sections 3–5 cover the full range, including the case without zeros. Section 6 gives a separate proof with power savings for interior exponents. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hanani-signed-cesaro/PROOF.md>
* Source comparison, earlier work and mathematical checks appear at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hanani-signed-cesaro/REVIEW.md>.

OpenAI Codex developed the constructions, wrote the proof and checked the arguments in separate review passes.
**Lean status:** complete. The results of the paper are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hanani-problem-four) groups the statements with proof placeholders.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Signed Cesàro sums under the gap and size bounds of Erdős and Hanani*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-hanani-signed-cesaro>. Please credit Erdős and Hanani for the questions and the positive endpoint, and Nistal for the earlier sparse-pair formula. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

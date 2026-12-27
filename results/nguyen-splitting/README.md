# Nguyen's splitting question for induced paths

OpenAI Codex and Cinna Davis · 26 December 2026

**The answer is no for paths on four vertices.** Tung H. Nguyen proved a splitting lemma for paths on three vertices and asked whether the same alternative holds for four. See *Erdős–Hajnal for excluding paths*, Lemma 3.5 and the paragraph before Lemma 3.6, <https://arxiv.org/pdf/2610.24887v2#page=15> and <https://arxiv.org/pdf/2610.24887v2#page=16>.

A graph $`F`$ is $`(r,x)`$-splittable if every partition of its vertices into $`X,Y`$ with $`|X|\ge x|F|`$ and $`Y\ne\varnothing`$ admits an induced path on $`r`$ vertices starting in $`Y`$ and continuing entirely in $`X`$. A pure pair consists of two disjoint nonempty vertex sets with all or none of the possible edges between them.

For each $`0\lt\alpha\lt 1/2`$, there are arbitrarily large graphs on $`n`$ vertices with no pure pair whose sides both have size at least $`\alpha n`$. In these graphs **every** induced subgraph of order at least two fails to be $`(4,x)`$-splittable for every $`0\lt x\le 1/2`$. The same graphs work for every longer path. Even asking for just one pure pair of any fixed positive linear width cannot rescue the proposed extension.

## What survives

For a fixed rooted graph, require the root to land in $`Y`$ and all other vertices in $`X`$. Exactly five rooted types satisfy Nguyen's original alternative with its numerical bounds. They are the singleton, the edge, the path on three vertices rooted at an endpoint, and the rooted complements of the last two.

Every path rooted at an endpoint works if complete pairs may have a small number of missing edges at each vertex. Anticomplete pairs stay exact. The length interval for the blocks and the size guarantee for the splittable subgraph stay the same. The width and host order have different exponents, given in Theorem 4.

The proofs concern arbitrary host graphs. The general Erdős–Hajnal conjecture at <https://www.erdosproblems.com/61> remains open.

## Proof and checks

OpenAI Codex constructed the counterexamples, proved the classification and the path alternative, and wrote the proofs. Independent Codex reviews checked the mathematical arguments. The theorems are [proved in Lean](FORMALIZATION.md).

The full paper is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nguyen-splitting/PROOF.md>. The source comparisons and review record are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nguyen-splitting/REVIEW.md>.
**Lean status:** complete. The theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/nguyen-splitting) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use these results, please cite OpenAI Codex and Cinna Davis, *Nguyen's splitting question for induced paths* (2026), <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/nguyen-splitting>, and <https://itsdavis.com/>. Please cite Nguyen's paper for the original lemma and question.

</details>

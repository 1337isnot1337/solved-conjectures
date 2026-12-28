# Review and sources for the fractional Erdős–Hajnal conjecture

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3197)

## Exact target

[Bojan Mohar and Hehui Wu, *Triangle-free subgraphs with large fractional chromatic number*, Conjecture 4](https://arxiv.org/pdf/1808.01605#page=2), published in [Combinatorics, Probability and Computing](https://doi.org/10.1017/S0963548321000250). For every real $`x\ge1`$ and integer $`g\ge3`$ there is $`k(x,g)`$ such that every graph $`G`$ with $`\chi_f(G)\ge k(x,g)`$ contains a subgraph $`H`$ of girth at least $`g`$ with $`\chi_f(H)\ge x`$. Subgraphs need not be induced.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-erdos-hajnal/PROOF.md) refutes this for every $`g\ge5`$ and every $`x>10`$. The case $`g=3`$ is trivial and $`g=4`$ is Theorem 3 of the source.

## Proof review

An OpenAI Codex session that took no part in the work read the whole [research version](https://github.com/1337isnot1337/solved-conjectures/blob/a1099b7c54e5acec78c81760d3e05dc8820f985b/research/fractional-erdos-hajnal/README.md) (Git blob `b4b0a56784908bd1209251231f4e397769d3f658`) and found no gap. It checked these points.

- The choices in Lemma 1 are independent and indexed by the group and the later part, never by a single twin.
- Both identities between the part sizes hold.
- In Lemma 2 the choice of $`T`$ costs at most one eighth of the edge cost. Two edges per vertex then pay $`7y/4`$ against $`3y/2`$.
- Lemma 3 covers the first and last parts and gives conflicting choices probability zero.
- When the peeling stops early, both sides of the remaining core are nonempty.
- The projection has bounded degree, and the final count of 8 + 2 colours holds for subgraphs that are not induced.

The same session then read the [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-erdos-hajnal/PROOF.md) as Git blob `2fc6907142e247f4001357527bc2b7ea3e688c32`, which adds the version for complete bipartite graphs and the characterization of avoidable graphs. It passed that extension as well. At its suggestion, one sentence in the proof of Theorem 2 now says that $`H[Y]`$ has an acyclic *orientation*. That sentence was changed after the review. The construction and the three lemmas did not change. The other edits are the title lines and the attribution before Lemma 3, also suggested by the reviewer.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [partial Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- Kohlmeyer and Kruer, [*A counterexample to Erdős problem 108 via arc graphs*](https://jenwin.io/papers/erdos108-arc-graphs.pdf), refuted the [original problem](https://www.erdosproblems.com/108) for the ordinary chromatic number. [Nguyen and Walczak](https://arxiv.org/abs/2609.40192) improved the bound from six colours to three.
- Those graphs are line digraphs. Take a random set $`A`$ of vertices of the base digraph and the arcs that leave $`A`$ and end outside $`A`$. These arcs are independent, and each arc is chosen with probability $`1/4`$. So $`\chi_f\le4`$, and the examples do not decide Conjecture 4.
- The random multipartite graph comes from [Janzer, Steiner and Sudakov](https://arxiv.org/abs/2410.02437). Nguyen and Walczak’s Theorem 2.1 shows that it has large $`\chi_f`$ while its subgraphs of bounded degree are 2-degenerate. That says nothing about subgraphs of unbounded degree without a four-cycle. The new step here is to replace its vertices by groups of twins and to control up to $`m`$ selected twins in every group (Lemma 2).
- [Steiner](https://arxiv.org/abs/2608.02522) proved the version with odd girth, also for $`\chi_f`$. That theorem supplies the positive half of the characterization.
- [Li, Remark 9.10](https://arxiv.org/pdf/2606.17901#page=20) listed Conjecture 4 as open in June 2026. By Li’s argument a positive answer to Question 9.20 there would imply the conjecture, so that answer is negative.

## Search for earlier resolutions

A second OpenAI Codex session searched separately from the author. Neither search found an earlier resolution. Together they covered arXiv, the publisher page, DataCite, Zenodo, Hexagon, Palomar, aiXiv, MathDB, OpenAI’s manuscript index, the Omega tracker, Formal Conjectures, open-math-agents, the Justin Sun Prize pull requests, the Erdős problems page and forum, GitHub, and both branches, issues and pull requests of this repository. MathDB and the graph-theory-AI catalogue list the conjecture as open. The latter has a [partial result for graphs of restricted maximum degree](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks_arxiv_astra/1808.01605__00/output.md) from September 2026.

**Limits.** OpenAlex counts five works that cite the source, but its list could not be retrieved. Semantic Scholar returned two, and neither resolves the conjecture. OpenCitations returned none. A bounded search cannot prove that no other solution exists.

# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later. The proof uses no computation.

## Who checked what

Claude wrote the proof. The readers had not worked on it and read it separately.

| Reader | Text read (SHA-256) | Scope | Result |
| --- | --- | --- | --- |
| Codex session 17 | `13c788c3fec8fcca37242fbc1567c4fdfc45574373b7704c0c38963cbd0cec7e` | Whole text | No gap |
| Claude session 28 | `13c788c3fec8fcca37242fbc1567c4fdfc45574373b7704c0c38963cbd0cec7e` | Whole text | No gap |
| Claude session 20 | `13c788c3fec8fcca37242fbc1567c4fdfc45574373b7704c0c38963cbd0cec7e` | Whole text | No gap |

The published text is the text they read. The readers looked in particular at the interval colouring in part (2), at the alternating sequence in part (3), also at limit steps, and at the meaning of "common subgraph".

## The questions

The targets are [Problems 4.2 and 4.3](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=2) in D. T. Soukup's list. The proof takes a common subgraph to be a graph that is isomorphic to a subgraph of each of the two graphs. This is the reading that the list needs. It says that any two uncountably chromatic graphs have a common odd cycle, so it does not ask for the same vertices. If homomorphic images were allowed, the product itself would map to both factors and Problem 4.2 would have no solution.

Theorem (1) and (2) refute a positive answer to Problem 4.3, and (1), (2) and (3) give the pair asked for in Problem 4.2.

## Earlier work

On 27 December 2026 we looked for an answer in web search, DataCite, the listings of arXiv, public collections of AI-generated proofs, and the issues and branches of this repository. We found none in ZFC. L. Soukup's [paper of October 2026](https://arxiv.org/abs/2610.08027) uses Countryman lines under $`\diamondsuit`$ for a different purpose. It constructs graphs for which the product with the complement is countably chromatic. As the proof notes, such graphs also give a negative answer to Problem 4.3 in the models where they exist. OpenAlex and the arXiv search interface were over their request limits.

# Review of the proof

27 December 2026. This record covers [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/fe984850a70d6dd281aee28f4ea3f6f895b88501/results/krill-minor-class-erdos-posa/PROOF.md). All checks were internal to the project and done by reading. There is no external referee report and no Lean verification.

## Who checked what

Claude wrote the proof. OpenAI Codex sessions that had not worked on it read it separately.

| Reader | Text read (SHA-256) | Scope | Result |
| --- | --- | --- | --- |
| Codex session 2 | `301ddd1d8e669e4ca4b42640610e2d0acb92014cd7236291efd962d3833e588e` | Whole text | No gap |
| Codex session 9 | `301ddd1d8e669e4ca4b42640610e2d0acb92014cd7236291efd962d3833e588e` | Whole text | No gap |

Both readers suggested saying that $`P`$ and $`[P]^2`$ are disjoint. The published text says so. It has SHA-256 `6fba4ad212f78ce820f029572f55b59d5180d3b823240108c75c6ed1a30693fb`. The other two changes are a sentence that $`G`$ depends on $`\kappa`$ and a shorter remark on the size of $`G`$. No argument changed, and these three sentences were not part of the text that the readers checked.

Session 9 also proposed a variant in which $`G`$ has size $`\kappa^+`$. It is not part of the published text and has not been reviewed.

## The question

The target is Problem 1.20 of T. Krill, [*The Erdős–Pósa property for infinite graphs*](https://arxiv.org/pdf/2411.02561v1#page=5), version 1 of 4 November 2024, the only version on arXiv. It asks for an uncountable cardinal $`\kappa`$ and a graph $`G`$ such that the class of graphs with a topological $`G`$ minor, or the class of graphs with a $`G`$ minor, does not have the κ-Erdős–Pósa property. It also asks whether such a graph exists for every uncountable $`\kappa`$. The proof gives one graph for each $`\kappa`$ that works for both classes. In these classes a branch set may be infinite.

## Earlier work

Krill's paper has graphs without the property for subgraph copies. The proof takes from it the way to glue $`\kappa`$ copies so that any two meet. The labels come from a theorem of Komjáth from 1995, and the step that makes them robust is due to Oporowski. [Section 6 of the proof](https://github.com/1337isnot1337/solved-conjectures/blob/fe984850a70d6dd281aee28f4ea3f6f895b88501/results/krill-minor-class-erdos-posa/PROOF.md#6-earlier-work) says what is new.

On 27 December 2026 we looked for an earlier answer in later arXiv papers, web search, DataCite, Zenodo, Crossref, the Omega repository, Hexagon, Palomar, the OpenAI manuscript index, Left to Solve, formal-conjectures, and public GitHub code and issues. None had one. The one outside repository that cites the paper, `graph-theory-AI/Graph-Theory-LLM-Proofs`, uses only its Theorem 1.12. The paper [arXiv:2612.41025](https://arxiv.org/abs/2612.41025) on tree minors is about finite trees and does not bear on the question. Semantic Scholar listed no paper citing the source. OpenAlex was over its quota and Conjectures.io was unreachable, so neither was checked.

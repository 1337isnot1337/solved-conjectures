# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. At the time of this review there was no external referee report or Lean verification. The [later Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cellular-coarse-structures/FORMALIZATION.md) covers part of the proof.

## Who checked what

Claude wrote the proof. Another Claude session, which had not worked on it, read the text with SHA-256 `c5eaeb56834da0a212d119334e4bb5395a79b61d0f7b1f61bafaaa2cf935dafb` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/3379b8577dca6253fd2611bc11ad4344de9ffad6/research/cellular-coarse-structures/PROOF.md)). It read every proof in Sections 2 to 5 line by line and found no gap. The text published here is the text it read. These points were checked with special care.

- Lemma 5.1, that the graph of branches and matchings has no cycles, including the case in which a cycle uses only one matching of the highest level.
- The construction of a level in Section 5. There are always enough unused components, and the later choices do not disturb the earlier ones.
- Lemma 5.4, the bound $`2^k`$ on the part of a component that is reached, and the step from there to bounded classes.
- Both cases of Lemma 2.1, the lower bound for the maxima in Section 3, and Lemma 4.1.

The reader did not check the results quoted from other papers. The author then compared these with the sources.

| Quoted result | Source |
| --- | --- |
| Interval partitions and $`\mathfrak d`$ | Blass, *Combinatorial cardinal characteristics of the continuum*, Theorem 2.10 |
| No rapid ultrafilter in Laver's model | Miller, [*There are no Q-points in Laver's model for the Borel conjecture*](https://doi.org/10.1090/S0002-9939-1980-0548093-2), Theorem 5. Miller calls rapid ultrafilters semi-Q-points. |
| Lower bound $`\mathfrak b`$ for the weight | Banakh, [*Small uncountable cardinals in large-scale topology*](https://arxiv.org/abs/2002.08800v7), Lemma 4.3 |
| Uncountable weight, perturbations by ultrafilters, and the results that need extra hypotheses | The same paper, Propositions 2.6, 2.15 and 2.16, Theorem 5.2 and Corollary 5.10 |
| $`\Delta=\mathrm{non}(\mathcal M)`$ | Brech, Brendle and Telles, [*Density cardinals*](https://arxiv.org/abs/2410.21102), Theorem 13 and Corollary 14 |

The proof credits Lemma 2.1 to P. Simon. We did not see his original text. The lemma is proved here in full.

## The question

The targets are Problems 2.7 to 2.10 on [page 6 and the following pages](https://arxiv.org/pdf/2004.01979v5#page=6) of the paper of Banakh and Protasov. Problem 2.9 has two parts. It asks whether large cellular locally finite structures exist in ZFC, and if so whether their least weight is $`\mathfrak d`$. Since the first answer is no, the second part does not arise.

## Earlier work

We found no earlier answer to any of the four problems. Three statements that hold under the continuum hypothesis were formalized by Codex under Deklan Webster’s direction on 20 December 2026 in [topology-by-example](https://github.com/DRMacIver/topology-by-example/blob/492483eacfb0bdf7a19e9bb6c7b13e0104f139bc/lean/TopologyByExample/OpenProblems/Resolved/CellularCoarseCH.lean). They are the existence in Problem 2.7, the equality in Problem 2.10, and that the least weight in Problem 2.8 is not below the continuum. The records there say that the unconditional questions, and the consistency asked for in Problem 2.8, remain open.

On 27 December 2026 we searched arXiv, the papers that cite the two sources in Semantic Scholar, Crossref, DataCite with Zenodo, web search, public GitHub issues, commits and code, the open problem records of topology-by-example, Hexagon, Palomar, the OpenAI manuscript index, open-math-agents, unsolved-science, the Omega repository, Principia Math and the kiwi collection.

**Limits.** GitHub code search for the number of Banakh's paper and OpenAlex were over their request limits and were not searched. A bounded search cannot prove that no other solution exists.

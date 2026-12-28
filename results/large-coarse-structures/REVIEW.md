# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Another Claude session, which had not worked on it, read the whole text with SHA-256 `489877e73988e563190386b8c45417d205f8c056c649793ba68ad9d3dd5d80ce` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/65f8aea0f8cc88782bd17ae58509d651ddfa5d27/research/large-coarse-structures/PROOF.md)) and found no gap. It checked these points step by step.

- Sections 2 and 3: the decreasing dense open families, Lemma 3.3, the unions at limit steps and the choice of $`M_1`$.
- Section 4: tails of branches and both cases of Lemma 4.1.
- Section 5: there are fewer than $`\mathfrak h`$ dense open conditions, and all parts of Lemma 5.3.
- Proposition 6.1, including the case that the continuum is singular.
- Sections 7 and 8: the base property, the orbit computation and the final count.

The text published here (SHA-256 `32e04935fdb00e4846ec731c604febf96569a63c6e6ac344d3fb59bf1b7aba48`) differs in two sentences. In the choice of $`M_1`$, "We may assume that no" is now "Then no", as the reader suggested. After Theorem 1 there is a pointer to a shorter proof of the consequence for Problem 2.11.

The reader did not check the standard facts on $`\mathfrak h`$ beyond the short arguments in the text.

## The question

The target is Problem 6.16 of T. Banakh, [*Small uncountable cardinals in large-scale topology*](https://arxiv.org/abs/2002.08800v7). The reader compared the definitions, the problem, and Corollaries 6.13 and 6.15 with this source, and Problem 2.11 and Remark 2.12 with [the problem list of Banakh and Protasov](https://arxiv.org/pdf/2004.01979v5#page=7).

## Earlier work

We found no earlier answer. On 27 December 2026 we searched arXiv, the papers that cite the sources in Semantic Scholar, Crossref, DataCite with Zenodo, web search, public GitHub issues and commits, the solution records of topology-by-example, Hexagon, Palomar, the OpenAI manuscript index, open-math-agents, unsolved-science, the Omega repository, Principia Math, the Infinilux and wispiANt repositories and the kiwi collection.

**Limits.** GitHub code search and OpenAlex were over their request limits for most of the day and were searched only in part. A bounded search cannot prove that no other solution exists.

# Lambie-Hanson and Soukup’s maximal triangle-free colourings

OpenAI Codex and Cinna Davis · 27 December 2026

**A maximal triangle-free colouring can have fewer vertices than there are real numbers.** Starting from a model of CH we construct one on $`\omega_1`$ and add $`\aleph_2`$ Sacks reals. The colouring remains maximal, and every uncountable set of vertices contains an odd cycle of one colour.

The edges of a complete graph have natural-number colours. Triangle-free means no three vertices have all three edges the same colour. Maximal means that however one colours the edges to one new vertex, there will be a monochromatic triangle. Every pair of old vertices must already have a colour.

The [2022 Winter School question](https://www.winterschool.eu/files/1311-Problem_Session.pdf#page=2) asks how small a maximal example can be. Write $`m`$ for the minimum number of vertices. We prove

```math
\mathrm{cov}(\mathcal M)\le m\le 2^{\aleph_0},
```

where the lower bound is the minimum number of meagre sets covering Baire space. Martin’s axiom gives $`m=2^{\aleph_0}`$. The [Sacks construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/maximal-triangle-free-colourings/SACKS.md) gives $`m=\aleph_1\lt 2^{\aleph_0}`$ consistently, answering the strict-inequality question. These results leave open an identification of $`m`$ in every model.

## Three questions about the first uncountable cardinal

The [countable-centre argument and the CH constructions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/maximal-triangle-free-colourings/COLUMNS.md) answer [Problems 5.3–5.5 of Lambie-Hanson and Soukup](https://arxiv.org/pdf/2002.02480v2#page=15).

* **5.3.** Existence on $`\omega_1`$ is independent of ZFC, relative to consistency. Under CH the colouring on binary reals by the first differing bit already works.
* **5.4.** Yes. Under CH we can also forbid a binary representation on every uncountable subset. Such a representation labels each vertex by a binary sequence so that an edge of colour $`n`$ joins vertices with different $`n`$-th bits. It exists exactly when each colour graph is bipartite. In our CH example each vertex has at most three earlier neighbours of any one colour. For maximality alone two suffice, and one is impossible.
* **5.5.** No. Under $`\mathrm{MA}_{\aleph_1}`$ any triangle-free colouring on $`\aleph_1`$ vertices extends. This applies to all continuous and Borel examples in the question.

The proof below the continuum has to rule out new ways of colouring the edges to an extra vertex, including ones that become available only after forcing. At each finite step it chooses witnesses for every branch under consideration, with two more places available to obstruct a proposed binary representation. Before forcing one can prescribe any bound $`b(n)\ge3`$ tending to infinity on the number of earlier neighbours of colour $`n`$.

**Verification.** Two independent OpenAI Codex readers checked the first paper and three checked the second. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/maximal-triangle-free-colourings/REVIEW.md) identifies both versions. The [source notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/maximal-triangle-free-colourings/SOURCES.md) compare earlier results and list the forcing inputs. Both are written proofs.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the bounds in Theorem 1 without extra hypotheses and the construction in Theorem 2 under CH. The extension result for Problem 5.5 assumes $`\aleph_1\lt\mathrm{cov}(\mathcal M)`$. The Sacks model and the consistency statements remain outside Lean.

[Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/3133) · [Reviewed research versions](https://github.com/1337isnot1337/solved-conjectures/tree/47f28f937ff5d5fd6cdfdee3e668556f03a35c5e/research/maximal-triangle-free-colourings)

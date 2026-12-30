# Review and sources for the questions on multi-word-representability

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3291)

## Exact target

Benny George Kenkireth, Gopalan Sajith and Sreyas Sasidharan, *On graph products and multi-word-representability*, [arXiv:2603.29629v6](https://arxiv.org/abs/2603.29629v6), 12 November 2026. Questions 1, 2, 3 and 4 are stated in Sections 5 and 8 and repeated in the closing section.

- **Question 1** asks for the exact value of $`\mu(G_1\circ G_2)`$ when $`c(G_2)>\max\{\mu(G_1),\mu(G_2)\}`$ and then asks three yes/no questions for a maximum of at least two. The three questions are answered. The proof also shows that $`\mu(G_1)`$, $`\mu(G_2)`$ and $`c(G_2)`$ do not determine the value. A description by other invariants is not given.
- **Questions 2, 3 and 4** are answered in full.

The source writes $`\mathrm{cov}_{\mathrm{comp}}(G)`$ for the number called $`c(G)`$ here.

## What was already known

- Question 2 follows from published results. Hefty, Horn, Muir and Owens, [Electron. J. Combin. 31(4) (2024), P4.2](https://doi.org/10.37236/12806), Theorem 6, gives graphs of every girth that are not word-representable. A minimal non-word-representable induced subgraph then has large chromatic number and no triangle. The source does not mention this, and we found no text that draws the conclusion.
- It was known that $`\mu`$ is unbounded. The source cites a lower bound of order $`\log\log n`$ for some graphs on $`n`$ vertices, from Hefty, Horn, Muir and Owens, J. Combin. Theory Ser. A 223 (2026), 106215.
- The bounds for $`\mu(G_1\circ G_2)`$ and $`\mu(G_1\odot G_2)`$ are Theorems 14, 15 and 21 of the source.
- The Hasse diagrams with small independence number are due to Suk and Tomon, [Bull. Lond. Math. Soc. 53 (2021), 747–758](https://doi.org/10.1112/blms.12457).
- The comparability of neighbourhoods is due to Kitaev and Pyatkin. The equivalence with semi-transitive orientations is due to Halldórsson, Kitaev and Pyatkin.

## Proof review

The reviewed proof has SHA-256 `7f905af1e2387abf430445637346fbe65973b9ebc7e5c5d0ac52aaed8fc26891`. The readers are AI sessions that took no part in the work. They read the text without running code.

- **Section 3 (Theorem 1)** was read in full by two OpenAI Codex sessions and one Claude session. They checked both applications of the sparseness bound, the probability estimates, the cleaning of the layers, the growth step, the closing edge and the passage to a critical subgraph. None found a gap.
- **Sections 2 and 4 (Theorem 2 and Corollary 3)** were read in full by all three sessions, separately. They checked the maximal choice in Lemma A for overlapping coverings, the thresholds in the induction, all three constructions for Question 1, the answers to Questions 3 and 4 and the corona product. None found a gap.
- All three sessions had also passed an earlier version of Sections 2 and 4. It treated only coverings by two graphs and answered part three of Question 1 only for $`\mu(G_2)=1`$. The Claude session pointed out this limit, and the general Theorem 2 removes it.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) after the reviewed version of the text was written.

## Search for earlier answers

No earlier answer was found on 27 December 2026. The search covered arXiv, Zenodo, Crossref, general web search, GitHub code by arXiv number and by title terms, GitHub issues, a shared index of AI result collections, and both branches, issues and pull requests of this repository. Semantic Scholar lists no paper that cites the source. Two Zenodo preprints by Henriksson from December 2026 treat forbidden subgraphs and planar graphs. They do not consider coverings or products.

**Limits.** OpenAlex refused our query because of a daily limit. A bounded search cannot prove that no other solution exists.

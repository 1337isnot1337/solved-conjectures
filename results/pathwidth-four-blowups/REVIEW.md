# Review and sources for the bounded pathwidth theorem

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3220)

## Exact target

[Marc Distel, Vida Dujmović, David Eppstein, Robert Hickingbotham, Gwenaël Joret, Piotr Micek, Pat Morin, Michał Seweryn and David Wood, *Product structure extension of the Alon–Seymour–Thomas theorem*, Section 5](https://arxiv.org/pdf/2212.08739#page=15), published in the SIAM Journal on Discrete Mathematics (2024). It is the second open problem there. [Section 1.4 of a later paper](https://arxiv.org/abs/2407.05936) by six authors restates it.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/PROOF.md) answers the question positively for every proper minor-closed class, with $`k=4`$.

## Proof review

Claude wrote the proof. Three readers who did not develop it, two OpenAI Codex sessions and another Claude session, each read all of Lemmas 1 to 3 and the final construction. They read the version with SHA-256 `933c3f609bc9dd49dbb7bd847f544cf01406ab00f585f57f05ddcbbe97afeb56` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/cc92032649519a3a69f030a6b1dfb5c5fb22ab7b/research/distel-bounded-pathwidth-blowups/PROOF.md)). All three passed it and found no gap. They checked these points.

- The covering, area and Cauchy–Schwarz estimates in the planar case of Lemma 2, and both halves of the balance condition.
- The two results taken from [Kelner, Lee, Price and Teng](https://arxiv.org/pdf/1008.3594), including the normalization of the weights, the constant obtained from the proof of their Theorem 5.1 and the change from path weight to path length.
- In Lemma 3, the bounds on both overlapping parts, the change of $`g`$ along all types of edges, every case of (i) and (ii), and the recursive constants.
- The choice of parameters in Section 3, the use of the fan theorem on the slabs and the path decomposition with bags of five vertices.
- The quotation of the question.

After these readings four passages were changed as the readers suggested. The proof now says why a theorem for graphs without a $`K_{h,h}`$ minor applies, and it gives the right page for that theorem. Remark 1 states its range. Remark 3 now has a precise example with a short argument. The lemmas, the theorem and their proofs are otherwise unchanged.

A [program](https://github.com/1337isnot1337/solved-conjectures/blob/cc92032649519a3a69f030a6b1dfb5c5fb22ab7b/research/distel-bounded-pathwidth-blowups/check_sweep.py) ran the recursion of Lemma 3 on square grids with up to 1.44 million vertices. The function changed by at most one along every edge and the separators and balance were as stated. The proof does not depend on this run.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added after these reviews.

## Earlier work

- [Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood](https://arxiv.org/abs/2212.08739) proved the statement with treewidth at most four in place of bounded pathwidth, and with treewidth two for some classes.
- [Distel, Dujmović, Joret, Micek, Morin and Wood, version 3](https://arxiv.org/abs/2407.05936v3) give a fan with parts of order $`O(\sqrt n\log^2 n)`$. [Distel’s separate preprint](https://arxiv.org/abs/2409.13248) answers the question about extending the planar bound to excluded minors. The last step of the proof applies their theorem.
- [Distel](https://arxiv.org/abs/2510.09063) lowered the treewidth to three for all proper minor-closed classes. A [December 2026 preprint](https://arxiv.org/abs/2612.21399) reaches treewidth two for graphs without a $`K_5`$ minor. Graphs of bounded treewidth can have unbounded pathwidth, so neither result answers the question.
- The tools are circle packings, the spreading weights of Kelner, Lee, Price and Teng, and the padded partitions of Klein, Plotkin and Rao.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered papers citing the two source papers, arXiv listings through December 2026, the publication pages of four of the authors, DataCite (which includes Zenodo and figshare), Hexagon, the Omega tracker, open-math-agents, OpenAI’s manuscript index, GitHub, MathOverflow, general web search, and both branches and the issues of this repository.

**Limits.** Social media and some preprint servers were reached only through general web search. A bounded search cannot prove that no other solution exists.

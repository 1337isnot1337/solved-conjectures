# Eze–Jajcay BB3 and the fixed-degree Moore bounds

[Proof](PROOF.md) · [Commuting matrices](TREES.md) · [Atoms of polynomial matrix laws](POLYNOMIALS.md) · [Review and sources](REVIEW.md) · [Finite checks](check.py) · [Issue 1543](https://github.com/1337isnot1337/solved-conjectures/issues/1543)

**Can a regular graph stay within a constant of the Moore bound along an infinite sequence of girths?** For every fixed degree at least three, the answer is **no**. This resolves [Eze and Jajcay's BB3, p. 142](https://ejgta.org/index.php/ejgta/article/download/2325/pdf_352#page=4). The proof covers both parities and applies with just a minimum degree bound.

The same argument gives the fixed-degree analogue for diameter. As the diameter grows, the largest possible order of a graph of maximum degree $`d\ge3`$ falls short of the Moore bound by a number tending to infinity. The analogous gap from the sharper bipartite bound tends to infinity too.

A bounded gap would concentrate the adjacency eigenvalues into narrow intervals with unequal masses. A second integer matrix records the error in the counts of short walks. In a local limit its action between regular trees reduces to distance polynomials and tree isomorphisms. This determines how large eigenvalue multiplicities could vary between intervals. Equal multiplicities of conjugate eigenvalues violate that variation. An integer product then rules out the remaining spectrum.

The proof gives divergence without a rate. The earlier [BB2 progression result](https://github.com/1337isnot1337/solved-conjectures/tree/a34e6f2b21f4a147a00b12db591a28bdfe6f6956/research/bermond-bollobas-cages) gives an exponential bound on selected even girths.

**Verification.** Self-checked written argument and finite consistency checks. No independent review, external refereeing or Lean formalization.

If you use this result, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/) and the [specific proof](PROOF.md), including the [tree lemma](TREES.md) or [polynomial lemma](POLYNOMIALS.md) when relevant. Please credit [Eze and Jajcay](https://doi.org/10.5614/ejgta.2026.14.1.9) for the question. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

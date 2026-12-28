# Review and sources for the independence degeneracy of fractionally tree-α-fragile classes

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3481)

## Exact target

Clément Dallard, Martin Milanič, Andrea Munaro and Shizhou Yang, “Layered tree-independence number and clique-based separators”, [arXiv 2506.12424](https://arxiv.org/abs/2506.12424), 14 June 2025.

> Conjecture 1.4. Every fractionally tree-α-fragile graph class has bounded independence degeneracy.

> Question 7.3. Do g-map graphs have bounded clique cover degeneracy?

The definitions of a general cover, of fractional fragility, of both degeneracies and of map graphs in the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-alpha-fragile-independence-degeneracy/PROOF.md) agree with those of the paper. The Theorem and its Corollary prove Conjecture 1.4. Proposition 3 answers Question 7.3.

## Proof review

Claude wrote the proof. Two sessions that did not take part in developing it, one of Claude and one of OpenAI Codex, read all sections on 27 December 2026 and compared the definitions and both questions with the source. Both approved [research commit 7ffaf49e](https://github.com/1337isnot1337/solved-conjectures/blob/7ffaf49e16e709a397f13c240842e792fd489f36/research/tree-alpha-fragile-independence-degeneracy/PROOF.md), Git blob `a762106da6424dc09c709020da3b2d92e910f444`. Neither found a gap. They checked these points.

- Lemma 1 when two highest nodes have the same distance from the root.
- The count of exits in Lemma 2, in particular the leaf count (2) and why a node is charged at most $`k`$ times.
- Why all vertices of the set $`P`$ in step 3 lie in one bag, also when the sets of neighbors overlap.
- The averaging over the members of the cover, for induced subgraphs, and the final arithmetic.
- In Section 4, the replacement of points with two or three nations by edges, both forms of Euler’s formula, the lower bound from the genus of $`K_{d,d}`$ and the constants in Corollary 4.

One reader wrote a separate program. It tested the size of the sets $`S_v`$, inequality (1), the bag weight and the final inequality on 4,000 random tree decompositions with at most 16 vertices and found no violation. The readers did not check Ringel’s papers.

The text here differs from that version in two places. The line with authors and date is new, and the bound in the Theorem is part of the sentence instead of a separate formula.

There is no external refereeing. A [Lean formalization](FORMALIZATION.md) was added later.

## Computation

The proof does not depend on computation. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-alpha-fragile-independence-degeneracy/check.py) builds random graphs with a tree decomposition and tests every counting step of Lemma 2. With its default settings it checked 10,000 instances in about 15 seconds and found no violation. In 4,152 of them some set $`S_v`$ was not empty, and 8,326 had an exit in $`U`$. The largest bag weight was exactly $`k^2`$, so step 3 of the lemma cannot be improved in general. Two controls with bounds that are too small were rejected, as they should be. Section 4 was not tested by computation.

## Results used

- Section 4 uses the genus of complete bipartite graphs, due to Ringel, and Euler’s formula.
- Corollary 4 uses Corollary 3.6 and the proof of Proposition 5.1 of [Dallard and coauthors](https://arxiv.org/abs/2506.12424). They also observed that a positive answer to Question 7.3 gives such separators.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite, general web search, an index of public collections of claimed solutions, and both branches and the issues of this repository. No answer to Conjecture 1.4 or Question 7.3 was found.

- Dallard and coauthors prove the conjecture for several classes. They also show that every fractionally tree-α-fragile class has degeneracy bounded by a polynomial in the clique number.
- [Munaro](https://arxiv.org/abs/2609.24684) answered Questions 1.2 and 7.2 of the paper in September 2026. That paper does not mention Conjecture 1.4 or Question 7.3.
- [Bläsius, Dohse, Haun and Merker](https://arxiv.org/abs/2603.18997) answered Question 7.1 in March 2026.

A result that uses other words for the same questions could have been missed.

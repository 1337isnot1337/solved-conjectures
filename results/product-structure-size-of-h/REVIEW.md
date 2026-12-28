# Review and sources for the size of H in planar product structure

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3567)

## Exact target

Kevin Hendrey and David R. Wood, *Short Paths in the Planar Graph Product Structure Theorem*, [arXiv 2502.01927](https://arxiv.org/abs/2502.01927), 2025. [Conjecture 27 on page 18](https://arxiv.org/pdf/2502.01927#page=18) asks for one constant $`c`$ that works for all $`n,k,b`$ with $`n\le kb`$, with a planar graph $`H`$ of treewidth at most $`3`$ on at most $`b`$ vertices and a path with at most $`k`$ vertices.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/product-structure-size-of-h/PROOF.md) shows that no constant $`c`$ works. The counterexamples are trees. The proof uses neither the bound on the length of the path nor the treewidth of $`H`$. The smallest possible order of $`|V(H)|`$ as a function of the path-partition-width is not determined.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `b065f91a4523e20bde3d8b10a4e192d8fd1c9359d555e71f87f26663f55e61eb` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/3b25faf4516ca9d9fc336106a9b1e0fc9cc619e4/research/product-structure-size-of-h/PROOF.md)), compared every quantifier with the source, and passed it. It checked these points.

- The tree has at most $`mb`$ vertices and a path-partition of width at most $`b`$.
- The hubs at one root use at most three layers of the path and at most $`c`$ copies for each vertex of $`H`$ in each layer, and the same count holds for a hub and its leaves.
- The rounding in the number of leaves, the sum over the dyadic scales, and the constants $`36`$, $`72`$, $`504`$ and $`252`$.
- The conclusion about the question that precedes the conjecture.

The text here is the reviewed text. The [exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/product-structure-size-of-h/check.py) of the tree and of the constants passed. The proof does not depend on them. This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- Hendrey and Wood prove product structure theorems with short paths and state the lower bound $`|V(H)|\ge\mathrm{ppw}(G)/c`$.
- Counting degrees at all dyadic scales is a known argument for graphs that contain all trees of a given order. See [Chung and Graham](https://doi.org/10.1112/jlms/s2-27.2.203).

## Search for earlier resolutions

Claude and a separate Claude session each searched for an earlier answer and found none. The searches covered the three papers that Semantic Scholar lists as citing the source, the text of four later papers on product structure, arXiv, DataCite (which includes Zenodo and figshare), general web search, several public collections of AI-written proofs, and the issues of this repository. Of the four later papers, only [work on treewidth 3 in the product structure theorem](https://arxiv.org/abs/2611.24544) cites the source, and it does not mention Conjecture 27.

**Limits.** GitHub code search was rate limited. A bounded search cannot prove that no other solution exists.

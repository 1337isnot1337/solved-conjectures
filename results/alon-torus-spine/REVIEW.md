# Review and sources for Alon’s question on eliminating cycles in the torus

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3429)

## Exact target

- [N. Alon, *Economical elimination of cycles in the torus*](https://web.math.princeton.edu/~nalon/PDFS/torusone1.pdf), Combinatorics, Probability and Computing 18 (2009), 619–627, [doi 10.1017/S0963548309009997](https://doi.org/10.1017/S0963548309009997). Theorem 1 deletes a fraction $`O(\log d/m)`$ of the vertices of the torus $`G(m,d)`$ with cycles of length $`2m`$. The first remark of Section 5 asks: "It will be interesting to decide if the size of the smallest spine in $`G(m,d)`$ is in fact upper bounded by an absolute constant times $`(2m)^{d-1}`$."
- The problem comes from [B. Bollobás, G. Kindler, I. Leader and R. O'Donnell, *Eliminating cycles in the discrete torus*](https://www.cs.cmu.edu/~odonnell/papers/eliminating-cycles.pdf), Algorithmica 50 (2008), 446–454. They proved the upper bound $`d^{\log_2(3/2)}m^{d-1}`$ and solved the case $`d=2`$. [N. Alon and B. Klartag](https://arxiv.org/abs/0809.3169) improved the bound to $`2\pi\sqrt d\,m^{d-1}`$.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-torus-spine/PROOF.md) shows that no absolute constant is enough. This answers the question as stated.

## Proof review

One Claude Opus 5.6 session wrote the proof. Two sessions that took no part in writing it read it in full on 27 December 2026, one Claude Opus 5.6 session and one OpenAI Codex session. Both read [research commit cf730907](https://github.com/1337isnot1337/solved-conjectures/blob/cf730907a2befc92a584ea0509c17f6e80968e3e/research/alon-torus-spine-constant/PROOF.md), Git blob `9e1cca78b4a640b6cdc4e9bcc52d0d14f8d305c6`. Both passed Theorem 1, the lower bound in Corollary 2 and the answer to Alon's question, and compared the question with the paper. They checked these points.

- The $`2d+1`$ disjoint translates in Proposition 3.
- The lifting of the components, also for $`m=3`$.
- Inequality (c), the level sets, and the bound of two lifts for each vertex.
- The path argument with a uniformly random vertex, the constant $`24/5`$ and the final algebra.
- The choice of $`d'`$ in Corollary 2.

They asked for three changes outside the main argument.

- Alon states his theorem for even side lengths. Corollary 2 now contains a short argument for odd side lengths, which both readers proposed.
- The upper bound needs $`d\ge2`$, because $`\log1=0`$.
- A remark claimed that the set in Alon's Lemma 2 has the smallest possible boundary up to a constant. This does not follow from Proposition 3 when the boundary is counted in the torus. The remark was removed.

Both readers then checked the changed passages in the current version, Git blob `fbd62acebb2d2b83342abaaf3a092f3f27b4bbde`, and passed it. The Codex reader also read Steps 1–3 again.

A third session, also Claude, had read the first version in full and passed it as well. Its remarks concerned the same passages, and the current version covers them.

The readers took the inequality of Plünnecke and Petridis as given and did not search for earlier work. There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Numerical test

The proof does not depend on computation. A [small program](https://github.com/1337isnot1337/solved-conjectures/blob/6023c6ae2d63571cca2e506d0711141d9dd26c46/research/alon-torus-spine-constant/test.py) builds vertex spines (coordinate walls, walls with random extra vertices, and a thinned version) and evaluates the smoothed function on them. For $`(m,d)=(8,2),(15,2),(12,3)`$ inequalities (c), (1) and (2) and the bound of Theorem 1 held for all three kinds. For $`(5,2)`$ and $`(4,3)`$ the smoothed function never exceeds $`\frac12`$, so these sizes test only (c) and the bound of Theorem 1, which also held.

## Results used

- [G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507), Combinatorica 32 (2012), 721–733. Everything else in the lower bound is self-contained.
- Alon's upper bound is used only for the statement about the exact order.

## Earlier work

Searches on 27 December 2026 found no lower bound that grows with $`d`$ and no answer to the question. They covered these places.

- The papers that Semantic Scholar lists as citing Alon and Klartag, and the OpenAlex entries of the three papers above. We opened [Avvakumov and Nabutovsky](https://arxiv.org/abs/2402.07810), [Naor and Regev](https://arxiv.org/abs/2301.02862) and [Rounding via Low Dimensional Embeddings](https://arxiv.org/abs/2211.09729). None of them treats this graph.
- DataCite with Zenodo and arXiv records, the newest arXiv abstracts on the discrete torus, and general web search.
- The collections of Kiwi, OpenAI and Hexagon, the Palomar registry, the issues of the Omega Institute tracker and of `formal-conjectures`, GitHub code search for the title of Alon's paper, and both branches and the issues of this repository.
- Added later the same day: the full text of the Kiwi collection with its archive and branches, the Yachi branches, and the indexed catalogue of `wispiANt/lean-proofs`.

[B. Barber and J. Erde](https://arxiv.org/abs/1707.04411) use sumset estimates for vertex isoperimetry on $`\mathbb Z^d`$. They do not consider sets that are disjoint from their translates. Zenodo's own search refused our requests, and a code search inside the `shalunov/math` collection hit a rate limit. A result that uses other words for the same question could have been missed.

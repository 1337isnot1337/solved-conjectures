# Review of the rigidity theorem for random graphs

## Exact question

M. Krivelevich, A. Lew and P. Michaeli, *Rigid partitions: from high connectivity to random graphs*, [arXiv:2311.14451v2](https://arxiv.org/pdf/2311.14451v2), 12 December 2023.

[Conjecture 1.11, page 6](https://arxiv.org/pdf/2311.14451v2#page=6): "For every p = ω(log n/n), G ∼ G(n, p) is whp d-rigid for d = (1−o(1))(1−√(1−p))n."

[Peled and Peleg, version 2 of 4 October 2026, pages 13 and 14](https://arxiv.org/pdf/2412.13127v2#page=13), list the sharp form for $`\Omega(n^{-1/2})\le p\lt1`$ and the constant for $`G(n,\frac12)`$ as open.

| Question | Status here |
| --- | --- |
| Conjecture 1.11 | Proved for all $`p`$ with $`\frac{np}{\log n}\to\infty`$. The bound for every fixed $`\varepsilon`$ gives the form with $`o(1)`$ by a diagonal argument |
| The constant for $`G(n,\frac12)`$ | $`1-\frac1{\sqrt2}`$ |
| The stronger conjecture of Peled and Peleg that above their threshold only the exact number of edges matters | Open |

The proof uses statement (ii) of the theorem on [complements of bounded-degree graphs](../bounded-degree-complement-rigidity/PROOF.md), which has its own [review](../bounded-degree-complement-rigidity/REVIEW.md), and the Aldous–Hoover theorem.

## Mathematical readings

One session of OpenAI Codex and two Claude sessions that had no part in the argument read the whole [proof](PROOF.md), and also the part of the companion paper that it uses.

The Codex session found one error in the first version. Fact 2 stated an upper bound for the rank increase at a new vertex for all graphs, and it holds only for complete graphs. The proof used it only for complete graphs. The text was corrected, and the equality case of an inequality in Section 3 is now proved. All three sessions then passed the published version, SHA-256 `92abedfe03914d7cc15867cfd91455fae1ae10101abc73d82703227583af3288`.

The readings covered:

- the reduction to constant $`p`$ and to $`p\to0`$, and the coupling with a sequence of random edges,
- Lemmas 3 to 5 with their constants,
- the block inequality, the limit of the closures and the argument with many copies (Lemma 6 and Proposition 7),
- identity (4.1) and the absorption step for constant $`p`$,
- the Chernoff bound against $`2^n`$ sets, the growth of the core and the number of edges used for $`p\to0`$.

One reader also tested identity (4.1) on 60 random cases with 5 to 9 vertices.

These are internal readings. There is no external referee report. A complete [Lean formalization](FORMALIZATION.md) was added later. The readers did not check the quoted theorem of Jordán on global rigidity. It is used only for the remark after Theorem 1.

## Finite check

[check_random.py](check_random.py), SHA-256 `13450fed606d97b63be92186e0fe7f69103b56ec713a78d80c9dbe82780113d4`, passed on 27 December 2026.

- It confirms identity (4.1) on 49 graphs and the block inequality on 15 patterns, by exact ranks modulo a prime.
- It compares the rank of random patterns with the limit in Proposition 7.
- It confirms that six sample graphs with up to 30 vertices are rigid in 0.8 times the largest dimension that the edge count allows.

The theorem is asymptotic, and the script does not prove it.

## Search for earlier results, 27 December 2026

No earlier proof of Conjecture 1.11 was found.

- **Preprints and deposits.** arXiv, and DataCite with Zenodo, by title, authors, arXiv numbers and the terms *rigidity* and *random graph*. [Peled and Peleg](https://arxiv.org/abs/2412.13127v2) prove the case $`p=o(n^{-1/2})`$. [Jordán, Liu and Villányi](https://arxiv.org/abs/2510.25689) give $`\frac7{32}n`$ for $`p=\frac12`$. A [paper of Peled from May 2026](https://arxiv.org/abs/2605.25711) treats fixed dimensions.
- **Citing papers.** OpenAlex listed none that proves the conjecture.
- **Catalogues.** Hexagon, Palomar, the OpenAI manuscript index, the list of files of formal-conjectures, and GitHub repositories and issues.
- **Web search.** Two searches for the statement.
- **This repository.** Both branches, issues and pull requests.
- **Not checked.** GitHub code search was rate limited. The results page of conjectures.io did not answer.

These searches cannot show that every relevant source was indexed.

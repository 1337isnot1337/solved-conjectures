# Review of the theorem on codegree and rigidity

## Exact question

M. Krivelevich, A. Lew and P. Michaeli, *Combinatorial sufficient conditions for graph rigidity and applications to random graphs*, [arXiv:2602.23713v1](https://arxiv.org/pdf/2602.23713v1), 27 February 2026.

[Section 8.3, page 20](https://arxiv.org/pdf/2602.23713v1#page=20): "Is there an absolute constant c > 0, such that for every k ≥ 1, every graph G with minimum codegree at least k is ⌊ck⌋-rigid?"

[Theorem 1.4, page 3](https://arxiv.org/pdf/2602.23713v1#page=3), of the same paper gives $`\lfloor\frac k{40}\rfloor`$-rigidity if $`n`$ is large and $`k\ge65\log n`$.

| Question | Status here |
| --- | --- |
| Is there an absolute constant $`c\gt0`$? | Yes, $`c=\frac1{16}`$ for all $`k`$ and $`n`$ |
| Rigidity in dimension $`k`$ itself | Proved for $`n\ge k^3`$. False in general, for example for 14 vertices and $`k=10`$ |
| The best constant $`c`$ | Open, between $`\frac1{16}`$ and $`\frac{27}{32}`$ |
| The smallest $`n`$ for rigidity in dimension $`k`$ | Open, between about $`2.6k`$ and $`k^3`$ for large $`k`$ |

## Mathematical readings

One session of OpenAI Codex and two Claude sessions that had no part in the argument read the whole [proof](PROOF.md). All three passed it without corrections, SHA-256 `111b0a09bcdaa0e924f4a9de7f3ecd7d110b21120c1c867df61481c983c0115d`. The published file, SHA-256 `63424cc851a2616faf338acb7c54f404ff8263e3bd4667112d792864dc8724b2`, differs from that version only in the quotation marks around one title in the list of sources.

The readings covered:

- facts (F1) to (F3) on closed graphs,
- the order of the vertices in Step 3, the expected rank increase and the final count,
- the comparison of Theorem 4 with Lemmas 3.1 and 3.2 of Villányi,
- the colouring estimate in Section 4,
- the sharpness examples and the limits in Section 5.

One reader also compared the quoted question and the two theorems used in Section 4 with their sources.

These are internal readings. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later, and it does not assume the published theorems. The theorems of Villányi, of Jordán, Liu and Villányi, and of Krivelevich, Lew and Michaeli are used as published. The theorem of Jordán on global rigidity is used only for Corollary 3.

## Finite check

[check_codegree.py](check_codegree.py), SHA-256 `477bbf2e2f2873240590af1e700d9f48d7c63e7484ed8feb368f1e361959a63a`, passed on 27 December 2026.

- It removes edges at random from complete graphs as long as all codegrees stay at least $`d`$, and confirms that the resulting 136 graphs with $`d\le4`$ are $`d`$-rigid. The ranks are computed modulo a prime, which proves rigidity for these graphs.
- It confirms the two examples for sharpness and for the condition on $`n`$.
- It confirms the union bound of Section 4 in exact integers for $`5\le d\le100`$.

The script does not prove the theorems.

## Search for earlier results, 27 December 2026

No earlier answer was found.

- **Preprints and deposits.** arXiv since February 2026, and DataCite with Zenodo, by title, authors, arXiv number and the terms *codegree* and *rigidity*. A [later paper on expanders](https://arxiv.org/abs/2608.21058) does not treat codegrees.
- **Citing papers.** OpenAlex listed none that answers the question.
- **Catalogues.** Hexagon, Palomar, public collections of solved problems, and GitHub repositories and issues.
- **Web search.** One extended search for the statement.
- **This repository.** Both branches, issues and pull requests.

These searches cannot show that every relevant source was indexed.

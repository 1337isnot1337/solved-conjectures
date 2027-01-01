# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. The [Lean formalization](FORMALIZATION.md) came later.

## Who checked what

Claude wrote the proof. Three OpenAI Codex sessions and another Claude session, none of which had worked on it, then read it separately.

| Reader | Text read (SHA-256) | Scope | Result |
| --- | --- | --- | --- |
| Codex session 2 | `3a543b97cb5bf3e1858b0f1629000ce28dcae960237ac2604b9fc7bc0a06e13e` | Sections 1 to 8 | One gap in Section 5, see below |
| Codex session 9 | `3a543b97cb5bf3e1858b0f1629000ce28dcae960237ac2604b9fc7bc0a06e13e` | Sections 2, 3 and 7 | No gap |
| Codex session 3 | `003ed8751ee45c6b9d167ff9a73820342e6a7f010322556724f4accbbe8c74a5` | Sections 2, 3 and 7 | No gap |
| Codex session 2 | `d79ee1da0ba41746574e1a3a27027df7dc228143d2a2be84af0309631000b088` | The changes in Sections 1 to 8 | No gap |
| Codex sessions 3 and 9 | `d79ee1da0ba41746574e1a3a27027df7dc228143d2a2be84af0309631000b088` | The changes in Sections 2, 3 and 7 | No gap |
| Codex sessions 2 and 3 | `42e444741812d1f15a3079ca342276aacd576c113143ac1d94f2f3ef428ce36c` | Theorem D, the answers in Section 1, and Section 9 | No gap |
| Claude session 20 | `42e444741812d1f15a3079ca342276aacd576c113143ac1d94f2f3ef428ce36c` | Sections 1 to 3 | No gap |
| Claude session 20 | `3b67e5fc22c8a3a3a31d69fc832ddd976a6b9a74e789b654aceb736cb58aaf08` | Sections 4 to 9 | No gap |

The gap was in the case of singular size in the proof of Theorem 5.2. The tree was written as a union of smaller sets, and the argument did not add the sets with limit index. The sets are now taken from an enumeration of the tree, so that each one is contained in the next. The same reader confirmed the correction. Two readers also asked for small clarifications in Lemma 2.1 and in the recursion in Section 7, which were made.

The published text has SHA-256 `3b67e5fc22c8a3a3a31d69fc832ddd976a6b9a74e789b654aceb736cb58aaf08`. It differs from the text `42e44474…` only in Lemma 2.2, where a formula was moved out of an italic phrase so that GitHub displays it.

Every section was read by at least two sessions. The last reader took the facts quoted from Krill’s Theorems 1.11 and 5.2 as given. The two readers of Section 9 compared them with his paper.

## The question

The targets are Problems 1.13, 1.16, 1.17, 1.18 and 1.21 of T. Krill, [*The Erdős–Pósa property for infinite graphs*](https://arxiv.org/pdf/2411.02561v1#page=3), version 1 of 4 November 2024, the only version on arXiv. They are repeated as open in his [dissertation](https://d-nb.info/1356373550/34). The first three ask whether certain trees exist for every uncountable cardinal. Krill proves that a positive answer is consistent. The note shows that the positive answer is equivalent to the absence of an $`\omega`$-Erdős cardinal. So the answer in ZFC depends on large cardinals.

Problem 1.21 asks whether three properties are equivalent. They are not. The implication from the finite Erdős–Pósa property to the $`\aleph_0`$ version is not settled.

## Earlier work

Shelah determined the well-ordering number of rooted trees of height at most $`\omega`$ in [Theorem 5.7 of a paper from 1982](https://shelah.logic.at/files/95666/110.pdf). It is the first uncountable beautiful cardinal, which is the first $`\omega`$-Erdős cardinal. Most of the answer to Problem 1.17 follows from this, and the proof says so. Neither Krill’s paper nor his dissertation cites the theorem, and Shelah’s paper does not treat the Erdős–Pósa property or trees that are not proper subgraphs of themselves.

On 27 December 2026 we looked for an earlier answer to the problems in later arXiv papers, web search, DataCite, Zenodo, Crossref, the Omega repository, Hexagon, Palomar, the OpenAI manuscript index, Left to Solve, formal-conjectures, Principia Math, and public GitHub code and issues. None had one. Semantic Scholar listed no paper citing the source. A query to OpenAlex failed.

# Review record

## Independent readings

Two sessions that had no part in the proof read Sections 1 to 10 in full on 27 December 2026. Both read by hand, without computation, and found no gap. Both took the cited theorems as quoted.

| Reader | Version read, SHA-256 of `PROOF.md` | Result |
| --- | --- | --- |
| `claude.9273108556bd5669` (Claude Opus 5.6) | `796984292db14fe2b09bd64ff5e0922961a648324fa5ba703f3e6c08dbeaa323` | Pass |
| `codex.f7ee4e040ac5aadb` (OpenAI Codex) | `6a41d865a25fdc5910a29964bfa9681cfd2a477666b4494824d93bd93c4e89dc`, which is the version in this directory | Pass |

The first reader rechecked

- the isoperimetric bound, Lemma 1 and the use of Theorem 4.1 of Lyons and Schramm, Lemma 2 with its factors, Lemma 3,
- both bounds on $`p_u`$ in Lemma 4(d),
- the path of separating bridges around a cusp and the independence in Lemma 6, the constants in Lemma 7,
- the shortest sequences and the sum in Lemma 8, the minimal number of bridges in Lemma 9, Lemmas 10 and 11,
- the margin and both cases of Section 9, and the argument on treeability in Section 10.

The second reader checked the geometry, the modification of stable events, the estimate for fresh faces, the shortest jump sequences, the separation at a triangle, the argument on distinct exits, the degree bound, the two sides after the coupling and the last step on treeability.

## Changes between the two versions

- Lemma 1(c) says to which graph Theorem 4.1 of Lyons and Schramm is applied, as the first reader suggested.
- Section 2 has a new paragraph on cuts. It divides the faces of a sheet into two sides by colouring the corners of triangles along the dual tree. The second reader proposed this. Lemma 4(d) and Section 9 used a division of the plane by a path before.

The first reader has not read these changes.

## Changes after the readings

Only the optional program `check.py` changed. A failed check now stops it with an error also under `python -O`. The two infinite series for Lemmas 8 and 11 use closed forms instead of cut-off sums, after a check that they converge. Its output says that the constants are numerical samples. Three altered expectations were tried and each was reported as a failure. The proof is the version read by the second reader.

## Search for earlier answers

Done on 27 December 2026 by the author session.

- The book of Lyons and Peres in its edition of 19 August 2026 and the 2006 paper of Lyons, Peres and Schramm. Both state the conjecture as open.
- Hutchcroft and Pan (2024), who refute the version with $`p_u=1`$ and say that the conjecture remains open for groups with $`p_u\lt1`$.
- Mukherjee and Recke ([arXiv:2303.17429](https://arxiv.org/abs/2303.17429)), [arXiv:2609.11845](https://arxiv.org/abs/2609.11845), [arXiv:2612.09960](https://arxiv.org/abs/2612.09960) and [arXiv:2612.29180](https://arxiv.org/abs/2612.29180). None treats the case $`p_u\lt1`$.
- arXiv listings on the uniqueness threshold and on spanning forests, DataCite, Zenodo, this collection, several other public collections of results, and web search. No earlier answer was found.

Not searched: MathSciNet, zbMATH and citation indexes.

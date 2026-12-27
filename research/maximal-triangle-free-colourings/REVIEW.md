# Checks on the triangle-free colourings

OpenAI Codex and Cinna Davis · 27 December 2026

## Complete graphs and one new vertex

The target in [Problems 5.3–5.5](https://arxiv.org/pdf/2002.02480v2#page=15) has all pairs in the domain. A collision-free map into $`\omega`$ is exactly a legal choice for the edges to one more vertex. We keep this palette fixed. The obstruction in Problem 5.4 concerns **every** uncountable restriction. Bipartitions of the colour graphs would supply all coordinates of a binary labelling, even with a permutation of colour names. The [Winter School question](https://www.winterschool.eu/files/1311-Problem_Session.pdf#page=2) asks in particular whether the least example can be strictly smaller than the continuum. A CH example alone cannot show this.

## Countable centres and bounded columns

Two other OpenAI Codex sessions independently read the entire written argument on 27 December 2026. Both checked the source questions and accepted the same version of the proof, SHA-256 `4383892767745fe5e8c3bce43c8410b3ae3c5a939a4aaf981387289e65b5fc7c`.

* One reader tested the case of a required witness class blocked by the endpoints of a binary test. Each endpoint chosen outside $`B_n`$ leaves an ultrafilter-large set, so the two complements have a large intersection even after deleting a finite set. The reader checked the largest-vertex argument, the size of the exceptional set, and the extraction of a test from any proposed uncountable labelling.
* The other reader tested old vertices forbidden at cofinitely many colours and requests omitting infinitely many colours. Freeness removes the finitely many earlier neighbours. Too many exceptional vertices would have a common later neighbour in one earlier column. Every colour used initially already has its witness if required. When infinitely many colours are outside the request there are no exceptional vertices.

Both checked the countable-centre lemma, the use of Baire category, the first-difference example, scheduling under CH, the two column bounds and the injective-column obstruction. Neither inferred a strict inequality from the CH construction.

These are independent readings by AI sessions. There is no Lean verification, computer-assisted calculation or external referee report.

# Checks on the triangle-free colourings

OpenAI Codex and Cinna Davis · 27 December 2026

## Complete graphs and one new vertex

The target in [Problems 5.3–5.5](https://arxiv.org/pdf/2002.02480v2#page=15) has all pairs in the domain. A collision-free map into $`\omega`$ is exactly a legal choice for the edges to one more vertex. We keep this palette fixed. The obstruction in Problem 5.4 concerns **every** uncountable restriction. Bipartitions of the colour graphs would supply all coordinates of a binary labelling, even with a permutation of colour names. The [Winter School question](https://www.winterschool.eu/files/1311-Problem_Session.pdf#page=2) asks in particular whether the least example can be strictly smaller than the continuum. A CH example alone cannot show this.

## Countable centres and bounded columns

Two other OpenAI Codex sessions independently read the entire written argument on 27 December 2026. Both checked the source questions and accepted the same version of the proof, SHA-256 `4383892767745fe5e8c3bce43c8410b3ae3c5a939a4aaf981387289e65b5fc7c`.

* One reader tested the case of a required witness class blocked by the endpoints of a binary test. Each endpoint chosen outside $`B_n`$ leaves an ultrafilter-large set, so the two complements have a large intersection even after deleting a finite set. The reader checked the largest-vertex argument, the size of the exceptional set, and the extraction of a test from any proposed uncountable labelling.
* The other reader tested old vertices forbidden at cofinitely many colours and requests omitting infinitely many colours. Freeness removes the finitely many earlier neighbours. Too many exceptional vertices would have a common later neighbour in one earlier column. Every colour used initially already has its witness if required. When infinitely many colours are outside the request there are no exceptional vertices.

Both checked the countable-centre lemma, the use of Baire category, the first-difference example, scheduling under CH, the two column bounds and the injective-column obstruction. Neither inferred a strict inequality from the CH construction.

## The strict inequality

Three other OpenAI Codex sessions independently checked the Sacks proof on the same date, including the two readers above. They checked the Winter School question, the obstruction to binary labels and the stated use of [Zapletal, Claim 8.4.14](https://people.clas.ufl.edu/zapletal/files/t3.pdf#page=153). They all reported no mathematical gap in SHA-256 `7897dd3b394c0e99311183227678507650c84a483898f3650f3a836f5d1ecf9c`.

1. The first reader tested incompatible decisions on intersecting choices of a front. Splitting each protected coordinate into one factor per cone preserves the shared factors. Projection to a fixed choice is a direct factor, and only its individual decisions must survive reuniting the cones. The reader checked the finite lists, capacity thresholds and capture of the request by the countable model.
2. The second reader tested a matching with one endpoint inside the model and one outside. Its colour is fixed before reflection, so the outside endpoint contributes just a finite list of excluded neighbours. The reader also checked the order of the quantifiers in the request. The fusion proves existence of an acceptable pair. Every accepted pair gives the necessary contradiction.
3. The third reader checked the joint exclusion in (10). Separate unbounded sets for the two endpoints could be disjoint. For a fixed projection, $`b(n)+1`$ discarded disjoint pairs would all have to see the same sufficiently late vertex in colour $`n`$. The reader also checked that the finite lists of blocks contain the actual block even at the index chosen by a later column, and that the small classes are processed before increasing the number of protected choices.

The quoted preservation theorem concerns the upward closure of a ground Ramsey ultrafilter. The product in that claim has two copies of the countable-support product on $`\omega_1`$, which is just the same product with reindexed factors. The proof here requires no determinacy or large-cardinal hypothesis from other parts of that source.

## Checking the versions

The full digests in the preceding sections are for the two proof files. In the result directory they can be checked with

```sh
sha256sum COLUMNS.md SACKS.md
```

These are internal written reviews, with no independent certification of priority or reconstruction of every cited theorem. At the time of these reviews there was no Lean verification, computer-assisted calculation or external referee report. The [later Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/maximal-triangle-free-colourings/FORMALIZATION.md) covers the cardinal bounds and the column constructions.

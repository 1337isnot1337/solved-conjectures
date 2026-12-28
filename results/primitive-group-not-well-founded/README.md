# Primitive groups with finite suborbits that are not well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

A group of permutations of an infinite set is *primitive* if it preserves no non-trivial partition of the set, and *subdegree-finite* if all orbits of all point stabilisers are finite. If such a group is also closed, then it is a totally disconnected locally compact group with a maximal subgroup that is compact and open.

Reid introduced a class of *well-founded* locally compact groups. These groups have an ordinal rank, and theorems about them can be proved by induction on the rank. In [Question 1.13](https://arxiv.org/pdf/2108.02952#page=7) Reid asks whether every primitive closed subdegree-finite group is $`\mathcal S`$-well-founded. Reid also asks what happens if the group is in $`\mathcal S`$ and/or one-ended. Here $`\mathcal S`$ is the class of non-discrete, compactly generated, topologically simple, totally disconnected locally compact groups.

**Answer.** No, in all versions of the question. There is one primitive closed subdegree-finite group that lies in $`\mathcal S`$, has exactly one end, and is not $`\mathcal S`$-well-founded.

## Idea of the proof

The group acts on a square complex of nonpositive curvature with three kinds of vertices, and it is primitive on the vertices of the first kind. The surroundings of such a vertex look like the affine plane of order 3, with its 9 points and 12 lines. The surroundings of the other vertices are infinite graphs in which every vertex has 3 or 4 neighbours. On these graphs act infinite groups whose vertex stabilisers are finite and maximal. Such groups exist by small cancellation theory.

*Primitive and simple.* An element of the big group can fix one half of the complex and act non-trivially on the other half. With such elements one shows that every point stabiliser is maximal and that every non-trivial closed normal subgroup is the whole group.

*Not well-founded.* In the affine plane, a map that fixes every point of a line also preserves each parallel line. This leads to a tree inside the complex and to an open subgroup that acts on the tree, where the local actions come from a free product of two cyclic groups of order 6. The simple group that belongs to these local actions is not compactly generated. It has a compactly generated open subgroup in which it appears again as a quotient of a normal subgroup. In a well-founded group the rank would have to drop there. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/primitive-group-not-well-founded/PROOF.md) gives the details.

## Verification

This is a written proof, with no Lean formalization or external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/primitive-group-not-well-founded/AUDIT.md) records the independent internal readings and the search for earlier work.

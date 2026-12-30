# A non-elementary group without nontrivial uniformly recurrent subgroups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

The closed subgroups of a locally compact group $`G`$ form a compact space, on which $`G`$ acts by conjugation. The minimal nonempty closed invariant subsets of this space are called *uniformly recurrent subgroups*. For a nontrivial group, two such sets always exist, the set $`\{1\}`$ and the set $`\{G\}`$.

In [Problem 9.5](https://arxiv.org/pdf/1801.05187#page=8) of their problem list Caprace and Monod ask for a characterisation of the totally disconnected groups that have no others, and then whether these groups are all *elementary*. Elementary groups, introduced by Wesolek, are the second countable ones that can be built from profinite and discrete groups by extensions and increasing unions. Le Boudec and Matte Bon [raise the same question](https://arxiv.org/pdf/1709.06733#page=3).

**Answer to the second question.** No. For every prime $`p\ge5`$ there is a topologically simple group $`S`$ whose only uniformly recurrent subgroups are $`\{1\}`$ and $`\{S\}`$, and which has a closed subgroup with quotient $`\mathrm{SL}_2(\mathbb Q_p)`$. Such a group is not elementary.

The characterisation is not given here. The group $`S`$ is not compactly generated, so the question whether a compactly generated group of this kind has to be discrete stays open.

**Compact subgroups.** [Caprace, Goffer, Lederle and Tsankov, Corollary 1.3](https://arxiv.org/pdf/2210.16297v2#page=2) show that the union of any uniformly recurrent subgroup consisting of compact subgroups lies in a compact normal subgroup. In a noncompact topologically simple group this leaves only the trivial subgroup in the compact case. The construction here also has to rule out proper nontrivial uniformly recurrent subgroups with noncompact members.

## Idea of the proof

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-urs/PROOF.md) builds $`S`$ from $`\mathrm{SL}_2(\mathbb Q_p)`$ by repeated infinite wreath powers whose levels are the dyadic rationals between 0 and 1, as in [the answer to the question on simple elementary groups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/README.md) from the same list.

A proper closed cocompact subgroup of $`S`$ would produce further uniformly recurrent subgroups, so these have to be excluded first. For $`n\ge2`$, every continuous action of the group $`H_n`$ at stage $`n`$ on a compact Hausdorff space is trivial if a compact open subgroup has only finitely many orbits.

Now take a nonempty closed invariant set of subgroups that does not contain the trivial group. All its members meet one compact set that avoids the identity. For each sufficiently large $`n`$, conjugation and commutators give a member $`X_n`$ whose intersection with the open subgroup $`S_n`$ maps onto $`H_n`$. These $`X_n`$ converge to $`S`$, so the closed set contains $`S`$.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem, its numbered steps and Remarks 2 to 4 without assumed results. The proof has no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-urs/AUDIT.md) records the independent internal readings and the search for earlier work.

# An elementary group that is a chief factor of itself

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

A *chief factor* of a topological group is a quotient of two closed normal subgroups with no closed normal subgroup strictly between them. Reid and Wesolek ask in [Question 8.25](https://arxiv.org/pdf/1601.07317#page=48) what happens if one starts with a topologically characteristically simple locally compact second countable group and passes again and again to a chief factor that is not abelian and is *robust*, which means that no chief factor associated with it is compact or quasi-discrete. The process stops at groups that are abelian, elementary of rank at most $`\omega+1`$, or of semisimple type. Does it always stop after finitely many steps? Does it stop if the first group is elementary?

**Answer.** No to both. There is an elementary group $`P`$ of rank greater than $`\omega+1`$, not of semisimple type, with a robust non-abelian chief factor isomorphic to $`P`$ itself. So the sequence $`P,P,P,\dots`$ never stops.

For every $`n`$ there is such a group $`P`$ of rank at least $`\omega^n+2`$. The rank stays the same along the sequence, so this does not contradict the well-ordering of the ranks.

## Idea of the proof

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/elementary-self-chief-factor/PROOF.md) uses infinite wreath powers whose levels are the dyadic rationals between 0 and 1, as in [the answer to Caprace and Monod’s question on simple elementary groups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/README.md).

Putting a copy of the levels inside each level, over and over, gives an order that contains a copy of itself in place of every point. With it one can build a group $`H`$ that is the wreath power $`G`$ of $`H`$ itself, extended by a group that moves the levels. The elements of $`G`$ that act only at one level and below it, modulo those that act strictly below, form a chief factor $`P`$ of $`G`$. This $`P`$ is a restricted product of copies of $`G`$, so it has the same chief factor again.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the main theorem and all three remarks. For the topology comparison in Lemma 1, it treats groups $`A`$ containing $`H_0`$, which covers every use in the construction. The proof has no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/elementary-self-chief-factor/AUDIT.md) records the independent internal readings and the search for earlier work.

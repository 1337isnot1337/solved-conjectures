# A locally compact group that is not well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Reid studies totally disconnected locally compact second countable groups by comparing their compactly generated open subgroups. One such subgroup counts as *much smaller* than another if it is contained in certain characteristic subgroups of the larger one, which are defined with topologically simple quotients. A group is *well-founded* if one cannot go down forever in this order. Well-founded groups have an ordinal rank, and theorems about them can be proved by induction on this rank. The most generous version of the definition uses the class $`[\mathrm{Sim}]`$ of all topologically simple groups. Reid asks in [Question 1.14](https://arxiv.org/pdf/2108.02952#page=7) whether every totally disconnected locally compact second countable group is $`[\mathrm{Sim}]`$-well-founded.

**Answer.** No. The compactly generated group that [answers a question of Wesolek and Caprace](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-simple-sections/README.md) is a counterexample. It is not well-founded for any class of simple groups to which Reid’s theory applies.

## Idea of the proof

In a well-founded group $`G`$ that is compactly generated and not compact, Reid finds a closed characteristic subgroup $`G_0`$ whose rank is smaller than the rank of $`G`$. The rank of a subgroup or a quotient of $`G_0`$ of the kinds used here is not larger than the rank of $`G_0`$.

The group $`G`$ acts on a forest and contains a copy of itself below every vertex. Copies below different vertices of the same height commute. A simple group does not allow this for two non-trivial normal subgroups, so many commutators from these copies are trivial in every simple quotient that enters the definition of $`G_0`$. They lie in $`G_0`$. By conjugation, $`G_0`$ then contains a subgroup that has $`G`$ itself as a quotient. So the rank of $`G`$ would be smaller than itself, which is impossible. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/group-not-sim-well-founded/PROOF.md) gives the details.

## Relation to the earlier result

The group was constructed for [Question 1.1](https://arxiv.org/pdf/2108.02952#page=4) of the same paper. That question is about simple sections that are compactly generated, and the answer there does not settle Question 1.14. The proof here needs the new Lemmas 2 to 4, and it uses the construction of the group from the earlier proof.

## What stays open

A positive answer would also have settled Question 1.12, whether every Noetherian group is well-founded. The group here is not Noetherian, so that question stays open.

## Verification

This is a written proof, with no Lean formalization or external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/group-not-sim-well-founded/AUDIT.md) records the independent internal readings and the search for earlier work.

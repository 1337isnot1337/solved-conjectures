# Commensurators of hereditarily just infinite profinite groups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

A profinite group $`G`$ is *hereditarily just infinite* if it is infinite and every nontrivial closed normal subgroup of each open subgroup is open. Its commensurator consists of the isomorphisms between open subgroups, where two of them count as equal if they agree on a smaller open subgroup. If $`G`$ is not virtually cyclic, this is a locally compact group that contains $`G`$ as an open subgroup.

Barnea, Ershov and Weigel divide these groups $`G`$ into three types, according to the open normal subgroups of the commensurator. For *pro-discrete type* these subgroups have trivial intersection. For *simple type* the intersection is open and topologically simple. All other cases are called *mysterious type*. They ask three questions on [page 22 of their paper](https://arxiv.org/pdf/0810.2060#page=22).

| Question | Answer |
| --- | --- |
| 4. Is there a group of mysterious type? | Yes |
| 5. Does every group of simple type come from a simple algebraic group over a local field? | No |
| 6. For a group $`G`$ of simple type, must every topologically simple envelope coincide with $`\mathrm{Onc}(\mathrm{Comm}(G)_S)`$? | No |

One example answers Questions 5 and 6. Inside the commensurator there are two topologically simple envelopes of the same group, one a proper open subgroup of the other. They cannot both equal $`\mathrm{Onc}(\mathrm{Comm}(G)_S)`$, the intersection of all open normal subgroups of the commensurator with its strong topology.

## What stays open

The authors suggest easier versions of Questions 5 and 6, for pro-$`p`$ groups or for compactly generated simple groups. The examples here do not cover those versions.

## Idea of the proof

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/just-infinite-commensurator-types/PROOF.md) builds towers of finite groups. In each step a finite group $`P`$ acts on a finite set $`Y`$, a power $`S^Y`$ of a simple group $`S`$ is added below $`P`$, and the resulting group is embedded in a larger finite group, which plays the role of $`P`$ in the next step. The tower gives a locally compact group $`M`$ that is an increasing union of compact open subgroups, and all of these are hereditarily just infinite.

If all groups $`P`$ are simple, then $`M`$ is topologically simple. Two such towers with the same groups $`S^Y`$ answer Questions 5 and 6. For Question 4 the groups $`P`$ are wreath products of alternating groups with symmetric groups. The embeddings are chosen so that every element of the commensurator still acts on each layer through $`P`$. The coordinates of the wreath products then show that the type is mysterious.

## Verification

This is a written proof without external refereeing.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and the four lemmas. For Question 5 it rules out a continuous embedding into any general linear group over a nonarchimedean local field. The deduction for algebraic groups is given in writing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/just-infinite-commensurator-types/AUDIT.md) records the independent internal readings and the search for earlier work.

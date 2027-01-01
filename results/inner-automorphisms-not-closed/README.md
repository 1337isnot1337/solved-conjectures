# A simple group whose inner automorphisms do not form a closed subgroup

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Every element $`g`$ of a group gives a symmetry of the group, the conjugation $`x\mapsto gxg^{-1}`$. These symmetries are the *inner automorphisms*. If the group is locally compact, then its automorphism group has a natural topology, and one can ask whether a limit of inner automorphisms is again inner.

Caprace and Monod ask this for the class $`\mathcal S`$ of non-discrete, compactly generated, topologically simple, totally disconnected locally compact groups. [Problem 5.4](https://arxiv.org/pdf/1801.05187#page=3) of their list says: "Can a group $`G`$ in $`\mathcal S`$ be such that $`\mathrm{Inn}(G)`$ is not closed in $`\mathrm{Aut}(G)`$?"

**Answer.** Yes. There are a group $`S`$ in $`\mathcal S`$ and elements $`s_1,s_2,\dots`$ of $`S`$ without a convergent subsequence such that conjugation by $`s_m`$ converges to the identity.

## Idea of the proof

*Two topologies.* A free product of finitely many copies of a finite matrix group maps onto an infinite group of matrices with entries in $`\mathbb F_p[t]`$. This group has an infinite centre. The elements that map to the centre form, after completion, a compact group $`Y`$. Those that map to 1 give a smaller group $`Y_0`$, and the quotient $`Y/Y_0`$ is infinite. We make the smaller group $`Y_0`$ open. Then there are elements that converge to 1 in $`Y`$ but stay outside $`Y_0`$. The generators of the big group do not notice the quotient $`Y/Y_0`$, so conjugation by these elements converges to the identity.

*Passing to a simple group.* The big group contains elements that multiply one basis element of $`Y`$ by a fixed element $`X`$ and fix all the others. The relations are chosen such that the whole group collapses if $`X`$ becomes trivial. Together these two properties show that no proper quotient can move the elements of the sequence into $`Y_0`$. So the sequence survives in a topologically simple quotient. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inner-automorphisms-not-closed/PROOF.md) gives the details.

Several of these tools come from a [preprint of Pezzullo](https://hexagonmath.org/abs/2612.03077) on the neighbouring Problem 5.3, about dense normal subgroups.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem and all numbered lemmas. No published theorem is assumed.

The written proof has no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inner-automorphisms-not-closed/AUDIT.md) records the independent internal readings and the search for earlier work.

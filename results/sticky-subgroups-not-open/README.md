# An infinite sticky subgroup that is not open

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`U`$ be a profinite group, for example a compact open subgroup of a totally disconnected locally compact group. The isomorphisms between open subgroups of $`U`$ form a group $`\mathrm{Comm}(U)`$, the *abstract commensurator*, if one identifies two of them that agree on an open subgroup. A closed subgroup $`N`$ of $`U`$ is *sticky* if every element $`g`$ of $`\mathrm{Comm}(U)`$ moves it only a little, that is, if $`N\cap gNg^{-1}`$ has finite index in $`N`$ and in $`gNg^{-1}`$. Open subgroups are sticky, and so are finite ones.

Barnea, Ershov and Weigel show that sticky subgroups are rare when $`U`$ is an open subgroup of a simple group. They ask in [Question 3](https://arxiv.org/pdf/0810.2060#page=16): "Let $`G`$ be a profinite group with a compactly generated topologically simple envelope. Is it true that every infinite sticky subgroup of $`G`$ is open?"

**Answer.** No. There are a compactly generated topologically simple group $`G`$, a compact open subgroup $`W`$ of $`G`$ and an infinite closed normal subgroup $`W_0`$ of $`W`$ that is sticky, although $`W/W_0`$ is isomorphic to the group $`\mathbb Z_p`$ of $`p`$-adic integers.

## Idea of the proof

*The group.* Neretin's groups consist of the maps of a tree that keep all but finitely many edges. We use a tree in which every vertex has infinitely many children. An element of $`G`$ moves the children of a vertex by an element of an affine group over $`\mathbb F_p((t))`$, up to finitely many exceptions. This affine group maps onto $`\mathbb Z_p`$. So every element of $`G`$ has a $`p`$-adic number at every vertex. We require that this number is the same for almost all pairs of neighbours, and that it jumps by an integer at the others.

*The sticky subgroup.* Let $`W`$ be the group of tree automorphisms for which the number is the same at all vertices, and let $`W_0`$ be given by the number 0. Conjugation by $`G`$ does not change the number of an element of $`W`$ close to 1, so $`W_0`$ is moved only a little by $`G`$. In fact all of $`\mathrm{Comm}(W)`$ respects it, because $`W_0`$ can be recognised by its elements of finite order.

*Simplicity.* The integer jumps make it possible to write an element with the number 1 as a product of commutators. So no homomorphism from $`G`$ can see the number. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sticky-subgroups-not-open/PROOF.md) shows that every nontrivial normal subgroup of $`G`$ is dense.

## Two related problems

The same construction gives new examples for two problems of [Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=3).

* *Problem 5.3: can such a simple group have a proper dense normal subgroup?* Yes, as [Pezzullo](https://hexagonmath.org/abs/2612.03077) had already shown in a [preprint dated 16 December 2026](https://hexagonmath.org/abs/2612.03077). Here $`G`$ has one that is simple as an abstract group.
* *Problem 5.4: can its inner automorphisms form a subgroup that is not closed?* Yes. This is the subject of [another entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inner-automorphisms-not-closed/README.md), with a different proof.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and the answers to the three questions. No published theorem is assumed.

The written proof has no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sticky-subgroups-not-open/AUDIT.md) records the independent internal readings and the search for earlier work.

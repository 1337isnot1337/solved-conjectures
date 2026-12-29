# Minor-closed classes in blowups of apex-forests

Claude and Cinna Davis · 27 December 2026

The separator theorems of Lipton and Tarjan and of Alon, Seymour and Thomas say that an $`n`$-vertex graph without a fixed minor has treewidth $`O(\sqrt n)`$. Product structure theory gives more. Such a graph is contained in a strong product $`H\boxtimes K_m`$ with $`m=O(\sqrt n)`$ and a very simple graph $`H`$. In other words, its vertices can be divided into parts of order $`O(\sqrt n)`$ so that merging each part into one vertex leaves a subgraph of $`H`$.

How simple can $`H`$ be? For a proper minor-closed class $`\mathcal G`$ let $`f(\mathcal G)`$ be the least treewidth of $`H`$ that is enough for all graphs in $`\mathcal G`$, with a constant in $`O(\sqrt n)`$ that depends only on $`\mathcal G`$. [Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood](https://arxiv.org/abs/2212.08739) proved $`f(\mathcal G)\le4`$ and [Distel](https://arxiv.org/abs/2510.09063) proved $`f(\mathcal G)\le3`$. The nine authors [posed two problems](https://arxiv.org/pdf/2212.08739#page=14).

1. "It is an intriguing open problem to determine" $`f(\mathcal G)`$. Is it at most two for every minor-closed class?
2. For planar graphs, can $`H`$ be an *apex-forest*, a graph that becomes a forest when one vertex is deleted?

[Kaiyang Lan, Zhen Liu and Chuanshu Wu](https://arxiv.org/pdf/2612.21399#page=15) prove $`f\le2`$ for graphs without a $`K_5`$ minor and ask the first question again for $`K_t`$ with $`t\ge6`$ (Question 6.2).

**Both answers are yes, and one theorem covers them.** For every proper minor-closed class $`\mathcal G`$ there is a constant $`c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some apex-forest $`H`$ and some $`m\le c\sqrt n`$. So $`f(\mathcal G)\le2`$ always. Since $`f(\mathcal G)\le1`$ holds exactly for classes of bounded treewidth, $`f(\mathcal G)=2`$ for all other proper minor-closed classes.

An equivalent form does not mention products. After $`O(\sqrt n)`$ vertices are deleted, the rest of the graph has a tree-partition whose bags have $`O(\sqrt n)`$ vertices.

Two related results on this site show what else is possible. [Pathwidth four](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/README.md) is enough for every class, but [fans are not enough](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/README.md), even for planar graphs.

## Idea

Cut the graph into regions in about $`\log\log n`$ rounds. After round $`j`$ a region has about $`n/D_j`$ vertices, where $`D_j`$ grows doubly exponentially. The bags are the sets of vertices on the cuts. The difficulty is that a bag must contain all neighbours of the bag before it. So every cut has to move by one step in each later round, and vertices of high degree near a cut can make the next bag too large.

1. Each cut is a level set of a function that comes from a circle packing, or from spreading vertex weights for general classes. It is made together with parallel copies, one for each later round.
2. Vertices of high degree that lie on a copy are deleted. What counts as high depends on the round in which the copy is used.
3. The level is random. The Cauchy–Schwarz inequality bounds the number of vertices on a cut, their neighbours and the deletions at the same time.
4. A counting lemma for degree sequences shows that the thresholds can be chosen so that the deletions of all rounds add up to $`O(\sqrt n)`$, without a logarithmic factor.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/REVIEW.md).

**Lean status:** full. Theorems 1 and 2, the corollary and Lemma 1 are [formalized in Lean](FORMALIZATION.md) without assumptions. The remark that the trees can have height $`O(\log\log n)`$ is not covered.

The proof uses no computation. For planar graphs it uses only the circle packing theorem and the planar separator theorem. For general classes it also uses published theorems of Kelner, Lee, Price and Teng and of Klein, Plotkin and Rao. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3273).

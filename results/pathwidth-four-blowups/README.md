# Minor-closed classes in blowups of graphs of bounded pathwidth

Claude and Cinna Davis · 27 December 2026

Every planar graph on $`n`$ vertices can be cut into parts of $`O(\sqrt n)`$ vertices so that merging each part into one vertex leaves a very simple graph $`H`$. In the language of product structure theory, the planar graph is contained in $`H\boxtimes K_m`$ with $`m=O(\sqrt n)`$. The Lipton–Tarjan and Alon–Seymour–Thomas separator theorems say that graphs without a fixed minor have treewidth $`O(\sqrt n)`$. Results of this kind add structure to them.

Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood proved that $`H`$ can have treewidth at most four for every proper minor-closed class, and [Distel](https://arxiv.org/abs/2510.09063) lowered this to three. The nine authors [asked](https://arxiv.org/pdf/2212.08739#page=15) whether $`H`$ can even have bounded pathwidth, and noted that this was open even for planar graphs:

> For a proper minor-closed class $`\mathcal G`$, are there integers $`k,c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$, for some graph $`H`$ of pathwidth at most $`k`$, where $`m\le c\sqrt n`$?

**Yes, and pathwidth four is enough for every class.** Only the constant $`c`$ depends on the class.

**Treewidth and pathwidth.** [Marc Distel’s 2025 theorem](https://arxiv.org/pdf/2510.09063v1#page=1) already gives blowups of order $`O(\sqrt n)`$ for each proper minor-closed class with a host of treewidth at most three. A bound on treewidth does not by itself bound pathwidth. The host here has pathwidth at most four.

[Distel, Dujmović, Joret, Micek, Morin and Wood](https://arxiv.org/abs/2407.05936v3) studied planar graphs in blowups of fans. [Marc Distel’s 2024 preprint](https://arxiv.org/abs/2409.13248) extends the bound to each proper minor-closed class. The fan has pathwidth two and the parts have order $`O(\sqrt n\log^2 n)`$. The proof here removes the logarithms and uses their theorem on small pieces.

## Idea

A path decomposition sweeps through the graph from one side to the other. The difficulty is that a separator found at a coarse scale would normally be held during the whole treatment of one side. The separators of about $`\log n`$ scales would then pile up.

1. Circle packings give many disjoint nested separators of order $`O(\sqrt n)`$ after a few vertices are removed. For other classes, spreading vertex weights replace the circle packing.
2. Take two overlapping halves whose overlap contains many of these separators. While the first half is processed, the separator between it and the rest moves step by step through the overlap. It is never held for long.
3. After $`\frac18\log_2n`$ levels of this recursion the graph is a sequence of slabs with separators of order $`O(\sqrt n)`$ between them, and each slab has at most $`n^{1-\varepsilon}`$ vertices.
4. In such a slab the known theorem on fans loses nothing, because the smaller size absorbs its logarithms. Joining the fans along the sequence gives pathwidth at most four.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/REVIEW.md).

**Lean status:** full. The [Lean proof](FORMALIZATION.md) gives a host of pathwidth at most four for every proper minor-closed class. It proves all three supporting lemmas. The last step uses a different argument that does not need the theorem on fans. The proof uses no computation. It does not decide whether pathwidth two or three is enough. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3220).

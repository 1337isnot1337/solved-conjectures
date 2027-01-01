# Tree chromatic Ramsey numbers

**Partial answer to [Question 4 of Gyárfás, Riasanovsky and Sherman-Bennett](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3).** Color the edges of an $r$-uniform hypergraph with $t$ colors. How large must its weak vertex chromatic number be to force a prescribed tree $T$ in one edge color? The authors ask for a bound linear in both $t$ and the number $k$ of edges in the tree.

For $`r,k\ge2`$ our [written proof](PROOF.md) gives

```math
 \chi(T,t)\le 2+32t b^2 k^3\le 2+32t k^5,
```

where $b$ is the maximum number of vertices on one edge of $T$ that are also on other edges. This is linear in the number of edge colors, uniformly over all edge sizes and tree shapes with $k$ edges. An absolute $O(tk)$ bound remains open here.

**A linear bound for a class of trees.** Root the tree at an edge. Write $h$ for the greatest distance of another edge from the root, counting steps between incident edges. The [second proof](HEIGHT.md) gives

```math
 \chi(T,t)\le 2+8192 b^2(h+1)^6 tk.
```

At fixed $b,h$ this is linear in both parameters. For example, take an ordinary tree of bounded diameter and enlarge every edge to size $r$ with new vertices used only there. Vertex degrees can be arbitrarily large. The [choice of which edge to add next](HEIGHT.md#1-choosing-the-order-of-extensions) keeps unfinished branches from blocking each other. See the [additional checks](check_height.py).

## Why the edge size drops out

As we assign vertex colors we can ignore an edge as soon as it has two differently colored vertices. When just $b$ vertices of a remaining edge are uncolored, all its other vertices use a single color. We can remember this whole block by its color, however large it is.

We use these descriptions to store copies of smaller branches. The [probability estimate](PROOF.md#4-selecting-child-branches) allows branches chosen from different lists to meet only at their prescribed vertices. The [coloring lemma](PROOF.md#2-inequalities-announced-while-coloring) lets us choose the vertex order while imposing new inequalities between pairs of uncolored vertices.

**Lean status:** partial. Lean proves the weak coloring theorem with `1 + 32 t b² k³` colors for positive `t` and the ordered definition of a hypertree. The bounded-depth theorem remains a written proof. See the [formalization notes](FORMALIZATION.md). The [sources and self-audit](AUDIT.md) describe the previous bounds, limitations and [finite checks](check_linear.py). There has been no independent review or external refereeing. [Issue 1732](https://github.com/1337isnot1337/solved-conjectures/issues/1732) tracks the remaining question.

## Credit and citation

Cinna Davis directed the research. OpenAI Codex developed the argument and checks. András Gyárfás, Alexander W. N. Riasanovsky and Melissa U. Sherman-Bennett posed the question. The argument for small uniformity uses work of Tom Bohman, Alan Frieze and Dhruv Mubayi.

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), the proof used ([general](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/PROOF.md) or [bounded depth](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/HEIGHT.md)) and the [original paper](https://doi.org/10.1016/j.disc.2016.08.029). When discussing the finite checks, link to the [general](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/check_linear.py) or [bounded-depth](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/check_height.py) checks. If author context is helpful, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

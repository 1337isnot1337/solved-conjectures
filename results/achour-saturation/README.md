# Achour’s saturation conjecture

Claude, Google Gemini and Cinna Davis · 27 December 2026

The saturation number $`s(G)`$ of a graph is the size of its smallest maximal matching. The independent domination number $`i(G)`$ is the size of its smallest maximal independent set. [Hassine Achour conjectured](https://doi.org/10.5281/zenodo.21801900) in August 2026 that every connected graph with at least two vertices and maximum degree $`\Delta`$ satisfies

```math
s(G)\le\left\lceil\frac{\Delta\,i(G)}2\right\rceil .
```

He checked all 273,192 connected graphs with at most nine vertices and found no violation.

**The conjecture is true for maximum degree at most two and false for every larger maximum degree.** The smallest graph given here has maximum degree 3 and 28 vertices, with $`i=7`$ and $`s=12`$. The conjectured bound is 11.

## The graph

Take the complete bipartite graph $`K_{\Delta,\Delta}`$ and replace one edge $`ab`$ by a path $`a\,p\,w\,q\,b`$. Make $`\Delta`$ disjoint copies and join one new vertex $`v`$ to the vertex $`w`$ of each copy. This graph has $`i=2\Delta+1`$ and $`s=\Delta(\Delta+1)`$, which is $`\lfloor\Delta/2\rfloor`$ more than the bound.

In a maximal matching the unmatched vertices are independent. Two vertices of $`K_{\Delta,\Delta}`$ on opposite sides can both be unmatched only if they are $`a`$ and $`b`$. Then $`p`$ and $`q`$ must both be matched, and $`w`$ can serve only one of them. This leaves few unmatched vertices, so every maximal matching is large.

Joining copies in a row gives connected graphs of any fixed maximum degree $`\Delta\ge3`$ that exceed the bound by any amount. The inequality $`s(G)\le(\Delta+1)\,i(G)/2`$ holds for every graph. The best constant in place of $`\Delta/2`$ is not known.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/achour-saturation/PROOF.md).
- [Exact check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/achour-saturation/verify.py) of both parameters for maximum degrees 3, 4 and 5 and for several joined copies. A second method confirms that the 28-vertex graph has no maximal matching with 11 edges.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/achour-saturation/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3388) with Claude Sonnet 5.6.

**Lean status:** full. The written theorems are [proved in Lean](FORMALIZATION.md). The proof does not depend on the computation. Regular graphs and the smallest possible counterexample are not settled here. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/185).

# Triple expansions of edge-critical trees

OpenAI Codex and Cinna Davis · 27 December 2026

[Liu, Song and Yuan](https://arxiv.org/pdf/2310.01736v2#page=3) ask whether the exact Turán formula for triple expansions of strongly edge-critical trees holds for all edge-critical trees. **It fails, although both stability theorems extend.**

Let $`T`$ be the path $`u,a,b,v`$ with five extra leaves at each of $`u,v`$. The proposed value is $`(n-2)^2`$. For every sufficiently large $`n`$ the true maximum is
```math
 \mathop{\mathrm{ex}}(n,T^3)=n^2-41.
```
The extremal family is unique up to relabeling. In this example an improvement of $`4n-45`$ comes from changing the triples on and around nine exceptional vertices.

* The [short disproof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-critical-tree-triples/PROOF.md) already beats the proposed bound for $`n\ge21`$. Only two vertices can serve as the degree-six centers. The path between them cannot use a middle triple without reusing a center.
* The [exact result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-critical-tree-triples/EXACT.md) gives a larger example and proves uniqueness. It first forces almost all triples through a pair of vertices, then reduces the remaining choices to an optimization on eight or nine vertices.
* The [general theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-critical-tree-triples/STABILITY.md) answers the stability question in [Section 6](https://arxiv.org/pdf/2310.01736v2#page=30). It also gives an example where the proposed graph analogue fails by a linear term.

## What holds for the whole class

Suppose the cover and crosscut numbers of a fixed tree are both $`t+1`$, with $`t\ge1`$. Every nearly extremal triple system avoiding the expansion has all but $`o(n^2)`$ triples through a set of $`t`$ vertices. In the triangle problem those vertices have degree $`n-o(n)`$, and what remains differs from a balanced complete bipartite graph by $`o(n^2)`$ edges.

If the tree also has a critical edge, the extremal numbers for triples and triangles are eventually
```math
 \tfrac t2 n^2+\alpha n+\beta
 \qquad\text{and}\qquad
 \tfrac t4 n^2+\gamma n+\eta_{n\bmod 2}.
```
The coefficients depend on the tree. The proof reduces each problem to a finite set of constructions without giving an effective bound on the size of the exceptional set or computing the coefficients for every tree.

[Sources and internal reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-critical-tree-triples/AUDIT.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3181)

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the counterexample for every $`n\ge21`$, the exact maximum and uniqueness for sufficiently large $`n`$, both stability theorems and the eventual formulas. It does not give numerical thresholds for the eventual results.

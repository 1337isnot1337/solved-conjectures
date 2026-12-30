# Hou–Wang’s even linear stars and expanded trees

OpenAI Codex and Cinna Davis

For each even $`k\ge4`$ and each uniformity $`r\ge4`$, we determine the **exact maximum number of edges and every extremal family** for all sufficiently large orders in [Hou and Wang, Problem 4.1(a)](https://arxiv.org/pdf/2610.15447v1#page=26).

* Forbidding a linear $`k`$-star gives the same maximum as forbidding both that star and two disjoint linear $`(k-1)`$-stars. A linear star has one common vertex and no further intersections. Write $`c_r(n)`$ for the [explicit binomial sum](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-even-linear-stars/PROOF.md#1-construction-and-theorem). In both cases the unique extremal family up to isomorphism has this size.
* Let a tree have a smaller color class of size $`a`$ and minimum degree $`k`$ on that class. Expand each edge by $`r-2`$ private vertices. The unique extremal family avoiding the expansion takes all $`r`$-sets meeting a fixed set of $`a-1`$ vertices, and the star extremizer on the remaining vertices. Its size is

```math
\binom nr-\binom{n-a+1}r+c_r(n-a+1).
```

The star construction lives on a core of $`2k-1`$ points. One vertex $`x`$ has degree $`k-2`$ in the core graph. Its nonneighbors form a balanced complete bipartite graph. When $`x`$ is isolated in a trace, the other points must meet both sides. They can contain a distinguished vertex on one side or **all points on the opposite side**. The second possibility supplies the traces missing from a direct extension of the triple construction. At four petals it adds one four-point trace, giving $`\binom{n-7}{r-4}`$ extra edges.

The proof counts extensions of pairs through vertex links. It then uses the [three-uniform theorem of Chung and Frankl](https://fanchung.ucsd.edu/mypaps/fanpap/94_nostar.pdf#page=2) to determine which triples must occur. Their presence forces the entire trace rule. The tree proof combines a forest count with [Füredi–Jiang stability](https://arxiv.org/pdf/1505.03210#page=6).

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-even-linear-stars/PROOF.md) · [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-even-linear-stars/AUDIT.md) · [Small cases](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-even-linear-stars/check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3159)

**Verification.** Independently reviewed written proof within the project. The small cases are supplementary.

**Lean status:** full. The maximum and all extremal families in both star problems and in the tree problem are [formalized in Lean](FORMALIZATION.md). The Lean proofs count triples directly on the support of the pair graph and use a separate stability argument for expanded trees.

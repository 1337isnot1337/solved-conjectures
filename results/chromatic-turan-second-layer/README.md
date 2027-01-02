# The chromatic Turán problem for edges and spectral radius

Fix integers $`k\ge2`$ and $`r\ge\lceil4k/3\rceil`$. Among $`n`$-vertex graphs containing no clique of order $`r+1`$ and requiring at least $`r+k`$ colors, which has largest adjacency spectral radius?

**Result for all sufficiently large orders.** The maximizer is unique up to isomorphism. It also attains the largest edge count. If $`t_r(m)`$ counts the edges in the balanced complete $`r`$-partite graph on $`m`$ vertices, that maximum is

```math
 t_r(n+k)-kn+k-\binom{k}{2}-\max\{0,4k-2r,16k-10r\}.
```

For $`2r\ge3k`$, put $`a=\max(0,2k-r)`$ and take the join of $`a`$ three-part blocks, $`k-2a`$ pentagon blow-ups and $`r-2k+a`$ independent parts. A join adds every edge between different blocks. Distribute $`n-k`$ vertices among the $`r`$ parts as equally as possible. [The construction](PROOF.md#1-three-building-blocks) specifies the marks and exceptional vertices, and [the spectral theorem](SPECTRAL.md) specifies which parts get the extra vertices.

For $`4k\le3r`$ and $`2r\lt3k`$, take the join of $`3r-4k`$ three-part blocks and $`3k-2r`$ [four-part blocks](PATHS.md#4-the-four-part-block). The [path theorem](PATHS.md) gives their sizes and proves that every optimizing component is a path in the forest of missing pairs.

For example, when two extra colors are required, the answer for $`r\ge4`$ uses two pentagon blow-ups and $`r-4`$ independent parts, with edge count $`t_r(n+2)-2n+1`$. For $`r=3`$ the answer is a single three-part block, with edge count $`t_3(n+2)-2n-1`$. The overlapping pairs of parts force two more lost edges after optimization.

The first four-part case is a $`K_5`$-free graph requiring seven colors. For all sufficiently large $`n`$ its exact edge maximum is $`t_4(n+3)-3n-8`$. Its spectral maximizer has one four-part block, with the end parts enlarged before the middle parts.

**Sharp leading cost.** The lower bound $`\Lambda_r(r+k)\ge k`$ of Tyomkyn and Uzzell is sharp exactly when $`1\le k\le r-1`$. The [forest construction](PATHS.md#1-realizing-every-forest) realizes every such missing-pair forest and attains the corresponding spectral lower cost.

**General reduction.** For every fixed $`s\gt r\ge2`$, an algorithm determines all spectral maximizers for large $`n`$ by a finite list of graphs for each residue class modulo $`r`$. It computes a threshold and the constant term of the spectral maximum. The algorithm has very large bounds. The explicit construction above applies in the stated range. We make no general claim that the spectral and edge optimizers coincide outside it.

## Reading and checking the proof

1. [Finite reductions](FINITE.md) give a test for the minimum leading cost and a bound for vertices without twins.
2. [Structure theorem](STRUCTURE.md) bounds the number of exceptional vertices and gives the finite algorithm.
3. [Forest and edge proof](PROOF.md) explains why paths of missing pairs control the constant term.
4. [Spectral proof](SPECTRAL.md) determines all part sizes, down to the last tie.
5. [The path theorem](PATHS.md) supplies the sharp cost criterion and extends the explicit classification from $`2r\ge3k`$ to $`3r\ge4k`$.
6. [Prior work](PRIOR.md) compares the scope with the question of Zhu and Lin and earlier edge theorems. See [checks and limitations](REVIEW.md).

Run `python3 verify.py` in this directory with Python 3.12 or later. The [verifier](verify.py) checks eight polynomial identities by exact integer arithmetic and separately tests the finite blocks and the edge formula on sample joins.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the explicit maximizer, the edge maximum, the sharp leading costs and the existence of the finite lists. It does not prove that the threshold and the lists are computable. The written argument includes an exact arithmetic check. OpenAI Codex developed the [original argument](https://github.com/1337isnot1337/solved-conjectures/tree/a3c3fcc1ecccd1666d00588686041c1457ff7956/research/chromatic-turan-second-layer) under the direction of Cinna Davis. A second Codex session checked that argument, developed the path extension and checked all eight spectral comparisons. No external mathematical review has been obtained. See [tracking issue #1458](https://github.com/1337isnot1337/solved-conjectures/issues/1458).

# Cycles on one level of a rooted tree

**Research draft, 12 December 2026.** This is a partial obstruction for [Erdős #64](https://www.erdosproblems.com/64). See [checks](rims.py) and [sources](SOURCES.md). No independent review or formal verification.

Consider a rooted tree in a simple graph. Call its vertices at depth $`H`$ terminals. A terminal edge is an edge of the graph between two terminals. A terminal $`x`$ is **paired** if its parent in the tree has exactly two children and the other child has at least two distinct terminal neighbors. This need only hold at the indicated vertices. Branching elsewhere is unrestricted.

Let $`C`$ be a simple cycle of terminal edges of length $`L`$. Write $`h`$ for the distance from the lowest common ancestor $`a`$ of its vertices to the terminals. Put

```math
q=\text{the largest power of two dividing }\gcd(L,2h).
```

**Proposition.** Suppose $`L>6H`$ and the graph contains no cycle of power-of-two length from $`4`$ through $`8H`$. Then $`q\ge 4`$, and in at least two complete residue classes of positions modulo $`q`$ around $`C`$, every terminal is unpaired.

In particular, if every terminal is paired, every terminal cycle has length at most $`6H`$ in a counterexample. This applies to a complete binary tree with **any** simple 2-factor on its leaves. It allows internal links in either root branch and different cycle components. The [two-tree result](WELDS.md) also handles short components when the links have a common bipartition given by the two trees.

## Two periods and the alternating case

Label each vertex of the cycle by its child branch below $`a`$, and write $`c(i)`$ for the label at position $`i`$ modulo $`L`$. At least two labels occur. Let $`P`$ be the least power of two strictly larger than $`h`$. Set

```math
d=2(P-h),\qquad D=2(2P-h).
```

Both are periods of the label sequence. Otherwise the corresponding arc closes through $`a`$ with a tree path of length $`2h`$, yielding length $`2P`$ or $`4P`$. The arcs are simple since $`d\le 2h`$ and $`D\le 6h\lt L`$. Hence $`\gcd(L,d,D)=q`$ is a period as well, since $`P>h`$ is a power of two. In particular $`q\mid d`$ and $`q\ge2`$.

In fact this sequence cannot have period two. Suppose it did. The cycle alternates between two branches, in the order

```math
x_0,y_0,x_1,y_1,\ldots,x_{n-1},y_{n-1},\qquad n=L/2>3H.
```

Let $`b`$ be the lowest common ancestor of the $`x_i`$ and let $`u`$ be its distance to them. For each $`i`$ let $`2v`$ be the tree distance from $`y_i`$ to $`y_{i+1}`$. Take $`Q`$ the least power of two strictly larger than $`u+v`$ and put $`s=Q-u-v`$. Then $`1\le s\le u+v\le2h-2\le n-2`$.

From either $`x_i`$ or $`x_{i+1}`$ go by one edge to $`y_i`$, through its tree branch to $`y_{i+1}`$, and forward along the cycle for $`2s-1`$ edges to $`x_{i+1+s}`$. This arc misses $`y_i,x_i,x_{i+1}`$. If either possible start were in a different child branch of $`b`$ from the endpoint, closing through $`b`$ would give a simple cycle of length $`2(u+v+s)=2Q\le8H`$. The two tree paths are in different branches below $`a`$. Therefore $`x_i,x_{i+1}`$ lie in the same child branch below $`b`$ for every $`i`$, contradicting the definition of $`b`$.

We now have $`q\ge4`$, $`h\ge2`$, and $`L\ge D+2`$. In particular the conclusions so far only require $`L>6h`$.

## A local shortcut at a paired vertex

Set $`r=1`$ if $`d=4`$ and $`r=3`$ if $`d\ge 6`$. We show that for every paired vertex at position $`i`$,

```math
c(i-r)=c(i+r).
```

Write $`x`$ for that vertex and $`y`$ for its sibling. We use shortcuts from $`x`$ to another cycle vertex. Their interiors avoid the cycle. The only interior vertices used will be the common parent and possibly $`y`$ when it is off the cycle. A tree path through $`a`$ between cycle vertices distinct from the shortcut ends misses this interior, since the parent has only the two children $`x,y`$.

Two elementary rules will be useful. In both, let $`e`$ be the shortcut length and $`s`$ the shorter cyclic distance between its ends.

1. **A change by one is impossible** for $`e\in\{2,3\}`$ and $`s\in\{1,2,3\}`$. More precisely, suppose $`|s-e|=1`$. Orient the shorter arc from the first end to the second. Replace it by the shortcut and extend at both ends along the complementary arc by positive lengths totalling $`D-e`$. The original forward span is $`D+s-e\le D+1\lt L`$. Different endpoint labels would close the modified path through $`a`$ into a cycle of length $`4P`$. Thus $`c(j)=c(j+D+s-e)`$ on $`D-e-1\ge q`$ consecutive starting positions $`j`$. Since $`q`$ divides $`D`$, this makes $`c`$ constant.
2. **A distant end forces the displayed equality** if $`s>r`$ and $`d-e-r\ge0`$. Extend from the far end by $`d-e-r`$ steps into the longer gap toward $`x`$. Extend from $`x`$ by $`r`$ steps in either direction. The extensions are disjoint, because $`s>r`$ and $`d-e\lt L/2`$. Both resulting paths have length $`d`$ and the same far endpoint. Either path with differently labelled ends would close through $`a`$ to length $`2P`$. This also works for zero extension from the far end. In that case the far end is a terminal other than $`x,y`$ for the length-three shortcut.

If $`y`$ lies on the cycle, use the sibling path of length two. Gaps one and three violate rule 1, and gap two gives a four-cycle. All larger gaps give rule 2.

Suppose $`y`$ lies off the cycle and has a terminal neighbor $`z`$ off it. If $`z`$ lies outside the subtree of $`a`$, let $`k`$ be the height above the terminals of the common ancestor where the paths to $`x,z`$ split. Let $`Q`$ be the least power of two exceeding $`k+1`$. Start at $`z`$, go to $`y`$, through the parent to $`x`$ and then $`2(Q-k)-3`$ steps along the cycle. This last length is between one and $`2k+1\lt L`$. The tree path back to $`z`$ has length $`2k`$ and avoids the sibling path, giving a simple cycle of length $`2Q\le8H`$. This is the step that uses the global depth bound.

If $`z`$ lies inside the subtree of $`a`$, take the same path to $`x`$ and extend by $`d-3`$ steps in either direction. The final labels must both equal the label of $`z`$ to avoid closing through $`a`$. By period $`d`$ this gives the required equality.

It remains that $`y`$ is off the cycle with all terminal neighbors on it. There is at least one neighbor $`z\ne x`$. Use the length-three shortcut through the parent, $`y`$, then $`z`$. Gap one gives a four-cycle, gap two violates rule 1, and gaps greater than three give rule 2. If every neighbor other than $`x`$ is at gap three, there are two possibilities. If $`x`$ is a neighbor, the two-edge shortcut via $`y`$ violates rule 1. Otherwise both vertices three steps from $`x`$ are neighbors, giving an eight-cycle with the six-edge arc through $`x`$. This completes the local argument.

## Counting exceptions

If the equality held at all positions, $`2r`$ would be a period. Since $`q`$ is a power of two and $`r`$ is odd, period two would follow. The equality therefore fails in at least one residue class modulo $`q`$. It must fail in at least two, because the sequences $`c(i-r)`$ and $`c(i+r)`$ are permutations of the same multiset in each period. Every vertex at such a position is unpaired.

This does not force a long terminal cycle or even a wide layer with many paired vertices in an arbitrary graph of minimum degree three. Short terminal cycles and edges between different depths remain obstacles.

## Deterministic examples

Run `python3 rims.py` in this directory. For each specified $`h,L,q`$ it enumerates all two-label words of period dividing $`q`$ with unequal labels at the two test offsets. It chooses a concrete assignment of distinct leaves and checks the compatible sibling positions out to the half-cycle. It also places contacts inside and outside the subtree, checks the two-gap-three case and tries twenty alternating orders per row. It builds the physical paths in binary trees, tests for repeated vertices and checks dyadic length. These are examples of the argument, not exhaustive over tree placements or independent mathematical review.

| Local height | Length | Period | Sibling on cycle | Off-cycle sibling to cycle | Two gaps of three | Off-cycle inside | Off-cycle outside | Alternating |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 14 | 92 | 4 | 228 | 368 | 8 | 16 | 8 | 20 |
| 8 | 72 | 8 | 2560 | 4608 | 128 | 256 | 128 | 20 |
| 12 | 88 | 8 | 3136 | 5632 | 128 | 256 | 128 | 20 |

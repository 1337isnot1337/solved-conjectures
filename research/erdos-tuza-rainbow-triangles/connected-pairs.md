# All three paired graphs must be connected

[Question and sources](README.md) · [Last palette orbit](../erdos-pyber-tuza-rainbow-six-cycle/LAST-PALETTE-ORBIT.md) · [Issue 809](https://github.com/1337isnot1337/solved-conjectures/issues/809)

Write the six colors as $H_0,H_1,H_2,L_0,L_1,L_2$, numbered in that order from zero. The **index** of a color is its subscript and its **sign** is zero on $H$ and one on $L$. The graph $P_i$ consists of the edges of index $i$.

**Theorem.** Color the edges of $K_{6d+1}$ with degree $d>0$ at every vertex in each color. Suppose all rainbow triangle palettes belong to the remaining family
```math
 \mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```
Then every $P_i$ is connected.

By the [large-order reduction](../erdos-pyber-tuza-rainbow-six-cycle/LAST-PALETTE-ORBIT.md), this condition is necessary for any sufficiently large counterexample to the two-triangle question, in a suitable labeling. In the six-part example $W_6$ of the [December 6 manuscript](https://doi.org/10.5281/zenodo.24894621), every paired graph is disconnected. Indeed index $i$ pairs the part coordinate $i$ with itself and the other two coordinates with each other. The theorem uses the exact finite degrees and the extra vertex of the host.

We use two elementary consequences of the list of palettes.

* On a triangle with three distinct indices the sign sum is zero modulo two.
* When the edges of a repeated index have different signs and the remaining index is different, the remaining edge has sign zero.

In particular two different $L$ colors on a rainbow triangle force the $H$ color of the third index.

## The smaller component

Each component of $P_i$ has at least $2d+1$ vertices, so a disconnected $P_i$ has exactly two components. Let $X,Y$ be these two components with $|X|\le3d$ and let $j,k$ be the other indices. On the edges between the two components put the bit
```math
 r(xy)=s(xy)+[\,xy\in P_k\,]\pmod 2,
```
where $s$ denotes sign. Fix $y$ in $Y$. The bit is constant along any edge $xx'$ of color $L_i$ on the other side. If $xy,x'y$ have the same index this follows from the second rule, and if their indices differ it follows from the first.

Each bit class has size at most $2d$, since it uses just two colors at $y$. Both are nonempty as the side has size at least $2d+1$. Each is a union of components of the degree-$`d`$ graph of color $L_i$, and each such component has size at least $d+1$. Hence each bit class is exactly one component. Denote the two components of color $L_i$ in $X$ by $R,S$. They depend only on the graph of this color. In particular, at **every** point of $Y$, the edges to $R$ and those to $S$ have opposite bits.

## Counting the low colors

Fix $x\in R$ and $y\in S$. All $d$ neighbors of $x$ in color $L_i$ are in $R$. At least $2d+1-|S|$ neighbors of $y$ in color $H_i$ are also in $R$, since all $2d$ neighbors of index $i$ are in $X$ and all $d$ neighbors in color $L_i$ lie in $S$. The two sets in $R$ intersect, as
```math
 d+2d+1-|S|>|R|.
```
The two incident edges to a common neighbor have the same index and different signs. Hence $xy$ cannot be $L_j$ or $L_k$, and it cannot be $L_i$ because $R,S$ are different components of that color. This proves that **every** edge between $R$ and $S$ is an $H$ color.

Consequently $x$ has at least $3d+1-|R|$ neighbors in $Y$ in the three $L$ colors together, and $y$ has at least $3d+1-|S|$. The sum is
```math
 6d+2-|R|-|S|=|Y|+1.
```
Choose a common such neighbor in $Y$. Its two edges use different $L$ colors, since they have opposite bits and neither has index $i$. Thus they are $L_j$ and $L_k$. The triangle forces $xy$ to have color $H_i$.

This would make **all** edges between $R$ and $S$ color $H_i$, impossible since $|S|\ge d+1$. This proves the theorem.

The argument leaves the case of three connected paired graphs open. Written partial result by Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent review or Lean verification claimed.

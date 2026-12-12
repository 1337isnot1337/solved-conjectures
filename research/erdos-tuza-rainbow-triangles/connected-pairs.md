# Two of the three paired graphs must be connected

[Question and sources](README.md) · [Last palette orbit](../erdos-pyber-tuza-rainbow-six-cycle/LAST-PALETTE-ORBIT.md) · [Issue 809](https://github.com/1337isnot1337/solved-conjectures/issues/809)

Write the six colors as $H_0,H_1,H_2,L_0,L_1,L_2$, numbered in that order from zero. The **index** of a color is its subscript and its **sign** is zero on $H$ and one on $L$. The graph $P_i$ consists of the edges of index $i$.

**Theorem.** Color the edges of $K_{6d+1}$ with degree $d>0$ at every vertex in each color. Suppose all rainbow triangle palettes belong to the remaining family
```math
 \mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```
Then at most one $P_i$ is disconnected.

By the [large-order reduction](../erdos-pyber-tuza-rainbow-six-cycle/LAST-PALETTE-ORBIT.md), this condition is necessary for any sufficiently large counterexample to the two-triangle question, in a suitable labeling. In the six-part example $W_6$ of the [December 6 manuscript](https://doi.org/10.5281/zenodo.24894621), every paired graph is disconnected. Indeed index $i$ pairs the part coordinate $i$ with itself and the other two coordinates with each other. The theorem uses the exact finite degrees and the extra vertex of the host.

We use two elementary consequences of the list of palettes.

* On a triangle with three distinct indices the sign sum is zero modulo two.
* When the edges of a repeated index have different signs and the remaining index is different, the remaining edge has sign zero.

In particular two different $L$ colors on a rainbow triangle force the $H$ color of the third index.

## A disconnected pair forces four components of its low color

Each component of $P_i$ has at least $2d+1$ vertices, so a disconnected $P_i$ has exactly two components. Write $j,k$ for the other indices. On the edges between the two components put the bit
```math
 r(xy)=s(xy)+[\,xy\in P_k\,]\pmod 2,
```
where $s$ denotes sign. Fix $y$ on one side. The bit is constant along any edge $xx'$ of color $L_i$ on the other side. If $xy,x'y$ have the same index this follows from the second rule, and if their indices differ it follows from the first.

Each bit class has size at most $2d$, since it uses just two colors at $y$. Both are nonempty as the side has size at least $2d+1$. Each is a union of components of the degree-$`d`$ graph of color $L_i$, and each such component has size at least $d+1$. Hence each bit class is exactly one component. This works on both sides. The resulting two-by-two array of bits on pairs of components has both values in every row and column. We can therefore label the two $L_i$ components on each side with distinct bits $\alpha_i$ so that
```math
 r(xy)=\alpha_i(x)+\alpha_i(y)\pmod2
```
across the sides.

## Two disconnections force a common labeling

Suppose $P_0,P_1$ are disconnected. Take the two components of $P_0$ as rows and the two of $P_1$ as columns, writing their intersections as
```math
 \begin{matrix} A&B\\C&D\end{matrix}.
```
Opposite cells are joined entirely in $P_2$. If a cell were empty, its two adjacent cells would each be an entire row or column, of size at least $2d+1$, and would be opposite. This exceeds the degree in $P_2$. Thus every cell is nonempty and each has size at most $2d$.

Use the preceding argument for both indices with $k=2$. On opposite cells the two formulas for $r$ agree. Hence $\alpha_0+\alpha_1$ is constant on $A\cup D$, and also on $B\cup C$, with addition of bits modulo two. The two constants differ. Indeed, given $x\in A$, choose $y\in B$ with $xy\in P_0$ and $z\in C$ with $xz\in P_1$. These choices exist since $|A|\le2d$. The edge $yz$ is in $P_2$, so
```math
 0=s(xy)+s(xz)+s(yz)
  =(\alpha_0+\alpha_1)(x)+(\alpha_0+\alpha_1)(y)+1\pmod2.
```

Put $`\beta=\alpha_0+[\,\text{right column}\,]`$ modulo two. We have obtained these rules between cells.

* Between opposite cells the sign is the sum of the endpoint bits.
* Between cells in the same row the index is zero or two. Between cells in the same column it is one or two. In both cases the sign is the sum of the bits unless the index is two, in which case it is the opposite bit. Call such index-two edges between adjacent cells **exceptional**.

Within any one cell, endpoints of different bits are joined only in $H$ colors. For $L_0,L_1$ this follows from constancy of the relevant $\alpha_i$ on each component. To see it for $L_2$, take $x,y\in A$. Each has at most $2d-|D|$ edges of index two into $B\cup C$. Since
```math
 |B|+|C|-2(2d-|D|)=2d+1-|A|+|D|>0,
```
some $z$ in those two cells has neither $xz$ nor $yz$ exceptional. These edges have the same index, zero or one. If $x,y$ have different bits the signs differ and the second triangle rule excludes $L_2$ on $xy$. The same proof works in every cell.

## The integer imbalance

Name the majority bit plus and the other minus. There are $3d+w$ plus vertices, where $w\ge1$. For a cell $I$ let $a_I$ and $b_I$ be its plus and minus counts. Each count is at most $d$, by looking from any vertex of the opposite cell. Set
```math
 u_I=d-a_I,\qquad
 e_I=b_I-\sum_{J\ne I}u_J.
```
We have $\sum_I u_I=d-w$, so all cells have plus vertices. Moreover
```math
 e_I\le w+u_I,\qquad \sum_I e_I=2w+1.
```

Fix a plus vertex $x$ of $A$. There are $b_A$ edges in $H$ colors from $x$ to the minus vertices in its cell. Its total internal degree in $H_0$ is $u_B$ plus the number of exceptional edges from $x$ to plus vertices of $B$. Indeed, the rest of the plus vertices in $B$ are exactly its external neighbors in $H_0$. The analogous bound for $H_1$ uses $C$. Its internal degree in $H_2$ is at most $u_D$, since it sees every plus vertex of $D$ in $H_2$. Thus if $e_A>0$, every plus vertex in $A$ has an exceptional edge to a plus vertex in $B$ or $C$.

Suppose $xz$ is such an edge with $z$ plus in $B$. Then $xz$ has color $L_2$. For any minus vertex $y$ of $A$, either $yz$ is exceptional of color $H_2$ or $yz$ has color $L_0$. There are at most $u_C$ vertices of the former kind since $z$ sees the plus vertices of $C$ in $H_2$. In the latter case $xy$ must have color $H_1$ by the palette rule.

If $x$ also has an exceptional edge to a plus vertex in $C$, this second edge forces $xy$ to have color $H_0$ apart from at most $u_B$ choices of $y$. Hence $b_A\le u_B+u_C$. If $x$ has no such second edge, its internal $H_1$ degree is $u_C$, giving $b_A\le2u_C$. Both bounds hold in the corresponding orientations for any cell.

In particular, when $e_A>0$ only the second case is possible, and
```math
 u_C\ge e_A+u_B+u_D.
```
Apply the two bounds at the other endpoint $z$ of the same exceptional edge. They give $b_B\le u_A+u_D$ or $b_B\le2u_D$. Consequently
```math
 e_B\le\max(-u_C,\ u_D-u_A-u_C)
     \le -e_A-u_B-\min(u_A,u_D).
```

For each cell with positive $e_I$ choose one adjacent cell reached by such an exceptional edge between plus vertices. Every chosen cell has negative value. Group each chosen cell with the cells that chose it. A group with one chooser has nonpositive sum by the last inequality. If both $A$ and $D$ choose $B$, apply that inequality to the larger of $e_A,e_D$. The group sum is at most
```math
 \min(e_A,e_D)-u_B-\min(u_A,u_D)\le w,
```
since $e_I\le w+u_I$. All orientations are equivalent by interchanging rows, columns and indices zero and one where needed. At most one group can have two choosers, and any ungrouped cells have nonpositive value. This gives $\sum_I e_I\le w$, contradicting $2w+1$. The theorem follows.

The proof leaves the cases of zero or one disconnected paired graph open. Written partial result by Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent review or Lean verification claimed.

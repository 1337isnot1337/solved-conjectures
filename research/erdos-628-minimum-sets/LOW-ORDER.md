# Components after deleting a maximal independent set

OpenAI Codex and Cinna Davis · 27 December 2026

This research note treats the case $`s=2`$ of the Erdős–Lovász Tihany problem, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. Call an edge double-critical if deleting its endpoints lowers the chromatic number by two. The question asks whether every finite simple graph with $`\chi\gt\omega`$ has an edge that fails this condition. It remains open in <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Theorem.** Let $`G`$ be a vertex-critical graph of chromatic number $`k\ge2`$, with connected complement $`F`$. Suppose every edge of $`G`$ is double-critical. There exists a maximal independent set $`I`$ in $`G`$ of size at least three for which
```math
 c(F-I)\le |I|-2,
 \qquad\text{and consequently}\qquad |V(G)|\ge 2k ,
```
where $`c`$ counts connected components. In particular a smallest counterexample to the double-critical conjecture has at least $`2k`$ vertices.

For the last assertion one may take a counterexample of minimum order. It has no isolated vertices and is vertex-critical by double criticality. If the complement has several components, the corresponding induced graphs in $`G`$ are joined completely and their chromatic numbers add. Each inherits double criticality, and at least one has chromatic number larger than clique number. This contradicts minimality.

We use Gallai's order theorem as stated in Stehlík, Corollary 2, <https://doi.org/10.1016/S0095-8956(03)00069-8>. A vertex-critical graph of chromatic number $`p`$ with connected complement has at least $`2p-1`$ vertices. Applied to $`G`$ it gives $`|V(G)|\ge2k-1`$. Since deleting an edge's endpoints leaves $`k-2`$ color classes, at least one class has three or more vertices.

## A bound on the number of components

For **any** maximal independent set $`I`$ in $`G`$, the graph $`G-I`$ is vertex-critical of chromatic number $`k-1`$. Indeed, deleting any nonempty independent set from $`G`$ costs exactly one color by criticality and subadditivity. Each remaining vertex $`v`$ has a neighbor in $`I`$ by maximality, so double criticality gives $`\chi(G-I-v)\le k-2`$.

Every component $`A`$ of $`F-I`$ therefore gives a vertex-critical factor $`G[A]`$ in this complete join. Write $`p_A=\chi(G[A])`$. In particular $`\sum_A p_A=k-1`$.

For a nonempty family $`\mathcal C`$ of these components, let $`J\subseteq I`$ be the set of vertices having an $`F`$-neighbor in their union $`W`$. Then
```math
 |J|\ge |\mathcal C|+1. \tag{1}
```
Suppose otherwise and choose an inclusion-minimal violating family. For a single component $`J`$ is nonempty by connectivity of $`F`$. For a larger family, removing any one component gives at least $`|\mathcal C|`$ neighbors by minimality. Hence $`|J|=|\mathcal C|`$, and by Hall's theorem there is a bijection matching the components to their neighbors in $`J`$.

Put $`Y=V(G)\setminus(W\cup J)`$. The graph on $`W`$ is completely joined in $`G`$ to the one on $`Y`$, so
```math
 \chi(G[Y])+\sum_{A\in\mathcal C}p_A=\chi(G-J)=k-1 .
```
For each matched component take an $`F`$-neighbor in it of the assigned vertex. This neighbor can be a singleton color class in an optimal coloring of the factor, by vertex criticality. Give the assigned vertex the same color. With disjoint palettes for all factors and $`Y`$, this colors $`G`$ with only $`k-1`$ colors, a contradiction.

## Triangles meeting a component twice

For every component $`A`$ of $`F-I`$ there is a triangle of $`F`$ containing at least two vertices of $`A`$. First, $`A`$ cannot be a singleton $`\{a\}`$. Otherwise all $`F`$-neighbors of $`a`$ are in the clique $`I`$ of $`F`$. There is such a neighbor $`x`$ by connectivity. In $`G`$ every neighbor of $`x`$ is a neighbor of $`a`$, so after deleting $`x`$ one can give it the color of $`a`$, contrary to vertex criticality.

Suppose no triangle meets $`A`$ twice. Then $`G[A]`$ has independence number at most two. Applying Gallai's theorem to this factor and coloring it after deleting a vertex shows
```math
 |A|=2p_A-1 .
```
Take $`x\in I`$ with an $`F`$-neighbor in $`A`$. It cannot be complete in $`F`$ to $`A`$, since $`F[A]`$ contains an edge. Thus $`xy`$ is an edge of $`G`$ for some $`y\in A`$.

In a $`(k-2)`$-coloring of $`G-\{x,y\}`$, the set $`A\setminus\{y\}`$ uses $`p_A-1`$ colors and the other components of $`F-I`$ use the remaining $`k-1-p_A`$ colors. This follows from criticality of the factor at $`y`$ and complete adjacency between factors. Each color on $`A\setminus\{y\}`$ is used there twice. No member of $`I\setminus\{x\}`$ can use one of those colors, since that would give a triangle of $`F`$ meeting $`A`$ twice. Thus the rest of the coloring, including $`I\setminus\{x\}`$, uses just $`k-1-p_A`$ colors. Now restore all of $`A`$ with $`p_A`$ new colors, making an $`F`$-neighbor of $`x`$ a singleton and giving $`x`$ that color. This contradiction proves the triangle assertion.

## A smallest component

Choose a maximal independent set $`I`$ of size at least three and a component $`A`$ of $`F-I`$ minimizing $`|A|`$ over these choices. Extend a triangle as above to a maximal clique $`I'`$ of $`F`$. It is contained in $`A\cup I`$, since it meets $`A`$ and there are no $`F`$-edges between distinct components of $`F-I`$. Put
```math
 j=|I'\cap I|,\qquad l=|I'\cap A|\ge2 .
```
The set $`I\setminus I'`$ is nonempty by maximality of $`I`$. It belongs to a single component of $`F-I'`$. Every other component of $`F-I`$ besides $`A`$ remains intact and lies in this same component unless all its $`F`$-neighbors in $`I`$ belong to $`I'\cap I`$. By (1) there are at most $`\max(0,j-1)`$ such exceptions. No component of $`F-I'`$ lies wholly in $`A`$, since it would be strictly smaller than $`A`$ and $`|I'|\ge3`$. Consequently
```math
 c(F-I')\le\max(1,j)\le j+l-2=|I'|-2 .
```
Here $`j=0`$ entails $`l\ge3`$. Finally Gallai's bound on every factor of $`G-I'`$ gives
```math
 |V(G)|\ge |I'|+2(k-1)-c(F-I')\ge 2k .
```
This proves the theorem. $`\square`$

## The next order in a smallest counterexample

In a counterexample of minimum order, every nonempty **proper** family $`\mathcal C`$ of the components of $`F-I`$ satisfies
```math
 |J|\ge |\mathcal C|+2 . \tag{2}
```
Indeed, suppose equality holds in (1) and retain the notation $`W,Y,J`$ from that proof. For every $`x\in J`$, (1) and Hall's theorem allow us to match $`J\setminus\{x\}`$ into the components of $`\mathcal C`$. The same singleton colorings give
```math
 \chi(G[W\cup(J\setminus\{x\})])=\chi(G[W]).
```
Write $`p=\chi(G[W])`$ and $`q=\chi(G[Y])`$, so $`p+q=k-1`$. It follows that adjoining $`x`$ to $`Y`$ costs an extra color, since otherwise we could color $`G`$ with $`p+q`$ colors. Also $`L=G[W\cup J]`$ needs exactly $`p+1`$ colors by the same global count and independence of $`J`$.

For any edge of $`L`$, delete its endpoints and color the rest of $`G`$ with $`p+q-1`$ colors. If $`Y`$ uses $`q`$ colors, none can occur on the surviving vertices of $`L`$. For $`W`$ this follows by complete adjacency and for $`J`$ by the extra color just proved. If $`Y`$ uses more than $`q`$ colors, at most $`p-2`$ colors occur on the rest of $`W`$, and the rest of $`J`$ can be given one new color. In either case the edge is double-critical in $`L`$. The graph $`L`$ is smaller than $`G`$ since $`Y`$ contains at least one other component, so it must have a clique of size $`p+1`$. Such a clique must contain a vertex of $`J`$. Yet $`|J|\ge2`$, and deleting a different member of $`J`$ leaves a $`p`$-colorable graph. This proves (2).

**Corollary.** If a smallest counterexample has exactly $`2k`$ vertices, then it has a maximal independent triple whose deletion leaves a graph with connected complement and exactly twice its chromatic number minus one vertices.

In the smallest-component argument, the exceptional components are a proper family since they exclude $`A`$. By (2) the bound improves to
```math
 c(F-I')\le 1+\max(0,j-2).
```
On the other hand Gallai's theorem gives $`c(F-I')\ge j+l-2`$ at order $`2k`$. Since $`l\ge2`$ we cannot have $`j\ge2`$. Thus $`c(F-I')=1`$ and $`3\le j+l\le3`$, as required.

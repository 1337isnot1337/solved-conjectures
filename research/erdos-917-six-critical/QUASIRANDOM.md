# The quarter bound for three quasirandom cross pairs

Let $G$ run over a sequence of six-chromatic graphs of order $n\to\infty$ in which every edge deletion lowers the chromatic number. Suppose three disjoint sets $A,B,C$, each of size $\Omega(n)$, leave only $o(n)$ vertices uncovered. Assume that for each pair of distinct parts $I,J$ there is a constant $p_{IJ}=p_{JI}\in[0,1]$ such that uniformly for all $X\subseteq I,Y\subseteq J$,

```math
e(X,Y)=p_{IJ}|X||Y|+o(n^2).
```

**Theorem.** Two of the three cross densities have sum at most one. This assertion allows arbitrary internal graphs.

**Corollary.** If there are also only $o(n^2)$ internal edges, then $|E(G)|\le n^2/4+o(n^2)$, as conjectured in [Erdős 917(ii)](https://www.erdosproblems.com/917).

Indeed, if $p_{AB}+p_{AC}\le1$, write $a,b,c$ for the part sizes. The cross edges number at most

```math
a\max(b,c)+bc+o(n^2)
=\max(b,c)\big(a+\min(b,c)\big)+o(n^2)
\le n^2/4+o(n^2).
```

The result does not reduce the unrestricted density problem to three parts.

## Setup

Suppose all three pairwise sums are greater than one. All densities are positive. At least two are greater than one half. Name the parts so that $p_{AB},p_{BC}>1/2$. We allow $p_{AC}$ to be arbitrarily small subject to the sum inequalities. We use the [empty rectangle proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/RECTANGLE.md), adapting the two witness arguments to the weaker pair.

Passing to a subsequence, assume the maximum matching sizes inside the three parts, divided by $n$, have limits. Call a part matched if its limit is positive. Fix a maximum matching in each matched part. Initialize $W$ to the vertices outside $A\cup B\cup C$. In each other part, move the endpoints of a maximum matching to $W$, leaving the part independent.

We can move $o(n)$ more vertices to $W$ so that the following hold in the resulting parts.

1. Each vertex in $I$ has degree $(p_{IJ}+o(1))|J|$ in each other part $J$, uniformly.
2. If $J$ is matched and $p_{IJ}>1/2$, every vertex of $I$ sees both ends of $\Omega(n)$ edges of the fixed matching in $J$, with a uniform positive constant.

Indeed for a fixed linear-sized set $Y\subseteq J$ the sum over $I$ of absolute degree errors into $Y$ is $o(n^2)$ by separating the positive and negative errors. Thus all but $o(n)$ vertices of $I$ have error $o(n)$ with a uniform bound. Apply this to whole parts and to endpoint sets of the fixed matchings. For a matching of size $m$ the degree into its endpoints minus $m$ is a lower bound on the number of pairs seen in full. Removing $o(n)$ vertices costs only $o(n)$ matched pairs. Continue to write $A,B,C$ for the remaining parts. Now $|W|=o(n)$.

For each deleted cross edge take a proper five-coloring after deletion. Call the common endpoint color $0$ and recall that both endpoints need a neighbor of each other color. Let $h$ be two plus the largest side length of a balanced empty rectangle between any two parts. We have $h=o(n)$ since each limiting cross density is positive and the discrepancy is $o(n^2)$. A color is large in a part if it occurs at least $h$ times there. It is large in at most one part. A color is private to a part if it occurs there and in neither other part. Appearances on $W$ are immaterial.

Every part has a large color. A part with one large color has a private color, since this class misses only $o(n)$ vertices there and both incoming densities are positive. A part with exactly two large colors has a class of size at least half its size minus $o(n)$. This class is absent in every other part whose density to it exceeds one half, since each vertex there sees more than one member of the class. In particular $B$ has a private color whenever it has at most two large colors.

Each matched part needs at least two large colors since a set of $o(n)$ vertices cannot cover its matching. If it has exactly two, **neither** can occur on another part joined to it with density greater than one half. Indeed a vertex using either color would see linearly many full matching edges. At most one of these pairs touches the unique monochromatic edge at its other endpoint, and only $o(n)$ pairs use any small color. A remaining pair would be monochromatic in the other large color.

There cannot be two matched parts. If there were, each would have two large colors and the third part one, exhausting all five. If $B$ is one of the two matched parts, consider a deletion between them. Color $0$ can be large in neither matched part by the preceding paragraph and cannot be the third part's private color. If instead $A,C$ are matched, use a deletion incident with $B$. Its endpoint in $B$ can use none of the four large colors of $A,C$ and its other endpoint cannot use the remaining color. All these deletions exist by positivity.

## A counting fact

We spell out the use of the two neighborhoods for independent parts $I,J$ with remaining part $K$. Assume all vertices in $I,J$ have degrees into $K$ satisfying

```math
d_K(x)+d_K(y)>|K| \qquad(x\in I,\ y\in J).
```

At most $|W|(|I|+|J|)$ deletions between $I,J$ have private colors on both $I,J$. Indeed, for $xy$ such a deletion, neighbors of its ends in their respective private colors must lie in $W$. In the rectangle of their neighborhoods in $I,J$ only the three other colors $0,i,j$ are available, also the only colors allowed in $K$. The class of color $0$ there has size strictly smaller than $k(x,y)=|N(x)\cap N(y)\cap K|$ by the displayed inequality. Edges of the rectangle using $i,j$ have all their common neighbors in $K$ of color $0$, hence smaller $k$. The minimum-$k$ argument in the empty rectangle proof gives the bound. Explicitly, any matrix supported on these deletions, whose columns and rows sum to zero on the respective neighborhoods of all $w\in W$, must vanish. Otherwise at a nonzero entry of minimum $k$, summing the entries on that rectangle times the number of color-$0$ ends minus one gives this entry alone, whereas the equations give zero.

## If the middle part is matched

Here $A,C$ are independent. Count the deletions between them. When $B$ has three large colors, $A,C$ each have one, so the preceding count applies with $K=B$ since $p_{AB}+p_{BC}>1$.

Otherwise $B$ has two large colors, both absent from $A,C$. At least one of $A,C$ has exactly one large color, which is private. Say this is $A$. The endpoint in $A$ sees its private color on a vertex $w\in W$. Only two colors are left on $(A\cap N(w))\cup C$. In the bipartite graph between these sets the deleted edge is a bridge. Otherwise the other edges of a cycle through it would form an odd path alternating these two colors between equal colors. For each $w$ there are at most $n$ bridges, since they form a forest. Allowing either choice of the singleton part gives at most $2n|W|$ such deletions. This and the preceding bound contradict $e(A,C)=\Omega(n^2)$.

## If the middle part is independent

Interchange $A,C$ if needed so that $C$ too is independent. Count the deletions $xy$ with $x\in B,y\in C$. If $B,C$ have private colors the counting fact applies since $p_{AB}+p_{AC}>1$.

Suppose just one of the endpoint parts lacks a private color and $A$ has one. Denote the deficient endpoint part by $I$ and the other by $J$. For fixed $x'\in I$ and a witness $w\in W$ to the private color of $J$ adjacent to the opposite endpoint, let $D\subseteq J$ be all possible opposite endpoints. Each sees more than half of $I$ by a fixed margin, so some $b\in I\setminus\{x'\}$ sees at least half of $D$, say $Y$. For each $y'\in Y$ use the coloring after deleting $x'y'$. Let $0,i,j$ be the colors other than the two private ones, where $j$ is the color of $b$. All other members of $Y$ see $x',w,b$, hence have color $i$. As $I$ lacks a private color, some $t\in A\cup J$ has color $j$. The sets

```math
(I\setminus\{x'\})\cap N(y')\cap N(t)
```

for different $y'\in Y$ are disjoint, since each misses the neighborhood of every other member of $Y$. They have size $\Omega(n)$ uniformly, using $2p_{IJ}>1$ if $t\in J$ and $p_{IJ}+p_{IA}>1$ if $t\in A$. Thus $|D|=O(1)$ and all such deletions number $O(n|W|)$.

It remains to consider colorings with two parts lacking private colors, since one large color guarantees privacy and there are only five colors. Those two parts must have two large colors each, so neither can be $B$. Hence $A,C$ both lack private colors and $B$ has just one large color, private to it.

Fix $y\in C$ and a witness $w\in W$ to the private color of $B$ adjacent to $x$. Let $D\subseteq B$ be all possible $x$ for these fixed $y,w$. For each $x\in D$ use its deletion coloring. Choose largest classes of $A,C$ with colors $a,c$ respectively. Both colors are absent from $B$. Thus $D$ avoids $a,c$ and the private color of $B$, so uses just the two remaining choices, one being $0$ at $x$. Every other member of $D$ sees $y$ and must have the other color. Since $C$ lacks a private color there is a vertex $t\in A$ of color $c$.

Consider the vertices of $C\cap N(x)\cap N(t)$ other than $y$ and remove all those of color $a$. The resulting set has size at least

```math
(p_{BC}+p_{AC}-1)|C|-o(n)=\Omega(n),
```

since color $a$ is large in $A$, hence small in $C$. It misses the neighborhoods of every other member of $D$. Otherwise a remaining vertex sees $0,c$ and the other color on $D$, cannot use the private color of $B$, and has already been excluded if it uses $a$. These sets for different $x\in D$ are pairwise disjoint. Again $|D|=O(1)$ and there are $O(n|W|)$ deletions in this last case.

We have accounted for only $o(n^2)$ deletions between $B$ and $C$, contradicting their positive density. This proves the theorem.

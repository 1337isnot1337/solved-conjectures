# Exponentially many three-flows from separated sign defects

Let $`G`$ be a simple connected quintic graph, and give each vertex an initial sign. A defect is an edge whose ends have equal signs. Take a set $`D`$ of marked edges containing all the defects. Distinct marked edges must have endpoint distance at least two. For a vertex set $`U`$ let $`t(U)`$ count the marked edges with at least one endpoint in $`U`$. Suppose each bond with a cycle on both sides satisfies
```math
 |\delta(U)|>12\min\{t(U),t(V\setminus U)\}-5.
```
Then the graph has at least $`10^{|D|/5}`$ nowhere-zero ternary flows, counted in any fixed reference orientation. The signs of the initial coloring can be unbalanced. Each flow counted below has a different set of vertices of outdegree four in the orientation obtained by directing its currents positively.

In particular suppose $`|\delta(U)|\ge h|U|`$ for $`|U|\le |V|/2`$, where $`h>0`$. Suppose each cyclic bond has width at least eight, and the defects have pairwise endpoint distance at least an integer $`R\ge24/h`$. There are then at least $`\exp(c_R |V|)`$ nowhere-zero three-flows, for an explicit $`c_R>0`$. Girth greater than $`7/h`$ suffices in place of the cyclic-width hypothesis. These statements apply directly to triangle-free graphs. The number of defects can be proportional to the vertex count and the initial signing can be a linear Hamming distance from every bisection. [Global bound in terms of the number of defects](CYCLIC-EDGE-CONNECTIVITY-AND-EDGE-BIPARTIZATION-IN-QUINTIC-GRAPHS.md). [Separated defects on an open component](FOUR-BOUNDARY-MATROID-MINORS-FORCE-THE-ORIGINAL-THREE-FLOW.md#separated-sockets-and-sign-defects-in-an-expanding-piece).

## Many balanced sign choices on the same graph

Call the larger vertex class positive. If $`a,b`$ count the positive and negative defects, the signed quintic degree sum gives $`a-b=5r`$ and the difference in class orders is $`2r`$. This uses the even total order of a quintic graph. Write $`c=|D|-a-b`$ for the marked edges of opposite signs.

- Set aside $`5r`$ positive defects in disjoint groups of five. In each group choose any edge and flip either endpoint. This gives ten possibilities and decreases the class-order difference by two.
- Pair each remaining positive defect with one negative defect. In each pair flip no vertices, or flip one endpoint at each edge. These five choices preserve the class-order difference.
- On each of the $`c`$ marked opposite-sign edges flip both endpoints or neither. Both choices preserve the difference.

The result is a bisection in each of $`10^r5^b2^c`$ distinct ways. Choices can be recovered from the changed vertices on the disjoint marked edges. Since $`|D|=5r+2b+c`$, this count is at least $`10^{|D|/5}`$.

All monochromatic edges after the flips can be assigned to the objects in $`D`$. An unchanged defect contributes its single edge. Flipping one endpoint of a defect makes the central edge proper and turns at most four incident edges monochromatic, all of the same sign. Flipping both ends of an originally proper edge leaves it proper and creates four edges of each sign, all incident to the two centers. The endpoint separation ensures that no edge joins changed sites of two different objects. Consequently within any bank $`U``, the difference between its two numbers of internal monochromatic edges has absolute value at most $`4t(U)`$. The estimate counts signed excess; a proper marked edge with both ends flipped can create eight monochromatic edges in total.

## A violating bisection would give a small cyclic bond

For a resulting bisection let $`s(U)`$ denote its vertex sign sum. A ternary orientation with divergence $`3s(v)`$ at each vertex exists precisely when $`3|s(U)|\le d(U)=|\delta(U)|`$ for all banks. In fact the required outdegrees are one and four. Assign each edge to a tail slot at an endpoint. The total number of slots equals the number of edges by balance. Hall's inequalities on internal edge sets of vertex banks give exactly the cut inequalities, using the complement for the other direction. [Integral orientation criterion](SMALL-ODD-CYCLE-TRANSVERSALS-IN-QUINTIC-GRAPHS.md#orienting-a-bisection-with-few-monochromatic-edges).

A violation yields a bond violation. Take a connected violating component on a signed excess side and then a connected violating component of its complement, using additivity and total sign sum zero. This last component has a connected complement: all the other complementary components attach to the first connected bank. A forest with $`v`$ sites and $`k`$ components has width $`3v+2k>3|s(U)|`$, so both bond banks contain cycles.

On either bank let $`j`$ be the absolute difference between its positive and negative internal edge counts, counting only monochromatic edges. Summing signed vertex degrees gives $`5|s(U)|\le2j+d(U)`$. Since $`d(U)`$ has the parity of $`s(U)`$, a violation requires $`d(U)\le3|s(U)|-2`$. Together these give
```math
           |s(U)|\le j-1,\qquad d(U)\le3j-5\le12t(U)-5.
```
This holds on both banks with their own $`j,t`$. It contradicts the stated bond condition, proving realization for every one of the counted bisections.

## Expansion and the number of marked edges

Complete the defect set greedily to a maximal set $`D`$ with pairwise distance at least $`R`$. In a cyclic bond take the bank $`U`$ with fewer vertices and write $`t=t(U)`$. If $`t\le1`$, width at least eight gives the strict bond condition. Otherwise choose a vertex in $`U`$ on each of the $`t`$ marked edges. Within the connected bank these representatives are at pairwise distance at least $`R`$. Each ball of radius $`\lfloor(R-1)/2\rfloor`$ in that bank contains at least $`R/2`$ vertices, by following a path towards another representative, and the balls are disjoint. Hence $`d(U)\ge h|U|\ge hRt/2\ge12t`$. If the girth exceeds $`7/h`$, a smaller bank of width at most seven has at most $`7/h`$ vertices and cannot be cyclic.

A ball of radius $`R-1`$ in a quintic graph contains at most $`B_R=1+5\sum_{i=0}^{R-2}4^i`$ sites. Each selected edge excludes at most $`10B_R`$ edges from the packing. By maximality $`|D|\ge|V|/(4B_R)`$, giving $`c_R=\log(10)/(20B_R)`$.

The initial signing in this expanding class is itself a maximum cut, unique up to simultaneous reversal. Reversing a nonempty proper bank changes the number of monochromatic edges by $`d(U)-2|\delta(U)\cap F|`$, with $`F`$ the initial defects. On every connected bank of at most half the total order, two or more incident defects give $`d(U)\ge12t`$ for $`t`$ incident defects by the same packing. With at most one defect, $`d(U)\ge5`$. This follows by the degree sum if either bank is a forest. Otherwise a cyclic component of the complement defines a cyclic bond of width at most $`d(U)`$: its opposite side is connected through the connected original bank. This gives the strict increase on each small connected bank and therefore on any proper cut by summing over components on its smaller side.

## Triangle-free examples with linear minimum edge bipartization

Fix a target girth $`g_*`$. Start with a family of simple bipartite five-regular graphs $`G_0`$ of growing girth and fixed edge expansion $`0<h_0\le1`$ up to half the order, such as the [bipartite double covers of the five-regular Ramanujan family](https://doi.org/10.1006/jctb.1994.1054). Put $`L=\max(g_*,\lceil48/h_0\rceil)+2`$. In one color class remove an even number $`2r`$ of vertices at mutual distance at least $`L+2`$. Taking a greedy separated set and dropping at most one supplies a positive fraction at this fixed $`L`$. The $`10r`$ distinct neighbors left after removal are all in the other color class. Neighbors of different removed sites are still separated by at least $`L`$. In the punctured graph, a path between two neighbors of the same removed site had formed an original cycle with the two deleted edges. Its length is at least the original girth minus two, hence at least $`L`$ for large members of the family.

The punctured graph has edge expansion at least $`h_0/2`$. For any connected set $`U`$ of at most half its vertices let $`t`$ count exposed neighbors in $`U`$. Deletion costs exactly $`t`$ crossing edges of the old cut. For $`t\ge2`$ separation gives $`h_0|U|\ge h_0Lt/2\ge2t`$. If $`t\le1`$ and $`h_0|U|\ge2`$, losing at most one suffices. If $`h_0|U|<2`$, the original induced bank is a tree by the girth bound and has width at least five before deletion. This also excludes a disconnected punctured graph by applying the estimate to its smallest component.

Perfectly match the $`10r`$ exposed sites in any pairs. This restores quintic degrees and preserves expansion. Each new edge is monochromatic for the original signs, and every old edge is proper. Different matching edges are at distance at least $`L`$ even after all additions: the first path segment between endpoints of different marked edges must use at least $`L`$ punctured-graph edges. Similarly any cycle using a matching edge has length at least $`L+1`$. The resulting girth exceeds $`7/(h_0/2)`$ and is at least $`g_*`$. The initial coloring has a surplus of $`2r`$ sites in the color class of the perfect matching. By uniqueness of the maximum cut its $`5r`$ defects are the minimum edge bipartization number. Both $`r`$ and the distance in vertex flips to a bisection grow linearly with graph order. The theorem provides at least $`10^r`$ actual three-flows even before clean edges are marked.

The general conjecture still requires an argument for arbitrary four-edge-connected quintic graphs. The cut criterion here can fail when a narrow cyclic bond separates many marked edges on both banks or when no signing has separated defects.

The [physical orientation check](verify_separated_sign_defect_flows.py) tests the simultaneous moves in a triangle-free 158-vertex quintic graph. It chooses one of ten majority-defect moves, one of five opposite-defect moves and one of two neutral moves. Tail-slot augmentation realizes all 100 different prescribed bisections on the 395 original edges. This finite calculation checks the mode construction and its physical orientations independently of the asymptotic expansion condition.

# Physical representatives for switches of both colors

Let $`H`$ be a finite simple connected bipartite graph, quintic when its $`q`$ labelled ports are included. Select the incidences oriented from $`A`$ to $`B`$. Each vertex has selected degree one or four, and call those of degree four switched. The specified sites are the port owners and any $`m`$ additional ordinary vertices. Put $`b=q+m`$. For an orientation let $`a,c`$ count switches outside the specified sites in $`A,B`$ respectively. Its number of **neutral pairs** is $`\min(a,c)`$. Once the boundary signs and the modes of the specified sites are fixed, the difference $`a-c`$ is determined by the two selected-degree sums.

**For every fixed $`h\ge1`$ there is a list of $`O_h((b+1)^{9h})`$ physical sites preserving every pair of switch counts with $`\min(a,c)\le h`$, for every boundary prescription and every choice of specified modes.** An exact weighted contraction has $`O_h((b+1)^{27h})`$ edges. The bounds apply in particular at internal cyclic connectivity eight. The data can be found by finite linear algebra and minimum cuts. These bounds concern the size of the physical graph retained. The result for $`h=0`$ has [cubic list size and a fifth-power bound on edges](THREE-PATH-EXCHANGES-AND-PHYSICAL-REPRESENTATIVES-FOR-REMOTE-SWITCHES.md).

The first reduction is stronger than including all switched sites in a single bounded-size set system. Fix the earlier cubic-size list on the majority side. If there are $`s`$ minority switches, all but at most $`3s`$ majority switches can be moved into this *same* list, with the actual minority switches kept at their original vertices. The number of majority switches may grow with $`b`$.

## Moving the majority with the minority fixed

Use the earlier common reference given by a five-edge-coloring, and its unit residual network for the ordinary selected degrees. Treat $`A`$ as the majority side first. Provide the specified sites with five source and five sink stubs each, outside $`A`$ sites with triples of source stubs, and outside $`B`$ sites with triples of sink stubs. All stubs are distinct, and the source stubs cannot be entered and the sink stubs cannot be left. On the directed line graph use the path matrix $`L=(I-D)^{-1}`$ with independent arc variables over a rational function field. Its source-to-sink minor is nonzero exactly when the requisite slots can be linked by disjoint paths. This gives precisely the integer physical routing of the signed degree changes. Adding unused candidate sink stubs does not change the submatrix on the old sinks since the new sinks are dead ends.

Let $`Y`$ be the specified sink slots and $`W`$ their coordinate space, of dimension at most $`5b`$. For each candidate in $`A`$ take the exterior product of the three row vectors of its source stubs restricted to $`Y`$. Retain an actual basis $`C_A`$ of this family, meaning the physical sites whose products form a basis of its span. Thus $`|C_A|\le\binom{5b}{3}`$. This list is independent of every minority choice.

Now fix a successful trial with $`s`$ actual minority sites and let $`J`$ be the coordinate space of their $`3s`$ sink stubs. Read the same source rows on $`W\oplus J`$ and write $`g_v`$ for the exterior triple of candidate $`v`$ there. For each omitted $`v`$ choose coefficients with
```math
 g_v=\sum_{u\in C_A}t_{v,u}g_u+e_v,\qquad
 e_v\in J\wedge\bigwedge\nolimits^2(W\oplus J).
 \tag{NP1}
```
Such coefficients exist by projection to $`\bigwedge^3 W`$. Wedge all actual majority triples, the required individual specified source rows, and a coordinate unit vector in $`W`$ for every unused specified sink. The result is a nonzero top exterior product by the original feasible routing. Expand by (NP1). Any term containing more than $`3s`$ errors vanishes because the exterior degree in $`J`$ is then greater than its dimension. Some nonzero term remains with at most $`3s`$ errors. Replace each of these errors by its defining difference and expand again. A nonzero term now uses only actual physical triples, at most $`3s`$ from outside $`C_A`$. A repeated triple would give zero. This proves the claimed relocation with the same counts, the same specified demands and exactly the original minority sites.

## Representing the remaining joint choices

Return to the first expansion in (NP1), keeping a nonzero term *before* substituting back for the errors. Call its $`s`$ minority sites and $`r\le3s`$ outside majority sites contributing error factors the exceptional sites. For these fixed counts consider all such packets of physical sites. The packet has $`d=3r`$ source slots and $`e=3s`$ sink slots, ordered once and for all. Its exterior choices use source slots from a set $`P`$ consisting of the specified source slots and the triples at $`C_A`$, of total size $`O((b+1)^3)`$. The exterior sink set is $`Y`$, of size $`O(b+1)`$.

The projection coefficients $`t_{v,u}`$ in (NP1) are chosen once from the rows on $`Y`$, independently of the minority sites. Index a vector for each packet by pairs $`(P_0,Y_0)`$ of external subsets, with $`i=|P_0|`$, $`j=|Y_0|`$, and $`i+d=j+e`$. For this packet write $`J'`$ for its minority sink slots. For ordinary source triples arranged as a slot list $`I`$ start with the determinant
```math
 \det\begin{pmatrix}
     0 & L[P_0,J']
     \\ L[I,Y_0] & L[I,J']
 \end{pmatrix}.                                                    \tag{NP2}
```
Order the slots of each successive source triple as a block of three rows. To define the actual coordinate, expand each of the $`r`$ error factors as its physical triple minus a linear combination of retained triples. Sum (NP2) with the resulting coefficients and row lists $`I`$. This operation is well defined by alternation and multilinearity in the exterior triple of each block. Some row slots may coincide after substitution. The zero upper-left block is imposed on the first $`i`$ rows even in that case.

For an external trial use its actual active source slots $`X\subseteq P`$ and sink slots $`Z\subseteq Y`$. When $`|X|+d=|Z|+e`$, its determinant with packet errors inserted is a linear functional on the coordinates just defined. For ordinary triples this follows by expanding the determinant on rows $`X,I`$ and columns $`Z,J'`$, grouping permutations by which exterior rows $`P_0`$ meet packet columns and which exterior columns $`Y_0`$ meet packet rows. What remains is $`\det L[X\setminus P_0,Z\setminus Y_0]`$ times (NP2), with the sign of reordering the fixed row and column positions. That sign is independent of the identity of the packet. The zero block enforces exactly this grouping. Linearity extends the formula to errors. The nonzero term from the first expansion gives a packet with nonzero functional for this external trial: wedging the unused sink unit vectors just removes their columns.

Each of the first $`i`$ rows in (NP2) lives entirely in the $`e`$ minority sink coordinates. Every packet error also contributes exterior degree at least one in these same coordinates by (NP1), after restricting $`W`$ to $`Y_0`$. Thus a nonzero coordinate requires $`i+r\le e`$. It also requires $`j=i+3r-3s\le2r`$. Select actual physical packets forming a basis of these vectors. For the given counts the number retained is at most
```math
 \sum_{\substack{0\le i\le3s-r,\ 0\le j\le2r\\i+3r=j+3s}}
     \binom{|P|}{i}\binom{|Y|}{j}
 \ =\ O_h((b+1)^{9s-r}),                                         \tag{NP3}
```
since $`3i+j\le9s-r`$. Whenever some packet gives a nonzero functional, a retained one also does. Now expand its errors back into physical triples in the *full determinant*, where every original row sees all the columns. A nonzero term uses distinct physical triples from the retained packet and $`C_A`$. It has exactly the original number of majority switches and exactly $`s`$ minority switches. This proof is a bipartite version of linear representative sets for delta-matroids with additional restrictions from the projected triples. [Wahlström, *Representative set statements for delta-matroids and the Mader delta-matroid*, Theorems 7–8](https://arxiv.org/abs/2306.03605).

Take the union of the sites of these packets over $`0\le s\le h`$, $`0\le r\le3s`$, and adjoin $`C_A`$. Repeat in the opposite residual orientation with the colors exchanged. This gives the stated physical list since each packet has at most $`4h`$ sites. To test all choices on it, give each ordinary edge the two directed capacities four and one from the [scaled matching cut test](THREE-PATH-EXCHANGES-AND-PHYSICAL-REPRESENTATIVES-FOR-REMOTE-SWITCHES.md#a-contraction-that-tests-the-remaining-choices). If the number of candidate and specified sites is $`k`$, the line-graph cut-covering argument there retains $`O(k^3)`$ ordinary edges and all terminal-to-terminal minimum capacities for disjoint subsets, with other terminals free. Also retain every terminal incidence and contract the remaining edges. Every tested integral mode assignment then passes on the contraction exactly when it lifts on $`H`$. Trying the assignments on the list gives exact feasibility and the exact minimum up to the tested minority count. The quotient has directed weights and may have vertices of degree above five.

## What a minimum with both colors forces at cyclic width eight

Fix a feasible prescription and the modes of all specified sites and choose an extension with the fewest neutral pairs. For any two switched outside sites $`v\in B`$ and $`u\in A`$, cancelling both lowers the two selected degrees by three. In the unit residual network of this *actual* extension that change is a three-unit demand from $`v`$ to $`u`$. By minimality it cannot be routed. There is a shore $`X`$ containing $`v`$ and avoiding $`u`$ with at most two outgoing residual arcs. One can choose both shores connected in the ordinary graph: keep just the component of $`v`$ in $`X`$, and then add every complementary component other than the component of $`u`$. The first move cannot increase outgoing capacity, and the second adds components with no edges to the remaining complement.

Suppose every port owner has at most two ports, is monochromatic, and uses the guarded mode (switch exactly when its ports are selected). Then every ordinary vertex has at least one residual arc in each direction. At a switched unmarked $`B`$ vertex four ordinary arcs are outgoing, and at a switched unmarked $`A`$ vertex four ordinary arcs are incoming. Write $`\beta(X)=|E(H[X])|-|X|+1`$ for the cycle-space dimension of the connected shore and let $`c^+(X)\le2`$ count its outgoing ordinary residual arcs. Then
```math
 \beta(X)=1+\sum_{w\in X}(\deg^+(w)-1)-c^+(X)
       \ \ge\ 3|\{w\in X\cap B:w\text{ is a switched nonowner}\}|-1 .
 \tag{NP4}
```
The same formula with incoming degrees on the complementary shore bounds its cycle-space dimension below by three times the number of switched nonowner $`A`$ vertices there, minus one. In particular each shore has at least two independent cycles. If internal cyclic connectivity is at least eight, this physical bond has at least six arcs in the reverse direction. These conditions hold for *each* opposite pair in a minimum extension, although different pairs can have different separating bonds. A uniform bound on their number of neutral pairs at cyclic width eight would convert the bounded-budget tests into a uniform physical kernel there.

## A fixed four-port trace can require any number of neutral pairs

For every $`n\ge1`$ there is a simple quintic bipartite piece with four distinct port owners and a prescribed trace for which the minimum neutral count is exactly $`n`$. There are two kinds of cells, each with two ports incoming on its left at $`B`$ and two outgoing on its right at $`A`$ in the orientation constructed below.

* A cell that forces a pair starts with $`K_{6,6}`$, the labels on each side running from zero to five. Delete the edges
```math
 (0,0),(0,1),(0,2),(1,0),(2,0),(3,3),(4,4),(5,5),
```
where the first coordinate labels $`A`$. Give the vertex zero on each side two ports. When the four prescribed port directions are selected, both these vertices must switch. All others can stay default. Select the internal edges
```math
 (0,3),(0,4),(3,0),(4,0),(1,5),(2,1),(5,2).
```
* A spacer is $`K_{5,5}`$ minus $`(0,0),(1,1)`$. Its singly deficient vertices carry its ports. With all ports selected a perfect matching of the remaining $`K_{3,3}`$ puts every vertex in the default mode.

Start and end with spacers and alternate the two kinds, using $`n`$ cells of the first kind. Join each pair of right-hand ports to the two left-hand ports of the next cell. The spacers' two owners are distinct, so no parallel edges are introduced. Prescribe both leftmost ports towards the chain and both rightmost ports away from it. Each cell has four unit boundary signs summing to zero modulo three. Their integer sum is even and lies between minus four and four, hence is exactly zero. Starting at the left, both wires at every seam therefore point forward. At each cell of the first kind the two incoming wires at its $`B`$ owner and the two outgoing wires at its $`A`$ owner are all selected. Each such owner has selected degree four. This forces at least $`n`$ switched vertices of each class outside the four original port owners. The explicit selections give exactly $`n`$ and also leave the four original owners default. The net quota imbalance of the two classes is zero.

The piece is edge-well-linked for its four ports in the usual weak sense: any cut has at least the smaller port count as its width. Indeed every internal cell edge lies on a cycle (on nonzero labels the first cell contains a bridgeless $`K_{5,5}`$ minus three disjoint edges, and each omitted vertex has three neighbors in this core; the spacer is itself bridgeless), and each joining wire is on a cycle through its partner and the connected cells. Thus every nontrivial cut has width at least two. The two-edge seams have cycles and two original ports on both sides. They establish cyclic connectivity exactly two and also show why the example does not satisfy [strict linkage](BOUNDED-INTERFACES-AND-STRICTLY-LINKED-BIPARTITE-PIECES.md).

The example rules out bounding the minimum neutral count by the boundary size under weak linkage alone. Whether stricter linkage and the eight-edge lower bound on nontrivial physical cuts bound that minimum remains open. For each fixed neutral budget the representative theorem applies without these extra hypotheses.

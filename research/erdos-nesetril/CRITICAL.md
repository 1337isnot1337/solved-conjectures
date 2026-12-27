# Strong edge coloring in degree five across six-edge cuts

OpenAI Codex and Cinna Davis, 26 December 2026

For finite simple graphs of maximum degree at most five, we prove a strong 29-edge-coloring theorem with a bound on the number of edges of large degree sum. We also give a tree decomposition criterion that allows arbitrarily many such edges. The unrestricted 29-color question remains open here.

Erdős problem 149 asks for $`5\Delta^2/4`$, which gives 31 colors at degree five by integrality. The parity refinement recorded by Faudree, Schelp, Gyárfás and Tuza in Conjecture 1, page 206, and by Cranston in Conjecture 28 asks for $`\Delta^2+\lfloor\Delta/2\rfloor^2`$, giving 29. The construction of Faudree, Schelp, Gyárfás and Tuza shows that 29 can be necessary. Replace the vertices of a five-cycle by independent sets of consecutive sizes $`3,3,2,2,2`$, joining consecutive sets completely. The maximum degree is five. All $`9+6+4+4+6=29`$ edges pairwise conflict, since even two disjoint links of the cycle have a link joining their ends.

- <https://www.erdosproblems.com/149>
- <https://users.renyi.hu/~gyarfas/Cikkek/52_FaudreeSchelpGyarfasTuza_TheStrongChromaticIindexOfGraphs.pdf#page=2>
- <https://arxiv.org/pdf/2210.05915v4#page=20>

## Statements

Throughout, $`G`$ is finite and simple with $`\Delta(G)\le 5`$. Two distinct edges **conflict** if they share a vertex or an edge joins their endpoints. A strong coloring gives them different colors. Its color classes are induced matchings. The conflict graph $`H=L(G)^2`$ has the edges of $`G`$ as vertices. A restriction of $`H`$ keeps all conflicts witnessed in $`G`$, including those witnessed by edges outside the restriction. An edge $`uv`$ is **high** if $`d_G(u)+d_G(v)\ge 9`$ and **low** otherwise. Write $`M`$ for the total number of high edges in $`G`$.

**Theorem 1.** Suppose $`G`$ has the fewest vertices among all graphs in this class without a strong 29-edge-coloring. Each cut with at least three vertices on each shore has at least seven edges. Each cut with at least two vertices on each shore has at least six edges. Moreover, $`G`$ is 3-connected and in every separation of order three with both exclusive sides nonempty, one side together with the separator induces a claw centered at its only exclusive vertex.

**Theorem 2.** Assign the vertices of $`G`$ to nodes of a finite nonempty tree. Route each graph edge along the unique path between its assigned nodes, allowing a path consisting of one node. Suppose each tree edge carries at most six routes. At each node count

- every route passing strictly through the node,
- each route ending there from another node if its graph endpoint there has degree at least four,
- each one-node route there if its graph edge is high.

If this count is at most **32** at every node, then $`G`$ has a strong 29-edge-coloring. In particular it suffices to count all routes containing each node, including their ends.

**Theorem 3.** Let $`J`$ be an induced subgraph of $`H`$ minimal under vertex deletion subject to $`\chi(J)>29`$. If a low edge belongs to $`V(J)`$, then $`\overline J`$ is connected, $`|V(J)|\ge 59`$ and $`M\ge 40`$. Thus for $`M\le 39`$, the graph $`H`$ is 29-colorable if and only if its restriction to the high edges is 29-colorable. This equivalence concerns existence. Prescribing a particular coloring on the high edges is outside its scope.

**Theorem 4.** If $`M\le 32`$, then $`G`$ has a strong 29-edge-coloring. The number of low edges is unrestricted.

The proof of Theorem 4 uses the computer-assisted strong clique bound of Lu, Qiao, Ying and Song. The same input enters Theorem 2 only through its one-node case. With 29 in place of 32 both conclusions follow from Theorem 3 and the cut argument below without the strong clique bound. Theorems 1 and 3 also avoid that input.

## Joining the two shores

We give a construction that works whenever the specified temporary graphs on the two shores admit strong 29-edge-colorings. In Theorem 1 the number of host vertices decreases. In Theorem 2 the number of tree nodes decreases. These uses of the construction require no extension of a prescribed coloring.

For a related use of contraction and permutation of colors across a cut of size at most three, see Hu, Kong and Xue, Claim 3.3, <https://arxiv.org/pdf/2611.25381v1#page=6>. Their setting permits parallel edges and bounds the sum of adjacent degrees by nine. Here the sums can reach ten. We use separate palettes, temporary stars and added edges between boundary vertices. The main difficulty at six crossings is to leave enough compatible pairs of colors when a single new vertex can accommodate only five edges.

### Lists and completion of the permutation

Let $`L,R`$ be the shores, $`C`$ the crossing edges and $`m=|C|\le 6`$. A boundary vertex $`v`$ has positive cut degree $`k(v)`$, the number of crossing edges incident with it. The interior edges of a shore are its original induced edges. Color both interiors, possibly by coloring enlargements described below and keeping the colors of original edges. Use separate copies of the 29 colors.

Write $`P(v)`$ for the colors on interior edges at $`v`$, and $`T_L,T_R`$ for the unions of these palettes over the respective boundaries. For $`e=ab\in C`$ with $`a\in L`$, let $`A(e)`$ be the left colors for which no interior edge of that color conflicts with $`e`$ in $`G`$. Define $`B(e)`$ on the right. We have

```math
|A(e)|\ge 29-5(5-k(a))-4(k(b)-1)
=9+5(k(a)-1)-4(k(b)-1).
```

Indeed, the interior neighbors of $`a`$ account for at most five incident edges each, including all interior edges at $`a`$. Each other cut neighbor of $`b`$ accounts for at most four more. Interchanging shores gives the bound for $`B(e)`$.

The pairs of colors that cannot be identified because of conflicts between opposite interiors form exactly

```math
F=\bigcup_{ab\in C}P(a)\times P(b).
```

A crossing edge is the only possible connector between two such interior edges. Assign each $`e`$ a pair from $`A(e)\times B(e)`$ outside $`F`$. Use distinct first coordinates and distinct second coordinates, allowing two nonconflicting crossings to share one pair. This gives a partial bijection. Any completion avoiding $`F`$ gives a strong coloring by identifying paired colors. A useful observation is that if another crossing conflicts with $`e`$, its rectangle misses $`A(e)\times B(e)`$. A shared endpoint or a same-shore adjacency excludes one incident palette. A crossing connector makes one endpoint another cut neighbor of an endpoint of $`e`$, again excluding its incident palette. The rectangle of $`e`$ itself also misses this product.

After fixing just the crossing pairs, let $`r`$ colors remain unused on each side. By Hall's marriage theorem, failure of completion gives nonempty sets $`X,Y`$ of remaining colors on opposite shores with

```math
X\times Y\subseteq F,\qquad |X|+|Y|\ge r+1.
```

Indeed, take a deficient set and the complement of its allowed neighborhood. We have $`r\ge 29-m\ge 23`$ and $`|F|\le 16m\le 96`$. If both sizes are at least six, their product is at least $`6\cdot18=108`$. Suppose the smaller size is five. Each of its colors must forbid at least 19 others. Count a color at $`v`$ once for each of its $`k(v)`$ crossing incidences. An incidence forbids at most four colors, so the five colors cost at least 25 incidences in total. Each shore has at most $`\sum_v k(v)|P(v)|\le 4m\le 24`$ over its boundary. Hence the smaller size is at most four.

For $`m\le 5`$ we have $`r\ge 24`$, so the side sum is at least 25 and the larger size at least 21. A single color forbids at most $`4m\le 20`$. This proves completion for such cuts.

For $`m=6`$ call a shore **safe** if no color occurs on all six crossing incidences and fewer than four colors occur on at least five incidences each. A smaller side of size at most three needs a color forbidding at least 21 partners. A side of size four needs four colors each forbidding at least 20. Either way this shore fails safety. The larger side needs at least 20 boundary colors. Consequently completion follows if both shores are safe, if both boundary unions have size at most 19, or if one shore is safe and its own union has size at most 19.

### Temporary graphs

**A star.** Add a new center adjacent to at most five specified distinct boundary vertices. The colors of its new edges are distinct. Call the color at each specified vertex its reservation. It avoids every specified incident palette and all colors on interior edges meeting an interior neighbor of its own endpoint. In particular the reservation at $`a`$ belongs to $`A(ab)`$ when every cut neighbor of $`b`$ was specified. Specifying the whole boundary makes each reservation compatible with every opposite color as far as $`F`$ is concerned.

**Additional boundary edges.** Give $`v`$ exactly $`k(v)`$ tokens. Repeatedly join two distinct nonadjacent vertices with tokens, using one token at each, until this is impossible. Any legal first pair may be prescribed. The remaining vertices with tokens form a clique. In a coloring of the enlarged graph a fixed original interior color occurs at at most one end of each new edge, since the ends were nonadjacent originally. On a clique the color can occur at at most two vertices, the ends of one original edge.

For six crossings and at least three boundary vertices this yields a safe shore. The first new edge prevents a color from occurring on all incidences. If no edge was added, the original boundary clique prevents it. With six unit tokens and $`g`$ added edges, a color occurs on at most $`g+\min(2,6-2g)\le 4`$ incidences. If some vertex has cut degree at least two, every color occurring on at least five incidences occurs there, and its incident palette has size at most three.

**A bound on the union.** When all six endpoints on a shore are distinct, its boundary palettes have at most 24 entries in total. One color on all six saves five repetitions in the union, giving size at most 19. Four colors each occurring at least five times save at least sixteen, giving size at most eight. Thus failure of safety always gives the first bound in this setting.

All temporary edges use available degrees at old vertices and preserve simplicity. We specify the one construction with two new centers below.

### At most five boundary vertices on each shore

An empty cut needs only the interior colorings. Otherwise use a star on each whole boundary. When $`m=6`$, each union has size at most $`5\cdot5-6=19`$ by summing the interior degrees. Completion will therefore work for every $`m\le 6`$.

Assign all but possibly one crossing to distinct endpoints supplying reservations. Throughout this assignment of reservations, degrees refer to the bipartite cut graph. First assign any edge with a leaf to a leaf, choosing one if both ends are leaves.

- If a vertex $`h`$ has degree at least four, assign all remaining edges at $`h`$ to their other ends. At most two edges avoid $`h`$, so every other vertex has cut degree at most three. If one of them has two nonleaf ends, the two avoiding edges share their endpoint on the shore of $`h`$. The other endpoint of that nonleaf edge must touch $`h`$. Assign one such edge to the shared endpoint. A second such edge completes a four-cycle through $`h`$. Leave it unassigned.
- If all degrees are at most three, a component with more edges than vertices has at most five vertices. Simplicity and bipartiteness force six edges on five vertices, giving $`K_{2,3}`$. Leave one edge of this component unassigned if it occurs. After removing it and the leaf assignments, each remaining component is a tree or has one cycle. Orient cycles cyclically and their attached trees away from the cycle. Orient a tree away from an arbitrary root. Assign each edge to its head. These heads are distinct and avoid the previously used leaves.

A leaf reservation leaves at least nine colors on the opposite list. Every other chosen endpoint has original cut degree at most three opposite one of cut degree at least two, leaving at least $`9+5-8=6`$. Pair the reservations one at a time, avoiding all opposite reservations and earlier choices there. They exclude at most five colors, one per other edge.

On the possible unassigned edge both lists have size at least six. At least one unused color remains in each. In $`K_{2,3}`$ every crossing conflicts with this edge. In the four-cycle case the remaining crossings outside the cycle are incident with $`h`$ and also conflict with it through the cycle. By the rectangle observation any surviving pair works. Complete the permutation.

### Six distinct left endpoints and no right leaf

In all remaining cases $`m=6`$ and, after interchanging shores if needed, the crossings are $`e_i=a_i b_i`$ with six distinct left ends $`a_i`$. First suppose all right cut degrees are at least two. Their partitions are $`4+2,3+3,2+2+2`$. Split the indices into two nonempty groups of size at most four, keeping equal right ends together. On the left use two adjacent new centers, each joined to the left vertices of one group. Each center has degree at most five. All six reservations are distinct because the centers are adjacent. Each lies in its left list and avoids the incident palettes of its group. Its forbidden partners can occur only at other right vertices, at most six colors. Each right list has size at least 14, allowing distinct choices even after five earlier ones.

With three right vertices use the additional boundary edges on the right. That shore is safe and its union has size at most nine. With two right vertices add their edge if absent. This makes the two original incident palettes disjoint. If the edge already existed, its own color is their only possible common color. Pair that color with the color of the edge between the left centers. The latter avoids the left union and all reservations, and the former is excluded from every right crossing list.

After these choices at least 22 colors remain per shore. Each remaining right color occurs at at most one boundary vertex and forbids at most $`4\cdot4=16`$ left colors. At most $`2\cdot5-6=4`$ right colors occur on the boundary. A nonempty forbidden rectangle has side sum at most 20, so completion succeeds.

### Six distinct left endpoints and a right leaf

Choose the numbering so that $`k(b_6)=1`$. Use a single left star at $`a_1,\ldots,a_5`$, giving reservations $`x_i\in A(e_i)`$ for $`i\le 5`$. The only possible forbidden partners of $`x_i`$ lie in $`P(b_6)`$, and even these require $`x_i\in P(a_6)`$. At most four reservations have this property.

Suppose first the left shore is safe or some right endpoint repeats. Use the additional boundary edges on the right. With at least three right boundary vertices this makes the shore safe. With two, their cut degrees are five and one, so the first has empty interior palette and safety follows directly. A repetition gives $`|T_R|\le 5\cdot5-6=19`$. These facts guarantee completion in either case. We may choose the first added right edge after seeing the left coloring.

If some $`i\le 5`$ has $`x_i\in A(e_6)`$ and $`e_i`$ does not conflict with $`e_6`$, add $`b_i b_6`$ first. These vertices are distinct and nonadjacent. Its color belongs to both $`B(e_i)`$ and $`B(e_6)`$, since both left endpoints have cut degree one. Give both crossings the pair consisting of $`x_i`$ and this color. The pair avoids $`F`$ since $`x_i`$ is absent from every left boundary palette.

Otherwise use any permitted right construction. Let $`t`$ of the other crossings conflict with $`e_6`$. At most $`t`$ reservations lie in $`A(e_6)`$. We have at least $`9-t`$ choices outside the reservations on the left and at least nine choices on the right. The rectangle observation leaves at most $`5-t`$ rectangles, each of size at most 16. A fresh pair exists because

```math
9(9-t)-16(5-t)=1+7t>0.
```

In either case at most one right color has been used. Match the remaining reservations to distinct right colors. After avoiding that color and all forbidden partners each list has size at least $`9-1-4=4`$. If five lists remain, at least one reservation has no forbidden partners and has at least eight choices. Choose for that list last.

It remains to treat a matching cut with an unsafe left coloring. Try a star on the right omitting index six. If this gives a safe right coloring, interchange shores and use the preceding construction with a new coloring of the other shore. Otherwise keep both star colorings. Both unions have size at most 19. We will take a fresh pair for $`e_6`$, then match the five reservations as above.

If either union has size at most eight, call that side the right. A right list of size at least nine has a color outside the union. On the left at least four choices survive the five reservations. Otherwise each shore has a color present at all six boundary vertices. Its sixth list excludes that color. In the product of the sixth lists with the left reservations removed, each of the other five rectangles thus has at most three colors in each coordinate. To cover at least four left choices for each of at least nine right choices would require at least eighteen right occurrences in these rectangles. Only fifteen are available. This gives the fresh pair and completes the joining argument.

## Proof of Theorem 1

For cuts of size at most five the temporary graphs each use at most one new vertex, so minimum order supplies all requested colorings if each shore has at least two vertices. For six crossings at most two new vertices are needed, so three vertices per shore suffice. We also proved that six crossings with at most five distinct ends on each shore require just one new vertex per shore. In each case joining gives a contradiction.

For any edge $`uv`$ write

```math
S(uv)=(N_G(u)\setminus\{v\})\cup(N_G(v)\setminus\{u\}).
```

The edges conflicting with $`uv`$ are precisely the edges meeting this set. Thus

```math
d_H(uv)\le 5|S(uv)|\le 5(d_G(u)+d_G(v)-2)\le 40.
```

Deleting a vertex and restoring its edges creates no new conflict between edges avoiding that vertex. A vertex of degree at most two could therefore be deleted and its edges colored greedily on return, since each has at most 25 conflicts. Hence $`\delta(G)\ge 3`$.

Suppose a vertex $`v`$ of degree three has neighbors $`a,b,c`$ with $`ab`$ an edge. Color $`G-v`$ and restore $`vc`$ first. At most 30 edges conflict with it, of which $`va,vb`$ are still uncolored. Now $`b`$ is a common neighbor of $`v,a`$, so $`|S(va)|\le 5`$. Similarly $`|S(vb)|\le 5`$. Each edge has at most 25 conflicts and both can be colored in turn. This contradiction proves that every degree-three vertex has independent neighbors.

At least 30 edges and hence at least twelve vertices are needed for a counterexample. Suppose a set of at most three vertices separates two exclusive shores of at least two vertices each. Distribute the separating vertices between these shores to minimize the cut size. Each distributed vertex has cut degree at most two, since moving a vertex of cut degree at least three would decrease the cut. All crossings touch the separator, so there are at most six. Only a cut of size six with a shore of order two could remain. Both its vertices are exclusive, so the opposite boundary lies in the separator. The one-center construction on each side excludes even this case.

A separator of size at most two cannot isolate a vertex by the minimum degree. This proves 3-connectivity. In a separation of order three one exclusive side must now consist of a single vertex. Its neighborhood is the whole separator and is independent, proving the asserted induced claw.

## Proof of Theorem 3

Call the host edges represented in $`J`$ **retained**. A retained edge is **universal** if it conflicts with every other retained edge. Vertex minimality gives $`\chi(J)=30`$ by restoring a deleted vertex in a fresh color, and $`\delta(J)\ge 29`$ by greedy restoration. Write $`|V(J)|=30+s`$.

### A low edge and the factors of the complement

Fix a retained low edge $`uv`$. Write $`A=N_G(u)\setminus\{v\}`$, $`B=N_G(v)\setminus\{u\}`$ and $`S=A\cup B`$. Since $`29\le d_J(uv)\le 5|S|\le 30`$, there are six distinct neighbors in $`S`$. Thus $`A,B`$ are disjoint and $`d_G(u)+d_G(v)=8`$. Number the ends so that $`(p,q)=(|A|,|B|)`$ is $`(4,2)`$ or $`(3,3)`$. Let $`U`$ count distinct unretained host edges meeting $`S`$. Counting the edges meeting $`S`$ once each gives

```math
30-d_J(uv)=\sum_{z\in S}(5-d_G(z))+|E(G[S])|+U\le 1.
```

At most one of these three terms is positive, and then it is one.

The components of $`\overline J`$ induce factors of $`J`$ joined completely to each other. Their chromatic numbers add, so each factor is vertex-critical. Write $`n_i,k_i,s_i=n_i-k_i`$ for its order, chromatic number and excess. Then $`\sum_i s_i=s`$. A nonsingleton factor has $`k_i\ge 3`$, since the only vertex-critical graphs for one and two colors are $`K_1,K_2`$ and the latter has disconnected complement. By Gallai's bound,

```math
n_i\ge 2k_i-1,\qquad s_i\ge 2,\qquad n_i\le 2s_i+1
```

for such a factor. To use the critical graph version, take a subgraph minimal with the same chromatic number. It spans the factor by vertex criticality. Edge deletions preserve connectivity of its complement. See Stehlík, Corollary 2, <https://www.sciencedirect.com/science/article/pii/S0095895603000698>, and Fukasaku, Furuya and Higashitani, Theorem C, <https://arxiv.org/pdf/1911.09799v1#page=3>.

Every vertex of factor $`i`$ has at least $`k_i-1`$ neighbors inside the factor, hence at most $`s_i`$ nonneighbors in the whole join. The edge $`uv`$ has at least $`s-1`$ nonneighbors because $`d_J(uv)\le 30`$. Its factor therefore leaves at most one unit of excess for all others. They are singletons and hence universal. The factor containing $`uv`$ has size at most $`2s+1`$ even if it is a singleton, so there are at least $`29-s`$ universal edges.

For $`s\ge 12`$ a universal edge would have more than 40 conflicts. Thus there are no other factors, $`\overline J`$ is connected and Gallai gives $`|V(J)|\ge 2\cdot30-1=59`$. We next exclude the smaller values of $`s`$.

### Counting universal edges near the low edge

Call the six edges from $`u,v`$ to $`S`$ the arms. Call an edge from $`S`$ to a vertex outside $`S\cup\{u,v\}`$ a spoke. Every universal edge other than $`uv`$ meets $`S`$. We show that **at most fourteen** universal edges are spokes or lie inside $`S`$.

For an outside vertex $`w`$ write $`a=|N_G(w)\cap A|`$, $`b=|N_G(w)\cap B|`$ and $`h=a+b\le 5`$. If $`zw`$ is universal with $`z\in A`$, each retained arm $`vt`$ with $`t\in B`$ requires $`wt`$ or $`zt`$. Indeed $`wv`$ and $`zv`$ are impossible. The same rule holds with the parts exchanged.

**All arms retained and no edge from $`A`$ to $`B`$.** A universal spoke from $`A`$ requires $`b=q`$ and one from $`B`$ requires $`a=p`$. Both types at $`w`$ would require six neighbors. The number at $`w`$ is thus at most $`\max(0,h-2)\le 3h/5`$. There are at most 24 spokes, giving at most fourteen universal ones by integrality. If an edge lies within one part, there are at most 22 spokes, hence at most thirteen universal ones plus that edge.

**An arm is unretained.** The deficit identity forces $`S`$ independent, all its degrees five and all 24 spokes retained. When $`h=5`$, let $`t`$ be the unique vertex of $`S`$ missed by $`w`$. A universal spoke $`zw`$ must conflict with the four spokes from $`t`$. Since $`w`$ has no neighbors outside $`S`$ and $`zt`$ is absent, $`z`$ would need to see all four outside ends. It already sees its center and $`w`$, an impossibility.

For $`h\le 4`$ contributions from both parts would require the five retained arm endpoints at $`w`$. If each part has at least two retained arms, the contribution is at most $`\max(0,h-2)\le h/2`$, giving twelve in total. The remaining split is $`4+2`$ with only one retained arm on $`B`$. A universal spoke from $`B`$ needs all four neighbors in $`A`$ as well as its own end in $`B`$. A universal spoke from $`A`$ needs $`w`$ adjacent to the one retained arm endpoint in $`B`$. There are at most four such outside vertices, each contributing at most three. This again gives twelve.

**An edge $`z_0t_0`$ with $`z_0\in A,t_0\in B`$.** This is the only edge in $`S`$. All arms and all 22 spokes are retained. A universal spoke from an ordinary endpoint, meaning one different from $`z_0,t_0`$, requires all opposite vertices at $`w`$. One from an exceptional endpoint can miss only its exceptional partner.

For $`h\le 4`$ both parts cannot contribute. With an ordinary contributor from $`A`$ and any contributor from $`B`$, one needs $`q+(p-1)=5`$ neighbors, and likewise in reverse. The two exceptional contributors together need all six, since both exceptional ends are then present. A lone contributor needs $`h\ge 2`$. Two or more on one side include an ordinary endpoint and require at least two opposite neighbors. The count at $`w`$ is at most $`h/2`$.

For $`h=5`$, one part alone contributes at most three by the same rule. With contributions from both parts, there is an ordinary contributor, say from $`A`$ after exchanging the names of the parts if necessary. All of $`B`$ occur at $`w`$. The only possible universal spoke from $`B`$ is $`t_0w`$, forcing all of $`A`$ except $`z_0`$ to occur. More than three contributions require $`|A|=4, |B|=2`$ with all three ordinary spokes from $`A`$ universal as well as $`t_0w`$.

In this last configuration each of the three outside neighbors $`w'`$ of $`z_0`$ must be adjacent to all three ordinary vertices of $`A`$. Indeed $`z_0w'`$ must conflict with their spokes to $`w`$, which has no neighbors outside $`S`$ and misses $`z_0`$. There is no edge within $`A`$. Thus each $`w'`$ sees all four vertices of $`A`$ and at most one in $`B`$. Its only possible universal spokes are from $`z_0`$ and that one vertex of $`B`$. All spokes from $`A`$ have now been accounted for, since each ordinary vertex sees $`w`$ and the three vertices $`w'`$. No further outside vertex can support a universal spoke from $`B`$ without neighbors in $`A`$. The total is at most $`4+3\cdot2=10`$ universal spokes.

In every other configuration with $`z_0t_0`$, the bound of $`3h/5`$ per outside vertex gives at most thirteen universal spokes. Including the single internal edge proves the bound of fourteen in every case.

For $`0\le s\le 6`$, even adding all arms and $`uv`$ gives at most 21 universals, fewer than $`29-s`$. For $`7\le s\le 9`$ a universal needs at least 36 conflicts. This excludes $`uv`$ and any arm at a center of degree at most four by the bound on $`d_H`$. At most four arms remain, giving at most eighteen universals, again too few. For $`s=10,11`$ even an arm at a degree-five center has at most 38 conflicts. Its other neighbors include the opposite center of degree three, so their degree sum is at most $`7\cdot5+3`$. The required number of conflicts is at least 39, leaving at most fourteen universals. This excludes every remaining $`s`$.

### Charging high edge ends

Apply the deficit identity separately to each retained low edge. It has type $`(3,5)`$ or $`(4,4)`$. Its six other neighbors are distinct, all of degree five with at most one exception of degree four. We assign four different ends of high host edges to each retained low edge without assigning any end twice.

- At a $`(3,5)`$ edge use the four other incidences at its degree-five endpoint. All are high and no second retained edge of this type can use that vertex.
- The retained $`(4,4)`$ edges form isolated edges and paths of length two on their incident vertices. Indeed each such edge has at most one further degree-four neighbor at its two ends together, and those ends have no common neighbor. This excludes branching, triangles and paths of length three. An isolated edge supplies at least five high incidences at its ends. A two-edge path supplies three at each outer vertex and two at its middle vertex, since the adjacent low edge already uses each edge's one possible deficit. Give one middle incidence to each edge.

The second group uses degree-four ends, disjoint from the first group's degree-five ends. Opposite ends of a high edge may both be used. Hence in the presence of a retained low edge,

```math
59\le |V(J)|\le M+\lfloor 2M/4\rfloor,
```

which requires $`M\ge 40`$. For $`M\le 39`$, a failure of 29-colorability therefore has a witness entirely inside the restriction to high edges. The converse follows by restriction, proving Theorem 3.

## Proof of Theorem 4

We use the following external input for simple graphs of maximum degree at most five.

```math
\omega(L(G)^2)\le 5^2+\lfloor 5/2\rfloor^2=29.
```

This is the $`D=5`$ case of Zhijun Lu, Chengshuo Qiao, Qirui Ying and Huimin Song, supplementary Lemma S4.8, page 69, <https://raw.githubusercontent.com/rewere143-cell/fgst-strong-clique/c1b0f89f93869df5075e2cb8643bae42601803a1/manuscript/Supplementary-Proofs-and-Computational-Verification.pdf#page=69>. Their general strong clique theorem is Theorem 1.3, <https://arxiv.org/pdf/2611.38638v1#page=3>. The simple-graph lemma uses rational certificates for two marked five-cycle estimates and a finite check at 30 marked edges. We use the stated clique bound without an equality characterization. We have not independently replayed these certificates or the finite check. The authors describe both in <https://github.com/rewere143-cell/fgst-strong-clique/blob/c1b0f89f93869df5075e2cb8643bae42601803a1/manuscript/Supplementary-Proofs-and-Computational-Verification.tex#L13522-L13566> and report their results at <https://github.com/rewere143-cell/fgst-strong-clique/blob/c1b0f89f93869df5075e2cb8643bae42601803a1/VERIFICATION.md#L14-L24>.

### The only possible join

Suppose $`M\le 32`$ and take a minimal obstruction $`J`$ as in Theorem 3. Every retained edge is high, so $`30+s=|V(J)|\le 32`$. If the complement components were all singletons, we would have a clique of size 30, excluded by the external input. This is the only use of that input in the proof.

Each nonsingleton factor consumes at least two units of excess by the factor argument above. Thus $`s=2`$ and there is exactly one such factor, with chromatic number at least three and at most $`s+1=3`$. It has five vertices. A vertex-critical 3-chromatic graph is an odd cycle, since a shortest odd cycle must contain every vertex and a chord would give a shorter odd cycle. Thus $`J`$ is the join of $`K_{27}`$ and $`C_5`$. In particular $`M=32`$ and **every high edge of the host is retained**.

Write $`e_0,\ldots,e_4`$ for the five host edges in cyclic order of conflict, with indices modulo five. Write $`W`$ for the union of their endpoint sets. Each $`e_i`$ has exactly 29 neighbors in $`J`$. The other 27 retained edges are universal.

### The host edges within the five-cycle's endpoint set

For a vertex of $`W`$ the indices of its incident cycle edges form a clique of the conflict cycle. There are at most two such indices and a pair must be consecutive. No $`e_i`$ can share an endpoint with each of its two cycle neighbors, since that would make those neighbors conflict with one another.

An additional host edge inside $`W`$ has disjoint index sets at its ends by simplicity. The union of the two sets is a clique in the conflict cycle. Thus each end belongs to a single index, and these two indices are consecutive. The index at distance two from both gives a cycle edge missing this extra edge and having no connector to it. Hence the extra edge cannot be universal and is unretained. All vertices in $`W`$ have degree at least four because their cycle edges are high. Since every high edge is retained, both ends of the extra edge have degree four.

Each $`e_i`$ has a cycle neighbor disjoint from it, so it needs at least one such extra edge as a connector. Consequently $`e_i=a_i b_i`$ with $`d_G(a_i)=5`$ and $`d_G(b_i)=4`$. Each $`b_i`$ is used by an extra edge and therefore belongs to just one index. A shared endpoint must be an $`a_i`$. For disjoint consecutive edges the only possible connector is $`b_i b_j`$.

We must also exclude a connector $`b_i b_j`$ when $`a_i=a_j`$. Write $`r(z)`$ for the number of retained edges at $`z`$. Such a connector makes $`b_j`$ a common neighbor of $`a_i,b_i`$. The set $`S(e_i)`$ of **distinct** other neighbors then has size at most six. It contains $`b_j`$, with $`r(b_j)\le 3`$ because the connector is unretained. Counting retained edges at these distinct neighbors gives

```math
29=d_J(e_i)\le\sum_{z\in S(e_i)}r(z)\le 3+5\cdot5=28,
```

a contradiction.

### Contacts outside the endpoint set

The other neighbors of $`a_i,b_i`$ occupy seven positions counted with multiplicity. Exactly two are in $`W`$, namely $`b_{i-1},b_{i+1}`$, reached through a shared endpoint or the unique connector. Each contributes at most three retained incidences. All neighbors of $`e_i`$ in $`J`$ are counted at these seven positions. If any exterior position contributed at most two, the sum would be at most $`3+3+2+4\cdot5=28`$. Thus every exterior neighbor $`z`$ of $`W`$ has $`r(z)\ge 3`$.

Such a vertex has degree at least four, since every retained edge is high. At degree four at most one of its contacts with $`W`$ is unretained. At degree five every contact with $`W`$ is high and retained. An unretained contact must end at a $`b_i`$ and so concerns only one index.

Call an exterior vertex active if it has a retained edge to $`W`$. At such a vertex $`z`$, mark every index $`i`$ for which $`z`$ sees an endpoint of $`e_i`$, and color the mark red if at least one such contact is retained. At most one marked index is nonred. A red mark forces marks at $`i+2`$ and $`i-2`$. Indeed the retained contact is universal, and its endpoint on $`e_i`$ cannot supply either conflict because those cycle edges do not conflict with $`e_i`$.

The graph of distance-two pairs on the five indices is a cycle. Omit the possible sole marked nonred vertex. The remaining graph is connected, and starting at any red mark the rule forces red marks throughout it. Hence every active vertex sees all five indices. There are at most five active vertices, since each must occupy an exterior position at a fixed $`e_i`$.

Every universal edge meets an active vertex. None lies inside $`W`$, and a retained edge leaving $`W`$ already has such an endpoint. For a universal edge wholly outside $`W`$, its endpoints together must see all five indices. One endpoint has degree five since the edge is high. If inactive it sees none, and a second inactive endpoint could see at most one. This proves the assertion. Five vertices can meet at most 25 edges, contradicting the 27 universal edges. This proves Theorem 4.

## Proof of Theorem 2

Induct on the number of tree nodes. Recompute the degrees and the node counts in each new host. With one node the count is exactly $`M`$, so Theorem 4 applies. With the smaller threshold 29, Theorem 3 alone suffices here by giving all high edges distinct colors in the restriction.

Split the tree at any edge. At most six graph edges cross the resulting cut. In each retained half place any new centers at the node incident with the removed tree edge. The temporary graphs used in the joining argument obey the same bounds, as follows.

- An edge to a new center uses the retained portion of the route of one removed crossing at its old endpoint. An edge between old boundary vertices uses a path contained in the union of the two retained portions supplying its tokens. These portions both reach the split node. Each original crossing is used at most once in each half. The edge between two new centers stays at one node. Thus tree edge loads cannot increase.
- A new path passing strictly through a node has a supporting crossing passing strictly through it there. An old endpoint of a supporting crossing in this half is still an endpoint of the new path. At a counted old endpoint the original degree was at least four, since old degrees cannot increase. At a new center reached from a different node, the supporting crossing passed strictly through the split node.
- For a counted one-node path both degrees are at least four. If it has an old endpoint, the crossing at that endpoint already contributed there. The edge between two new centers has degree sum $`6+2=8`$ and contributes zero.

At each node the supporting crossings used for different new edges are disjoint. Unchanged paths can only lose contributions. This proves the reduced count bound even if the total number of one-node paths increases.

Each half has fewer tree nodes, even when a shore has only one vertex or is empty. Induction supplies a coloring for each requested temporary graph. In particular the second graph may be chosen after seeing the first coloring. Joining the shores now proves Theorem 2. The version counting every path at a node follows by domination of the reduced count in the original tree.

The argument imposes no general bound on the high edges of a five-regular graph and gives no such routing for an arbitrary host. The 29-color conclusion remains restricted to the hypotheses above.

# Self-packing a sparse digraph with a vertex of large total degree

OpenAI Codex and Cinna Davis, 27 December 2026

A digraph here is finite, without loops or repeated arcs. A double is a pair of opposite arcs. A packing is a permutation taking every arc to a nonarc. Degrees count arcs, so a double counts twice toward the total degree at each end.

**Theorem.** Let $`D`$ have $`n\ge 10`$ vertices and at most $`2n-4`$ arcs. It packs with itself if some vertex has total degree at least $`n+1`$, or if some indegree or outdegree is at least $`n-2`$.

This is a partial result on [Żak's Conjecture 13](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=11). [Jandhyala, Theorems 1 and 2](https://hexagonmath.org/pdf/2612.06178v1#page=2) covers sufficiently large orders and the orders 4 through 9. We use the division into four sets around one vertex and the idea of prescribing preimages from [Section 5.2 of that paper](https://hexagonmath.org/pdf/2612.06178v1#page=10). A packing lemma with additional restrictions will allow us to finish even when few vertices are available for these prescriptions.

## Packing with marked vertices

Write $`m(G)`$ for the number of arcs of $`G`$. For each of any finite collection of indices $`i`$ mark two subsets $`A_i,B_i`$ of vertices. A permutation must also carry no member of $`A_i`$ into $`B_i`$ and no member of $`B_i`$ into $`A_i`$. Sets can overlap. Count marks with multiplicity, so the number of marks is $`w=\sum_i(|A_i|+|B_i|)`$.

**Lemma 1.** A digraph $`G`$ of order $`r`$ with $`m(G)+w\le r`$ has a packing respecting the marks, with the sole exception of a double on two vertices.

**Proof.** Without effective restrictions and for $`r\ge3`$ this follows from [Benhocine and Wojda, Theorem 2](https://ris.utwente.nl/ws/files/6560785/Benhocine85on.pdf#page=5). Their self-complementary superdigraph gives a packing. For $`r\le2`$, inspect the possibilities. In particular on two vertices a pair of opposite marks on one vertex requires a swap, while marks on distinct vertices can be respected by the identity if there are no arcs.

Use induction, discarding pairs of marks with an empty side. Write $`p(v)`$ for the number of marks on $`v`$. An unmarked isolate can be swapped with any vertex $`v`$ with $`d(v)+p(v)\ge2`$. An unmarked vertex of degree one can be swapped with its neighbor $`v`$ under the same inequality. The single arc of this second pair is reversed. In both reductions the remaining order drops by two and the cost $`m+w`$ drops by at least two.

If the remainder is the exceptional double, the original order was four. With any further arc there is room for at most one mark, so the unrestricted result applies. Otherwise only the first reduction is relevant and the double $`a,b`$ has two isolated companions $`v,s`$ with $`s`$ unmarked. The cycle $`v\mapsto a\mapsto s\mapsto v`$ fixing $`b`$ works.

An unmarked isolate with no eligible partner leaves only unmarked disjoint arcs and isolated vertices with at most one mark each. Reverse the arcs and fix the isolates. We can now suppose every unmarked vertex of degree one lies in a component consisting of a single unmarked arc.

Given such a component $`x\to y`$, take any other vertex $`v`$ with
```math
p(v)+\max(d^+(v),d^-(v))\ge2.
```
If $`p(v)+d^-(v)\ge2`$, swap $`x,v`$ and delete them. For the remainder add a fresh pair of sets $`\{y\},N^+(v)`$. This prevents collisions between the arc at $`x`$ and the outgoing arcs at $`v`$ in both directions. The cost drops by at least
```math
1+d(v)+p(v)-(1+d^+(v))=d^-(v)+p(v).
```
The surviving $`y`$ is isolated, so the double exception cannot occur. In the other case reverse all arcs. If there is no such $`v`$, all marked vertices are isolated with a single mark each. Fix them and pack the unmarked part, which contains the arc component and has at most as many arcs as vertices.

Finally, if no reduction applies, each weak component has cost at least its order. Indeed a connected component on $`t`$ vertices needs at least $`t-1`$ arcs, with equality only for an oriented tree. An unmarked tree would have allowed a reduction. Thus each component has cost exactly its order and carries at most one mark. Pack them separately. If a double component occurs, group all unmarked components together and, if needed to reach order three, add one singly marked tree. Within this group the marks impose no restriction. This proves the lemma.

## Prescribing part of a permutation

Take a permutation on a set $`S`$ that packs $`D[S]`$ and put $`R=V(D)\setminus S`$. For each prescribed image $`u\mapsto v`$ and each sign $`\epsilon\in\{+,-\}`$ use the pair of marks
```math
N^\epsilon(u)\cap R,\qquad N^\epsilon(v)\cap R.
```
The outgoing sign denotes outneighbors and the incoming sign denotes inneighbors. Ignore empty-sided pairs and use each unordered pair only once. These restrictions suffice for all arcs between $`S`$ and $`R`$. They can be stronger than necessary for cycles longer than two. We shall apply Lemma 1 on $`R`$, always of order at least three.

For a transposition the two directions use the same marks. Each external arc of the two vertices is charged at most once. If either vertex has no external arcs of a given sign, there is no charge for that sign.

Suppose $`d^+(h)\ge n-2`$. The sum of outdegrees away from $`h`$ is at most $`n-2`$, so some other vertex $`x`$ is a sink. Transpose $`h,x`$. Every arc out of $`h`$ is internal or goes uncharged. Consequently the residual cost is at most $`2n-4-(n-2)=n-2`$. Apply Lemma 1. Reversal deals with large indegree.

Henceforth $`d(h)\ge n+1`$ and both signs at $`h`$ have degree at most $`n-3`$. Put
```math
F=D-h,\qquad N=n-1,\qquad m=m(F)\le N-4.
```
Use $`B`$ for the vertices doubled to $`h`$, $`Z`$ for those nonadjacent to $`h`$, and $`P`$ for those meeting $`h`$ in a single arc of either direction. Put $`a=|B|`$, $`b=|Z|`$. Thus $`a-b=d(h)-N\ge2`$. An ordinary vertex is a member of $`B`$ isolated in $`F`$. Write $`o`$ for their number. All degrees below refer to $`F`$.

## Leaves and their neighbors

An isolated vertex outside $`B`$ can be swapped with $`h`$, since only $`m`$ arcs remain to be packed. Assume there is none.

For a vertex $`s\notin B`$ of degree one, suppose by reversal that its arc is $`s\to u`$. Set $`K=V(F)\setminus N_D^+(h)`$, of size at least two and containing $`Z`$. Swap $`s,h`$. We need the image and preimage of $`u`$ in $`K`$. If some $`v\in K\setminus\{s,u\}`$ is not doubled to $`u`$, swap $`u,v`$ as well. The two transpositions pack their four vertices and the residual cost is at most $`m-1`$ on $`N-3`$ vertices. Alternatively if $`u\in K`$ and $`d(u)\le4`$, fix $`u`$. Its marks on the remainder cost at most $`2(d(u)-1)`$, giving total cost at most $`m-d(u)+2(d(u)-1)\le N-2`$ on $`N-2`$ vertices.

Thus for each surviving leaf, $`u`$ is doubled to every member of $`K\setminus\{s,u\}`$, and if $`u\in K`$ then $`d(u)\ge5`$. The reversed statement uses the missing inneighbors of $`h`$.

Delete from $`F`$, for counting only, all leaves in $`P`$. No two are adjacent by the preceding tests. Denote the remaining graph by $`J`$, with degrees $`j(v)`$. In the following inequality $`P'`$ consists of the surviving members of $`P`$, and $`B'`$ of the nonordinary members of $`B`$.
```math
\sum_{v\in Z}(4-j(v))+\sum_{v\in P'}(2-j(v))-\sum_{v\in B'}j(v)
=4b+2|P|-2m\ge4. \tag{1}
```
Each deleted leaf removes one arc. The inequality uses $`m\le2n-4-d(h)=2b+|P|-2`$.

A neighbor $`u`$ of a deleted leaf with no incident double must belong to $`K`$, with $`K=\{s,u\}`$ for the sign in question. Thus it loses at most one leaf per sign, so $`j(u)\ge5-2=3`$. Otherwise $`j(u)\ge2`$ since its doubles remain. In particular each member of $`P'`$ has $`j\ge2`$. A member of $`Z`$ that loses leaves has $`j\ge2(b-1)`$ from doubles to all other members of $`Z`$, and always $`j\ge2`$.

If $`x\in Z`$ has degree one and $`o\ge1`$, take an ordinary vertex $`q`$ and the neighbor $`c`$ of $`x`$. Prescribe
```math
q\mapsto h\mapsto x\mapsto c\mapsto q.
```
The only potential collision involving $`h`$ and an outside vertex would need an outside neighbor of $`x`$ or $`q`$. Neither has one. The internal arcs are safe because $`x`$ misses $`h`$ and $`q`$ is ordinary. The residual cost is at most $`m-1`$ on $`N-3`$ vertices.

In fact a degree-one $`x\in Z`$ is impossible in any remaining case. If $`o=0`$ and $`b\le2`$, the left side of (1) is at most $`3b-a\le2`$. If $`o=0`$ and $`b\ge3`$, its neighbor $`u`$ is doubled to every vertex of $`Z\setminus\{x,u\}`$. There can be no other leaf in $`Z`$. When $`u\in Z`$, its $`J`$-degree is at least $`1+2(b-2)`$, so the left side is at most
```math
3+4-(1+2(b-2))+2(b-2)-a=6-a\lt 4.
```
When $`u\notin Z`$ its degree is at least $`1+2(b-1)`$ and the same bound holds, using weight two for $`P'`$ and zero for $`B'`$.

## Two nonneighbors of the center

We now have $`j\ge2`$ on $`Z`$. Equation (1) forces $`b\ge2`$. If $`b=2`$ then both vertices $`u,v`$ of $`Z`$ have $`j=2`$, all members of $`B`$ are ordinary, and any lost leaf at either vertex forces the double $`u,v`$.

If neither lost leaves, both have degree two. When one, say $`u`$, has only one neighbor $`c`$, use $`q\mapsto h\mapsto u\mapsto c\mapsto q`$ as above. Otherwise take the two neighbors of $`u`$. If $`v`$ is among them they are joined by at most one arc because $`v`$ has degree two. Therefore the pair $`u,v`$ can be mapped onto these two neighbors without a collision. This also holds when $`v`$ is outside the pair, since then $`u,v`$ are nonadjacent. We justify the extension below.

If only one lost leaves, the other has only one neighbor and the same four-cycle works. Suppose both lost leaves. Then all their arcs except the double go to deleted leaves. Each vertex lost at least three by the degree-five condition. Choose a leaf $`s`$ at $`u`$ and a leaf $`t`$ at $`v`$ meeting $`h`$ in the same direction. Otherwise each group has a single direction at $`h`$, opposite to the other group's direction. Both sets of missing neighbors of $`h`$ would contain at least three leaves as well as $`u,v`$, contrary to the forced doubles. With an ordinary $`q`$ prescribe
```math
h\mapsto s\mapsto t\mapsto h,\qquad v\mapsto u\mapsto q\mapsto v.
```
The single arcs of $`s,t`$ at $`h`$ cause no collision by their common direction. The double $`u,v`$ maps to the absent pair $`q,u`$, and the double $`h,q`$ to the absent pair $`s,v`$. The leaf arcs map to nonedges. Outside these vertices only $`v\mapsto u`$ can require marks. Thus the residual cost is at most $`m-4`$ on $`N-5`$ vertices.

## Extending a choice of preimages

Here is the rule for extending the choice above and those to follow. Take $`x\in Z`$, write $`C=N_F(x)`$ for the set of its distinct neighbors, and let $`k=|C|\le3`$. Take $`Y\subseteq Z`$ of size $`k`$ containing $`x`$ and choose a bijection $`f:Y\to C`$ taking every arc of $`F[Y]`$ to a nonarc. Put
```math
U=C\cup Y,\qquad i=|C\cap Y|,\qquad e=m(F[U]).
```
Use $`k-i`$ ordinary vertices, including $`q`$, and prescribe $`q\mapsto h\mapsto x`$ and $`f`$. Map the $`k-i`$ vertices of $`C\setminus Y`$ onto the ordinary vertices used, and the ordinary vertices except $`q`$ onto $`Y\setminus(C\cup\{x\})`$. These sets have the indicated sizes since $`x\in Y\setminus C`$.

This packs the prescribed set. Inside $`F`$, the only arcs that could survive have both ends in $`Y`$. Ordinary vertices meet only $`h`$. Arcs at $`h`$ are safe since the preimages of all neighbors of $`x`$ are in $`Z`$ and the preimage of $`h`$ is ordinary. In particular no neighbor of $`x`$ lies outside the prescribed set. Only the images under $`f`$ need marks on the remainder. An exterior arc of $`U`$ can be charged twice only at an end in $`C\cap Y`$. Thus the residual cost is at most
```math
m-e+\sum_{z\in C\cap Y}|\{\text{arcs between }z\text{ and }V(F)\setminus U\}|.
\tag{2}
```
The remaining order is $`N-(3k-2i)`$. It suffices that
```math
3k-2i-e+\sum_{z\in C\cap Y}d_{F-U}(z)\le4, \tag{3}
```
where $`d_{F-U}(z)`$ denotes the external count in (2).

If $`k\le2`$ and all vertices of $`Y`$ have degree at most three, (3) holds since $`e\ge k`$ and each overlapping vertex has at most two external arcs. The remainder has at least $`N-6\ge3`$ vertices. This completes the deferred case $`b=2`$.

For $`i=0`$ we also use a saving when $`y\in Y\setminus(C\cup\{x\})`$ has no adjacency to $`C`$. Make $`y,f(y)`$ a transposition, omitting one ordinary vertex and the corresponding two assignments through it. More than one such saving can be made if the selected $`y`$'s are pairwise nonadjacent. Indeed an arc involving the new source $`f(y)`$ and a vertex of $`Y`$ would have to map between $`y`$ and $`C`$, which is impossible. Arcs between two new sources map between nonadjacent vertices. At $`h`$ the image $`y`$ misses $`x`$. The reverse half of a transposition requires no new marks. Thus (2) is unchanged, and the left side of (3) is reduced by one per saving. We always keep $`q`$.

## At least three vertices in $`Z`$

Assume $`b\ge3`$. A member of $`Z`$ that lost leaves has $`j\ge4`$. Consequently any $`x\in Z`$ with $`j(x)\le3`$ has $`d(x)=j(x)`$. Write $`T`$ for the vertices of $`Z`$ of degree two, $`t=|T|`$, and set
```math
E=\sum_{Z}(j-3)_++\sum_{P'}(j-2)+\sum_{B'}(j-1),
```
where the positive part is denoted by a subscript $`+`$. Equation (1) gives
```math
t\ge 4+a-b-o+E\ge 6-o+E. \tag{4}
```

### A vertex of degree two and at least two ordinary vertices

Let $`o\ge2`$ and $`x\in T`$. A double at $`x`$ is handled by the four-cycle above. Otherwise $`C`$ consists of two vertices. If there is a vertex of $`Z\setminus\{x\}`$ nonadjacent to $`x`$, use it with $`x`$ as $`Y`$. If there is none, $`Z=\{x\}\cup C`$ and $`b=3`$. If $`C`$ is not doubled and one of its vertices has degree at most three, use that vertex with $`x`$. Map their single arc to a missing direction on $`C`$.

In this last three-vertex situation the two members of $`C`$ together contribute at least two to (1), so some member has $`j\le3`$. If $`C`$ is doubled, both have $`j\ge3`$ from their internal arcs and so both have degree three. Take one of them instead as the center, and use it with the original $`x`$ as the two preimages. Both the source and target pairs carry a single arc. This proves the case by (3).

### At most one ordinary vertex

We have $`t\ge5+E`$. Fix $`x\in T`$. If it has a single neighbor $`c`$ on a double, choose $`y\in T\setminus\{x,c\}`$ not doubled to $`c`$. Such a $`y`$ exists since $`j(c)\le3+E`$ and one double is already used. Transpose $`h,x`$ and $`c,y`$. These pairs pack their vertices since $`x,y\in Z`$ and are nonadjacent. Only the second pair needs marks, so the cost is at most $`m-2`$ on $`N-3`$ vertices.

Otherwise let $`C=\{c,d\}`$. In $`J`$ the number of members of $`T`$ at distance at most two from $`x`$ is at most
```math
1+\sum_{v\in C}(j(v)-1+\mathbf 1_{v\in T})\le5+E. \tag{5}
```
Here $`j(v)-1`$ counts the remaining incidences after the edge to $`x`$. Each summand is at most two plus the contribution of $`v`$ to $`E`$. If either member is outside $`Z`$, its bound is smaller by at least one. If there is no farther member of $`T`$, (4) and (5) force $`o=1`$ and equality throughout. Thus $`c,d\in Z`$ and they are nonadjacent, since an edge between them would waste incidences in (5). Moreover there is a vertex of $`C`$ of degree at most three if one belongs to $`T`$, or if one has $`j=3`$.

If $`d(c)\le3`$, take $`Y=\{x,c\}`$ with $`f(x)=d,f(c)=c`$. This works by (3), since $`c,d`$ are nonadjacent and $`k-i=1`$. Likewise if $`d(d)\le3`$. Otherwise both $`j(c),j(d)`$ are at least four. Take for a new center a further neighbor of $`c`$ in $`J`$. Equality at $`x`$ means this is a member of $`T`$ that misses $`d`$. The bound in (5) for the new center is now strict since it omits the positive contribution of $`d`$ to $`E`$.

We may therefore assume there is $`z\in T`$ farther than two from $`x`$. Thus $`z`$ is nonadjacent to $`x,c,d`$ in $`F`$. If $`o=1`$, use $`Y=\{x,z\}`$ with one transposition saving at $`z`$. Suppose $`o=0`$, so $`t\ge6+E`$. We will transpose $`h,x`$ and pair $`c,d`$ by transpositions with $`z,w`$ for a further member $`w`$ of $`T`$. We require $`w\notin\{x,c,d,z\}`$, with neither $`c`$ nor $`d`$ doubled to $`w`$.

If $`c,d`$ are nonadjacent or carry a single arc, we may in addition require that $`w`$ is not doubled to $`z`$. To see there is room, each $`v\in C`$ excludes at most one plus half its contribution to $`E`$ among $`T\setminus\{x,z\}`$ by being $`v`$ or being doubled to $`v`$. A member of $`T`$ uses an incidence on $`x`$ and thus has no double, and for a nonmember at most $`j(v)-1`$ incidences are available. The vertex $`z`$ excludes at most one more. Hence at most $`3+E/2`$ of the $`t-2`$ choices are excluded. Order the pairs so a single arc on $`z,w`$ misses the arc on $`c,d`$ if both exist.

If $`c,d`$ are doubled, neither is in $`T`$. Each already spends three incidences within $`\{x,c,d\}`$. Excluding their other doubles removes at most $`E/2`$ choices. Exclude also the at most two neighbors of $`z`$, so that $`z,w`$ are nonadjacent.

In both cases the prescribed transpositions give a packing on their vertices. Besides the checks on $`C`$ and $`z,w`$, any collision across the two transpositions would require adjacency from $`z`$ to $`C`$. The pairs with $`h,x`$ are safe because $`z,w\in Z`$ and $`C`$ contains every neighbor of $`x`$ in $`F`$. The residual cost is at most $`m-2`$ on $`N-5`$ vertices.

### Minimum degree three in $`Z`$

Suppose $`T`$ is empty. By (4), $`o\ge6`$. Equation (1) gives at least four vertices of degree three in $`Z`$. If one, say $`x`$, has a double, use $`x`$ and a nonneighbor among the other three as the preimages of its two neighbors. So take four such vertices with three distinct neighbors each. They induce an oriented graph $`H`$, with no doubles even between them and the rest of $`F`$.

We need three of these four as $`Y`$, including a center $`x`$. We always have $`k=3`$ and at most three ordinary vertices are used, leaving at least three on the remainder. In (3) every overlapping vertex contributes at most two external arcs. Thus it suffices to gain two units beyond $`e\ge3`$ from extra arcs within $`U`$, transposition savings or smaller external counts.

If $`H`$ contains an independent triple, take it as $`Y`$ and any of it as $`x`$. If $`H`$ instead has a triple with a single arc, take that triple and let $`x`$ be the isolated vertex in it, provided some pair of $`C`$ is not doubled. In either case a bijection $`f`$ exists and $`i=0`$. If $`e\lt 5`$, make $`5-e`$ savings. For an independent triple at most $`e-3`$ of the other two vertices of $`Y`$ meet $`C`$. For the single-arc triple $`e\ge4`$, and if $`e=4`$ both miss $`C`$. These are precisely the conditions needed for the savings.

If this single-arc triple has every pair of $`C`$ doubled, $`x`$ is isolated in $`H`$ since no vertex in $`H`$ lies on a double. In the absence of an independent triple the remaining three vertices form a tournament. Take a new center in that tournament with $`Y`$ consisting of the center, a second tournament vertex and the old isolated vertex. The source has one arc. The new $`C`$ contains the other two tournament vertices and hence has a pair with a missing direction. Here $`e\ge4`$ and the overlapping tournament vertex has at most one external arc since two of its neighbors are in $`U`$. This gives the two needed units.

Otherwise every triple of $`H`$ has at least two arcs. Its underlying graph is complete minus a matching.

* If complete, two triples give isomorphic tournaments, since a tournament on three vertices is transitive or cyclic. Use one as $`Y`$ and the other as $`C`$, so the center is the vertex outside $`C`$. Each three-vertex tournament is isomorphic to its reverse, giving $`f`$. Here $`e=6`$.
* If one edge is missing, choose a center meeting all three others. Take the two ends of the missing edge with it as $`Y`$. Their two arcs can be mapped into the complement of $`F[C]`$ and $`e=5`$.
* If two edges are missing, take a center and its two neighbors in $`H`$ as $`Y`$. The neighbors are nonadjacent. The third vertex of $`C`$ is outside $`H`$. The same two-arc mapping works. If $`C`$ contains an arc, $`e\ge4`$ and at least one overlapping vertex has at most one external arc. If $`C`$ is independent, send the center to the outside vertex and transpose the two overlapping vertices. Their marks count only once, saving the two possible duplications in (2).

For the two-arc mappings just used, the target consists of three vertices with at most two arcs and no double. A common tail can go to a sink and a common head to a source. A directed path can go to the reverse of a spanning directed path after completing the target to a tournament. This covers every orientation. In the last case with an internal transposition the mark bound uses its two directions only once as in Lemma 1. This finishes the proof.

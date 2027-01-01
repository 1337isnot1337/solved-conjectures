# Alternating hexagons force a loss of 165 squares

In a one-factorization on 34 points let $`S`$ count alternating squares summed over unordered pairs of colours. Each pair contributes at most seven. Call it **tight** if it contributes seven, so the remaining six points form one alternating hexagon. Write $`G`$ for the graph on the 33 colours joining tight pairs.

**Theorem.** At most 363 pairs are tight. In particular

```math
S\le 6\binom{33}{2}+363=3531.
```

A [further analysis of tight neighbourhoods](dense-pairs.md) improves the two bounds to 358 and 3526. The estimates apply with any prescribed root. The proof uses no search. For the cycle type in the study of one-factorizations and the enumeration of four-cycles at smaller orders see [Kaski and Östergård, sections 4.4–4.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r2/pdf/#page=14). Here we count pairs independently of any partition into uniform classes. We use the [commuting involution observation](../many_commuting.md) on individual components.

## Three colours

Use a colour letter also for its partner involution. Two colours commute at precisely the points on their alternating squares. On a component where all pairs commute, $`k`$ colours generate an elementary abelian group. Orbit size is a power of two between $`k+1`$ and $`2^k`$ since each point has $`k`$ distinct neighbours. Three such colours give a complete graph on four points or a cube. In the latter case all eight products of subsets of the generators have different images at a fixed point.

Take a triangle $`a,b,c`$ of $`G`$. In its three-colour graph the three exceptional hexagons belong to the same component $`H`$. Indeed a component contains the hexagon of any given pair exactly when its order is two modulo four. Write $`v=|H|`$. The $`3(v-2)/4`$ alternating cycles in $`H`$ have just one nonzero dependence over $`\mathbb F_2`$. Each edge belongs to two cycles, so their coefficients in a dependence agree. At each vertex all three cycles thereby have the same coefficient, and this propagates by connectivity. The cycle space has dimension $`3v/2-v+1`$, giving $`3(v-2)/4-1\le v/2+1`$. Thus $`v`$ is 6, 10 or 14.

Denote the hexagon vertex sets for $`ab,ac,bc`$ by $`X,Y,Z`$. The $`ab`$-squares in $`H`$ have no internal $`c`$-edge. Indeed, two such edges would isolate that square. If just one diagonal is used, the other two vertices have external $`c`$-mates. Between those mates there is a five-edge alternating path for each of $`ac`$ and $`bc`$, using the diagonal. Both paths must close as hexagons, forcing the same edge in colours $`a`$ and $`b`$.

* **Order 10.** There is one $`ab`$-square $`Q`$ besides $`X`$. Thus $`X`$ has a unique internal $`c`$-edge $`uv`$. The $`ac`$-hexagon uses this edge and one $`a`$-edge of $`Q`$. Indeed it must have an internal $`c`$-edge because three crossings between $`X`$ and $`Q`$ cannot form a closed walk. Its other two $`c`$-edges cross. The same holds for $`bc`$. Thus each of $`Y,Z`$ meets $`X`$ in four points, namely $`u,v`$ and their respective $`a`$- or $`b`$-mates. The endpoints $`u,v`$ cannot be opposite on $`X`$. Otherwise the two edges of $`X`$ avoiding them, one of each colour, would map under $`c`$ to disjoint edges of those colours on $`Q`$, which is impossible. So $`X\cap Y\cap Z`$ is a three-vertex path on $`X`$, and its ends determine the internal $`c`$-edge.
* **Order 14.** There are two $`ab`$-squares $`Q,R`$ besides $`X`$. Each sends the same number $`p`$ of $`c`$-edges to $`X`$, since all its other edges of that colour go to the other square. Thus $`1\le p\le3`$ by connectivity and the size of $`X`$. On $`Q`$ mark vertices by the destination $`X`$ or $`R`$ of their $`c`$-edge. Edges where this mark changes must belong to $`Y`$ or $`Z`$. Each of these hexagons can use at most one edge of $`Q`$ because $`Q`$ has no internal $`c`$-edge. Two marks of each kind would give at least two changes of the same edge colour. Thus $`p=1`$ or $`3`$. Each hexagon uses one edge in each of $`Q,R`$ and one in $`X`$. The case $`p=1`$ would force the same two crossing endpoints of $`X`$ to be paired in both colours $`a,b`$. Hence $`p=3`$. Marking $`X`$ by the destination $`Q`$ or $`R`$ now gives three marks of each kind and at most two changes. The changes lie on opposite edges, one in $`Y`$ and one in $`Z`$. Consequently $`X\cap Y\cap Z=\varnothing`$. Also $`H`$ is triangle-free, since no $`c`$-edge is internal to any $`ab`$-cycle.

## A fourth colour excludes order 14

Suppose $`a,b,c,d`$ form a clique in $`G`$. If $`H`$ for $`a,b,c`$ had order 14, the other 20 points would consist of cubes and an odd number of four-point complete components. We show that $`d`$ pairs these complete components.

Take one such component $`P`$. Its image $`dP`$ is disjoint from it since all edges inside $`P`$ are used. Say an edge of $`P`$ is preserved if its image has the same colour. For each colour $`e\in\{a,b,c\}`$ at least one of its two edges is preserved. Otherwise the $`ed`$-hexagon contains both $`P`$ and $`dP`$. Moreover, if $`x,y\in dP`$ are images of the ends of a failed $`e`$-edge, the hexagon forces

```math
d(e(x))=e(y).
```

The images of the preserved edges contain a triangle or a star of three edges, by taking one edge of each colour on $`P`$.

* A triangle must lie in a complete four-point component $`P'`$. If the fourth image $`x`$ is outside $`P'`$, its three incident edges from $`P`$ all fail. For each colour $`e`$, the other end $`y`$ of that image edge has $`e(y)`$ equal to the missing point of $`P'`$, since the other edge of colour $`e`$ belongs to the preserved triangle. The displayed identity would send three different points to the same point under $`d`$.
* With no triangle the preserved edges form exactly a star. Write its centre in $`dP`$ as $`x`$, so the leaves are $`a(x),b(x),c(x)`$. Each leaf pair fails. The identity gives $`d(ab(x))=ac(x)`$ and $`d(ba(x))=bc(x)`$, forcing $`ab(x)\ne ba(x)`$. Cyclically all three pairs fail to commute at $`x`$, contrary to the empty triple intersection.

Thus $`dP=P'`$, contradicting odd parity.

## Four colours preserve ten points

At most one triple of the clique can have exceptional component of order six. Two such triples share two colours, so all four colours would preserve the same hexagon. Every pair restricted to these six points necessarily forms a hexagon, leaving all four colours commuting on the remaining 28 points. Their orbit sizes would all be multiples of eight.

We may now choose $`a,b,c`$ with $`H`$ of order ten. We show that $`d`$ also preserves $`H`$. Use the notation $`X,Y,Z,Q`$ above. If $`a,b,d`$ has exceptional component $`X`$, the component for $`a,c,d`$ containing its hexagons contains both $`X`$ and $`Y`$. Closure under $`a,c`$ therefore gives all of $`H`$, since $`X`$ meets the $`ac`$-square of $`H`$. This proves the claim in that case.

Otherwise the exceptional component for $`a,b,d`$ consists of $`X`$ and some $`ab`$-square $`Q'`$. If $`Q'\ne Q`$, the $`ac`$- and $`ad`$-hexagons can meet only in $`X`$. They meet in at least four points by the three-colour analysis for $`a,c,d`$, so they have the same four points in $`X`$. The same holds for $`bc,bd`$. The three-vertex path identified above then forces $`c,d`$ to use the same internal edge of $`X`$. This proves $`Q'=Q`$ and finishes the claim.

## Bounding the number of tight pairs

Fix any four-clique. At most five outside colours have at least three neighbours in that clique. If every triple has an exceptional component of order ten, any such colour preserves the same ten points by applying the preceding result to the three neighbours and the outside colour. At a fixed point of that set there are just five unused neighbours in it.

If a triple has exceptional component of order six, call its point set $`X`$. It is contained in the ten-set since each tight pair restricted to that ten-set must have its hexagon there. Any outside colour adjacent to three clique vertices must use at least one edge in $`X`$. Indeed it preserves a ten-set containing $`X`$, either the original ten-set if the three neighbours have exceptional component of order ten, or the one obtained using those neighbours and the outside colour if their component has order six. Six points cannot all match to the other four. Of the 15 edges in $`X`$, the triple uses nine and the fourth clique member uses at least one more. Again at most five colours qualify.

For an induced subgraph on $`n`$ colours, deleting a four-clique therefore costs at most $`6+2(n-4)+2\cdot5=2n+8`$ edges. Without a four-clique Turán's theorem gives at most $`\lfloor n^2/3\rfloor`$ edges. Starting with the trivial bound for nine colours and taking the larger alternative at each step gives

| $`n`$ | 9 | 13 | 17 | 21 | 25 | 29 | 33 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Edge bound | 36 | 70 | 112 | 162 | 220 | 286 | 363 |

This proves the theorem. The argument applies unchanged to any 33 edge-disjoint perfect matchings on $`8k+2`$ points, $`k\ge4`$, with tight pairs defined by one hexagon and only squares elsewhere. In particular any larger such family has at most a fraction $`363/528`$ of its pairs tight by averaging over 33-subsets.

[The optional check](tight_pairs.py) tests the three-colour component statements independently by generating the third matching with the first two fixed. It also checks the arithmetic in the table. It uses only the Python standard library.

## Following the Lean proof

[WildTightFinish](../WildTightFinish.lean) proves the common ten-set assertion and both numerical bounds. It uses a local counting argument for the possible three-colour components.

Write $`X,Y,Z`$ for the exceptional sets of $`ab,ac,bc`$, respectively. On an $`ab`$-square, each of the colours $`a,b`$ has at most one edge whose image under $`c`$ changes colour. If one edge fails in one direction, exactly one fails in the other. [WildTightLocal](../WildTightLocal.lean) proves these facts using the two alternating three-step walks on a hexagon, which have the same endpoint.

Consequently each affected square has a unique corner in $`Y\cap Z`$. Write $`k=|(Y\cap Z)\setminus X|`$. On $`Y\setminus X`$ the matching $`a`$ interchanges membership and nonmembership of $`Z`$. Applying this count in all three orders gives

```math
|X\cap Y|=|X\cap Z|=|Y\cap Z|=6-2k,
\qquad |X\cap Y\cap Z|=6-3k.
```

Thus $`k\le2`$. The unaffected $`7-k`$ squares are permuted by $`c`$. Their complement is an invariant set of size $`6+4k`$. For $`k=2`$ the triple intersection is empty. In that case a fourth pairwise tight colour $`d`$ pairs the squares fixed by $`c`$, by [WildTightImage](../WildTightImage.lean) and [WildTightParity](../WildTightParity.lean). Together with the pairs exchanged by $`c`$, this would pair an odd number of squares. The same parity argument rules out $`k=0`$ if $`d`$ preserves $`X`$.

Once one triple has a ten-set, [WildTightTriple](../WildTightTriple.lean) shows that the fourth colour also preserves it. The key obstruction is that four distinct colours cannot each have an edge within the same three points. [WildTightTen](../WildTightTen.lean) then gives the bound on outside neighbours of a four-clique and [WildTightGraph](../WildTightGraph.lean) gives the edge count.

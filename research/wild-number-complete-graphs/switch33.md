# How many connected colours can a single exchange break?

This is a local result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155). Use the [root completion and triple criterion](order-39/README.md). Let $`n=6r-3`$ with $`r\ge2`$, fix any one-factorization on $`n+1`$ points, and prescribe the singleton root. A layout partitions the $`n`$ ordinary points into $`2r-1`$ triples. A colour is connected if its matching connects the layout after contracting each triple. Equivalently no nonempty proper union of the triples is closed in that colour. An exchange swaps ordinary points of different triples. Its cost is the number of previously connected colours that become disconnected.

**Exchange bound.** From *every* layout, a uniformly random exchange has mean cost at most

```math
\frac{r+3-4/r}{3}.
```

In particular some exchange costs at most $`\lceil r/3\rceil`$. At order 33 at least 40 of the 495 exchanges cost at most two. Two is sharp for the minimum cost, even starting from a winning layout. This applies to $`K_{34}`$ with a fixed singleton as well.

**Limitation.** There is also an order-33 layout with a single failed colour, having exactly two components and every rooted triple cut clear, such that every exchange repairing that colour breaks at least two others. This rules out the direct analogue of Krystian Boruszewski’s [order-15 one-failure transfer](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/swap-protection). The [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) guarantees many starting layouts with at most one failure. By [choosing the starting layout](repair.md) we can guarantee a win or a repair costing at most two. The unrestricted conjecture at 33 and 34 remains open.

## Counting exchanges in one colour

For a connected colour $`G`$ write $`h`$ for the number of loops and $`b`$ for the number of bridges in the contracted multigraph. Its $`2r`$ vertices have degrees three except for the root, of degree one. There are $`3r-1`$ edges and the cycle rank is $`r`$. In particular $`h\le r`$ and $`b\ge1`$.

Group the nonbridges into classes by equality of the families of simple cycles containing them. Cycles here include loops and pairs of parallel edges. Two distinct nonbridges are in one class exactly when deleting them disconnects $`G`$. Indeed if deleting them disconnects, they form an edge cut so every cycle uses both or neither. Conversely, if they share a class then deleting the first leaves the second in no cycle, making it a bridge. More generally for two nonbridges in different classes there is a cycle using the first and avoiding the second, since deleting the second leaves the first a nonbridge.

The exact number of exchanges that break this colour is

```math
D=(b-1)^2+\sum_K k(k-1), \qquad k=|K|,
```

where the sum uses only classes $`K`$ of size at least two.

To see this, the two moved points exchange their positions as endpoints of matching edges. Moving the two ends of the same edge changes nothing. For two different edges first remove them, then reconnect. If the remainder is connected there is no failure. A bridge paired with a nonbridge always restores connectivity, since the endpoints of the nonbridge stay in one component and exactly one endpoint of the bridge is outside it. For two nonbridges in a common class, removing them leaves two components. Swapping one endpoint from each component is exactly what closes the cut, giving two exchanges. For two bridges the remainder has three components arranged along the old bridges in a path. The exchanges that detach the middle component swap an outer endpoint of one bridge with the middle endpoint of the other. Both choices are possible unless one bridge meets the root, in which case just one is possible. Thus the bridge count is $`2\binom{b-1}2+b-1`$. The counted exchanges always involve different triples, and the two edges are determined by the exchanged points.

## Constraints on the classes

First,

```math
\sum_K(k-1)\le r-1.
```

For each such $`K`$, removing $`K`$ gives $`k`$ components with two incident ends of $`K`$ apiece. In fact, after deleting the first edge, the other $`k-1`$ become bridges. A cycle using one member uses all, so after contracting the $`k`$ components, its edges from $`K`$ form a connected circuit with $`k`$ edges on $`k`$ vertices. Every other class $`L`$ lies within a single one of those components, since a cycle containing $`L`$ can avoid $`K`$.

Refine the vertex set successively by the component partitions for each $`K`$ and for each single bridge removal. All endpoints of the next class are still in one cell before that refinement. For each earlier class separately there is a cycle containing the next class and avoiding the earlier one. Every such cycle avoids bridges. When the next removal is a bridge, its endpoints are still together since the edge was retained under every other removal. Consequently the number of final cells is at least $`1+b+\sum_K(k-1)`$.

Each $`K`$ contributes zero or two incident ends to each final cell. Indeed only its own partition separated any of its endpoints. Every remaining edge other than the bridges stays internal to its cell. As every vertex has odd degree, each odd cell must meet a bridge. There are at most $`2b`$ such cells. The $`2r`$ vertices can therefore fill at most $`r+b`$ cells, proving the bound.

Next,

```math
b\le r+h-1,\qquad k\le r+h+1-b.
```

Remove the bridges. Besides the root there are $`h`$ singleton loop components, some ordinary singletons without loops and some nonsingleton components $`B_i`$. Write $`r_i`$ for the cycle rank of $`B_i`$ and $`d_i`$ for the number of incident bridges. The block has minimum internal degree two, $`r_i,d_i\ge1`$, and by the degree sum $`|B_i|=2r_i+d_i-2`$. Hence $`r_i+d_i\ge3`$. Summing the ranks gives $`\sum r_i=r-h`$. Contracting the components to a tree and summing degrees gives

```math
\sum_i(r_i+d_i-3)=r+h-1-b.
```

For detail, with $`a`$ ordinary loopless singletons and $`p`$ nonsingletons the tree has $`b=h+a+p`$ edges and $`2b=1+h+3a+\sum_i d_i`$. This proves the first inequality. A class $`K`$ lies in one $`B_i`$. Deleting $`K`$ from that block again gives $`k`$ nonempty pieces. Each piece with no incident bridge has even size since its boundary has exactly two edges. Thus $`2k\le |B_i|+d_i`$ and $`k\le r_i+d_i-1\le r+h+1-b`$.

## Sharp bounds for one connected colour

Combining the bounds gives

```math
D\le (b-1)^2+(r-1)(r+h+1-b).
```

At $`b=1`$ this is $`(r-1)(r+h)`$. For $`h=0`$, the value at $`b=r-1`$ is $`(r-2)^2+2(r-1)\le r(r-1)`$. By convexity $`D\le r(r-1)`$ when $`h=0`$.

For $`h\ge1`$ we get

```math
D\le (r+h-2)^2+2(r-h).
```

For $`1\le b\le r+h-2`$ use convexity again. The new bound exceeds the previous one by $`(h-1)(r+h-4)`$ at $`b=1`$ and by $`r-2`$ at $`b=r+h-2`$. Both differences are nonnegative. At $`b=r+h-1`$ every nonsingleton block has $`r_i+d_i=3`$. It is either a doubled edge or a triangle with one edge doubled, by the degrees. Each contributes exactly one class of size two. There are at most $`r-h`$ such blocks.

The bounds are attained for each $`h`$ separately.

* For $`h=0`$, take a cycle of length $`r`$, allowing two parallel edges when $`r=2`$. Attach the root as a leaf at one vertex. Replace each of the other $`r-1`$ vertices by two vertices joined by a doubled edge, attaching one old cycle edge to each. The $`r`$ old cycle edges form one class, giving $`r(r-1)`$ exchanges.
* For $`h\ge1`$ start with a tree with $`h+1`$ leaves and all other degrees three. Keep one leaf as root, add a loop at each of the other leaves, and subdivide one tree edge by $`r-h`$ doubled pairs. Each pair consists of two consecutive new vertices, with two parallel edges between them. This yields $`b=r+h-1`$ and $`r-h`$ classes of size two.

Each construction has $`2r`$ vertices and the required degrees. Assign the three incident ends at each ordinary vertex to the three points of its triple. The resulting matching can be the first colour of a one-factorization, by relabelling any one-factorization of the complete graph.

## Averaging

For $`h\ge1`$ the displayed bound is at most

```math
r(r-1)+\frac{(r-1)(3r-4)}r h .
```

The difference is $`(r-h)(h+1-4/r)`$. Sum over connected colours. The loop counts over *all* colours sum to $`3(2r-1)=n`$, by the three internal edges of each triple. Dividing by $`9\binom{2r-1}2`$ exchanges proves the mean cost bound. Rounding down, or considering $`r`$ modulo three, gives the claimed single exchange.

At $`r=6`$ the bounds at $`h=0,\ldots,6`$ are

```math
30,\ 35,\ 44,\ 55,\ 68,\ 83,\ 100.
```

They have increasing successive differences. Assign disconnected colours the entry for $`h=0`$, since they contribute zero cost. The resulting indices sum to at most 33 and may be increased to sum to 33. The maximum total of the bounds then occurs with five sixes, one three and 27 zeroes. Indeed shifting a unit from a smaller positive entry to a larger one below six cannot decrease the total. This gives $`1365`$. An exchange of cost at least three contributes at least three to this total, so at least $`495-455=40`$ exchanges have cost at most two. If the minimum cost is itself two, at least $`3\cdot495-1365=120`$ attain it.

## Two examples

The [standard-library checker](switch33.py) uses ordinary points $`0,\ldots,32`$ in consecutive triples and the root 33. It checks each matching and the edge partition, contracts the triples and tests each colour for connectivity before and after all 495 exchanges.

* For sharpness, identify point $`3i+j`$ with $`(i,j)`$ in $`\mathbb Z_{11}\times\mathbb Z_3`$. The checker constructs one matching and its 33 translates, keeping the root fixed. The starting layout wins. Exactly 330 exchanges break two colours each and the other 165 break three each.
* For the [single-failure example](switch33.txt), row $`c`$ gives the partners in colour $`c`$, with numbering from zero. Colour 12 alone fails and its components have ordinary vertices $`0,\ldots,5`$ and $`6,\ldots,32`$. Moving two points on the same side preserves the failure. The 162 crossing exchanges all repair colour 12. They break two other colours in 103 cases, three in 46 and four in 13. Thus cost two is also the minimum among repairing exchanges here. Exchanging 0 with 6 and then 1 with 22 produces a winning layout.

The first example uses a path of doubled and single edges in the contracted matching, with the root at one end and a loop at the other. The second was found by choosing twelve matchings that each reduce to a cycle after grouping adjacent pairs of blocks and discarding their internal edges, then choosing further matchings to cover the remaining exchanges a second time. These design choices are unnecessary for verification.

Run `python3 switch33.py` from this directory. These are finite checks of explicit examples. The general exchange bound is a written proof.

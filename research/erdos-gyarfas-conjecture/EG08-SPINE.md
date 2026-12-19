# A cut packing with independent choices on one simple cycle

Working note for [Erdős #64](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660374548), 12 December 2026. This combines the [cut estimate](EG08-PACKING.md) with eg14's terminal-tree method and eg11's common-cycle theorem. The latter is a [research input](https://github.com/1337isnot1337/solved-conjectures/blob/3f12cbcbffbafcf009adab0e2199bb9d987f9591/research/erdos-gyarfas-conjecture/DFS-COMMON-CYCLE.md). The statements below are partial results. No independent review or priority claim.

## Joint statement

Let $G$ be a finite simple 3-connected cubic graph of order $n$. Delete a set $D$ of $k\ge 1$ edges so the $c$ components of $G-D$ have order at most $K$ and contain no 4-cycle. Prescribe **any** edge $f$ of $G$. Let $s$ be the number of distinct endpoints of edges in $`D\cup\{f\}`$. Write

```math
 B(K)=2\left(1+\lceil308\log_2(K+1)\rceil\right),
 \qquad L=\min\{K,901B(K)\},
 \qquad T=\frac{n-900s}{901L}.
```

Suppose $T>0$. For any positive integer $`q\le\lceil T^{4/5}/31\rceil`$ there are

* a vertex-disjoint packing of cycles in $G-D$, and
* one simple cycle in $G$ through $f$ meeting each of $q$ distinguished packing cycles in a single arc with nonantipodal ends.

The distinguished cycles are induced, pairwise anticomplete, avoid the $s$ endpoints, have orders $a_i\le L$ and together have connected exterior in $G$. On the simple cycle through $f$, either arc of each distinguished cycle can be taken **independently**. All $2^q$ choices give simple cycles through $f$. Other packing cycles can meet this common route without restriction. The packing misses at most

```math
 2(k-c)+2\sum_{i=1}^q(a_i-1)
 \ \le\ 2(k-c)+2q(L-1)
```

vertices. In particular, for $k=o(n)$ the additional loss is $o(n)$ even for the largest allowed $q$, since $L=O(\log(n+1))$. At least $q/(L-2)$ of the changes have a common positive size, giving that many steps of a length progression. This need not be a dyadic step or the right interval.

The packing is chosen **with** the changes. In a specified packing, even loss zero need give only two usable cycles of this kind, as shown below.

## A short induced cycle away from terminals

The aim in this section is to control the length in terms of the piece size under only the exclusion of 4-cycles. We use the minimum tree, triangle bypass and relative cycle maximization from [eg14, Lemmas 1–2](https://github.com/1337isnot1337/solved-conjectures/blob/7937f878d0560241ec6e7959526bce3cee156609/research/erdos-gyarfas-conjecture/FRONTIER-RETURNS.md). In the subcubic case we can keep the cycle rank outside the tree in the count. Distinct attachment positions suffice to bound a run even when 8-cycles occur.

**Lemma.** Let $H$ be a connected simple graph on $N$ vertices of maximum degree at most three, with no 4-cycle. Let $S$ be a nonempty set of $s$ vertices including every vertex of degree below three. If $N>900s$, there is an induced cycle disjoint from $S$ of length at most $901B(N)$ whose deletion leaves $H$ connected.

### The count outside a minimum tree

Take a tree $P$ of minimum order containing $S$. Call an edge from outside $P$ to $P$ a contact. Write $F=H-V(P)$ and let $R$ be its cycle rank, the number of edges minus the number of vertices plus the number of components. We first prove that either some tree containing $S$ is disjoint from a triangle, or

```math
 N\le 446s+154R.
```

Assume no such tree and triangle exist. Mark $S$ and the other vertices of tree degree different from two. There are at most $2s$ marks since all leaves are in $S$. There are at most $2s$ links, the paths of $P$ between consecutive marks. Use depth on a link $q_0,\ldots,q_h$ to mean the distance to the nearer end.

Every link is geodesic. Also a path of length $j$ starting at a vertex of depth greater than $j$, ending on the tree and internally off the tree, ends in the interior of that same link. Otherwise it replaces a portion up to one end of the link, saving vertices. In both assertions the discarded internal vertices are unmarked and have tree degree two. In particular every link position of depth at least two has a contact.

Call a position shallow if marked or of depth at most three. At most $14s$ contacts end at shallow positions. For $s\ge2$ there are at most two per terminal, none at other marks and at most six per link. For $s=1$ the tree is one vertex with at most three contacts.

Let $z,l,d,b$ count vertices of degree $0,1,2,3$ respectively in $F$. Each has respectively $3,2,1,0$ contacts. By the degree sum, $b\le l+2R$.

### Leaves

An isolated vertex of $F$ has only shallow contacts. A deep contact would force three positions on the same link in a span of two by the length-two paths, making a 4-cycle. Likewise every leaf with a deep contact makes a triangle on consecutive internal positions of a link. Its two positions cannot be at distance two. Different such leaves have disjoint pairs because an internal position has only one contact available.

Write $l_0$ for the number of leaves with only shallow contacts. We claim

```math
 l\le l_0+4s+2R.
```

On each link set aside the first and last deep-contact leaves in order of their triangles, if present. For any remaining leaf, its component $W$ of $F$ has **all** its contacts strictly internal on the same link. Indeed a path from the middle triangle through $W$ to a position on the tree to the left of the link interior could bypass the first triangle. Keep the middle triangle's left position and replace the link up to its left end. The first leaf cannot lie on this outside path, being a leaf with both contacts in the interior. This would leave a tree containing $S$ disjoint from the first triangle. The other direction uses the last triangle.

Every leaf of such a $W$ now has consecutive contacts. There are at most two leaves, since the path between the two extremes would bypass any intermediate triangle. If $W$ is cyclic charge at most two leaves to its contribution to $R$.

If $W$ is a tree it must be a path $w_1,\ldots,w_m$ with $m\ge2$. Write $q_u,q_{u+1}$ for the first leaf's contacts. All contacts of $W$ are between the two extreme leaf pairs inclusive. A contact farther left, for example, could be joined along the path to the last leaf to bypass the first leaf's triangle. A contact of $w_2$ has index at most $u+3$ by geodesicity. The positions $u,u+1$ are occupied and $u+2$ gives a 4-cycle. Thus $w_2$ has only the contact at $u+3$, so $m\ge3$. A contact of $w_3$ must have index at most $u+4$. The only unoccupied possibilities $u+2,u+4$ are both adjacent to $u+3$, making a 4-cycle. This excludes the tree case and proves the claim.

### Paths of degree-two vertices

Let $d_0$ count the degree-two vertices of $F$ with shallow contact. We have

```math
 3z+2l_0+d_0\le 14s.
```

Consider a run of consecutive degree-two vertices of $F$ with deep contacts. Their contact indices $a_1,\ldots,a_m$ are on a single link since consecutive ones are joined in three edges. They are distinct by subcubicity. Geodesicity gives $`|a_j-a_i|\le j-i+2`$ for $i\lt j$, and adjacent indices differ by two or three in absolute value, since a unit jump gives a 4-cycle.

Orient the segment between its two extreme indices from minimum to maximum. Each maximal consecutive string of positive jumps gains at most two over its number of steps. Each negative jump loses at least three against its one step. If there are $r$ negative jumps, the span is at most

```math
 (m-1)+2(r+1)-3r=m+1-r.
```

Since the indices are distinct the span is at least $m-1$, so $r\le2$. Each positive string has at most two steps. The segment therefore has at most $3r+2$ steps, and its span is at most $3r+2+2-r\le8$. Hence $m\le9$.

Runs of degree-two vertices before the shallow ones are removed lie on paths with two end incidences at vertices of degree one or three in $F$, or on cycles wholly of degree two. There are at most $`(l+3b)/2+R\le 2l+4R`$ such paths and cycles together. Removing $d_0$ vertices increases the number of runs by at most $d_0$. For a whole cycle of deep contacts use any linear order around it, dropping its closing edge. Thus

```math
 d\le d_0+9(2l+4R+d_0)=18l+36R+10d_0.
```

On the tree the marks and the positions of depth one number at most $6s$. The rest have contacts, so

```math
 \begin{aligned}
 N &\le 6s+3z+2l+d+(z+l+d+b)
   \\ &\le 6s+4z+40l+20d_0+74R
   \\ &\le 166s+20(3z+2l_0+d_0)+154R
   \le 446s+154R.
 \end{aligned}
```

### A short cycle and its exterior

If $N>900s$ we have the disjoint triangle or $R>N/308$. In the latter case we use the nonbacktracking count of the irregular Moore bound. If more than $R/2$ components of $F$ contain cycles, one has a cycle of length at most $2N/R\lt616$. Otherwise prune to the 2-core $J$. The rank stays $R$, and if the core has $h$ components it has $2(R-h)\ge R$ trivalent vertices.

Start with a uniform directed edge of $J$. Extend the walk $`m=\lceil308\log_2(N+1)\rceil`$ steps, uniformly without immediate reversal. At each step the current edge is still uniform, since every successor receives equal total transition weight one. The expected number of trivalent choices is at least $mR/N>\log_2 N$. For a fixed initial edge a walk with $u$ such choices has conditional probability $2^{-u}$, so the conditional expectation of $2^u$ is the number of possible walks from that edge. By convexity some initial edge admits more than $N$ walks. A repetition or two distinct paths to the same end give a cycle of length at most $2(m+1)=B(N)$.

Thus some cycle $Z$ of length at most $B(N)$ is disjoint from a tree joining $S$. Let $U$ be the component of $H-V(Z)$ containing $S$. We finish by induction on $N$. For each other component $W$, let $S_W$ be its vertices adjacent to $Z$. These include all vertices of degree below three in $W$. If $`|W|>900|S_W|`$, apply the lemma in $W$ with these terminals. The remaining part of $W$ stays connected to $Z$ by the preserved attachments. The cycle obtained works in $H$ too.

Otherwise the sum of the orders of the other components is at most $900|Z|$, since each vertex of $Z$ has at most one additional edge. By the relative maximization argument of eg14 we may find the required induced cycle inside $H-U$, so of length at most $901B(N)$. Indeed, among cycles in $H-U$ maximize the component containing $U$ after deletion, then minimize length. A chord would improve one of these objectives. An extra component cannot contain a cycle, since using that cycle would free the entire old one. A tree component has at least three edges to the chosen cycle by the degree sum, at distinct positions by subcubicity. Join two through the tree, missing a position adjacent to the component containing $U$ and using the cycle arc avoiding that position. The released position increases the component, a contradiction. This proves the lemma.

## Attaching and repacking

In each component of $G-D$ retain all the prescribed endpoints it contains. Each component has such a terminal because $G$ is connected and $D$ is nonempty. All degree defects are terminals. While a component has more than 900 times as many vertices as its current number of terminals, apply the lemma, remove the resulting cycle and make every surviving neighbor of that cycle a terminal. The component stays nonempty and connected. Its low-degree vertices are still terminals. All cycles removed have length at most $L$ and are induced even in $G$ since no endpoint of $D$ is removed. They are mutually anticomplete. Restoring $D$ reconnects the surviving components without touching a removed cycle.

If the removed cycles have $M$ vertices altogether, they have added at most $M$ terminals. The stopping condition gives $n-M\le900(s+M)$. Thus there are at least $M/L\ge T$ removed cycles, with connected common exterior in $G$.

Apply eg11's [common-cycle theorem](https://github.com/1337isnot1337/solved-conjectures/blob/3f12cbcbffbafcf009adab0e2199bb9d987f9591/research/erdos-gyarfas-conjecture/DFS-COMMON-CYCLE.md) to $G$, these cycles and $f$. Its hypotheses concern the **original** graph. No connectivity beyond ordinary connectedness is required of the individual cut pieces. Since $10\cdot2^{8/5}\lt31$, the output allows the stated integer $q$ by rounding up. Keep just $q$ of the usable cycles as distinguished rims, fixing all remaining choices. The exterior of this subfamily stays connected since every discarded rim attaches directly to the common exterior. At a distinguished rim, the two alternatives meet the rest of the route only at their ends. The length changes lie between one and $L-2$.

Finally, in addition to $D$ delete the $`\sum_i a_i`$ edges from the distinguished rims to their exterior. They are distinct and disjoint from $D$. This leaves at least $c+q$ components, since all original pieces still have terminals outside the rims. Apply the [finite cut estimate](EG08-PACKING.md#finite-estimate) to these deletions. Include each isolated rim in the resulting packing, adding it if necessary. Its only possible cycle is itself, so this costs nothing further. This gives the asserted loss bound.

In a hypothetical 3-connected cubic graph avoiding all dyadic cycles, the [edge fragmentation estimate of eg05](https://github.com/1337isnot1337/solved-conjectures/blob/752e579d5b3b8596d22ec48c1039d9f8285c4c50/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-CUTS.md#5-an-edge-bound-with-no-smaller-obstruction-alternative) gives $k=O(nK^{-\eta})$ for an absolute $\eta>0$. Add one cut edge if needed. Fixing $K$ sufficiently large gives $`\Omega(n^{4/5})`$ independent changes of a common positive bounded size, **in** a packing of cycles of length at most $K$ missing an arbitrarily small fixed fraction for large enough $n$. The common-cycle conclusion alone also follows directly from eg14 and eg11 under full dyadic exclusion. With only 4-cycles excluded one may instead use $`D=\{f\}`$ and $K=n$ in the joint statement, with no fragmentation hypothesis.

## Why the given cycles may all have to change

Take two caps that are cycles of odd order $s\ge3$, separated by a chain of $t\ge1$ cycles of order $2s$. At every intermediate cycle assign positions alternately to the left and to the right. Use all positions of each cap facing inward. Join each consecutive pair of layers by any matching of their $s$ facing sites.

The resulting graph is simple, cubic and 3-connected. A cut of size at most two would split just one layer and use two rim edges there, since a cut between whole layers uses at least $s$ edges. No matching edge can then cross the cut. At a cap all positions would be on the side of its neighbor. At an intermediate layer either all positions would be on one side or they would alternate, requiring more than two crossing edges. This proves 3-edge-connectivity, equivalent here to 3-connectivity.

Cut one matching edge. Then $2(k-c)=0$ and the layer cycles are an induced spanning 2-factor in the sense that each cycle is induced. A simple cycle using a single proper arc at an intermediate layer cannot visit layers on both sides. Its remaining path away from the arc would have to connect the two sides without that layer. Thus **at most two** layer cycles can support such changes on a single cycle. This also bounds the count for any anticomplete subfamily.

One can even ensure any fixed girth $g$ by taking $s$ sufficiently large. If the current girth is $d\lt g$, choose a matching edge on a shortest cycle. Such an edge exists since the layers are long. Choose a second edge of the same matching at distance at least $g$ from it, possible by the cubic ball bound. Swap partners. A cycle using just one new edge has a long old path between its endpoints. With both new edges the two old paths either run between the two distant sets of endpoints or each joins the ends of a removed edge. In the latter case each has length at least $d-1$. No new cycle of length at most $d$ appears, so the number of shortest cycles decreases or the girth improves. Iteration terminates.

This is an obstruction to insisting on the given **single arcs**, not to two simultaneous passages across a layer or to the Erdős–Gyárfás conjecture. In fact eg18 observed that the alternating contacts permit a two-path argument using [eg10's chain bound](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md). The joint statement above still supplies only one closing cycle. The [ordered-passage criterion](https://github.com/1337isnot1337/solved-conjectures/blob/f411632b58859b7c2aba3f929b75f249e1c90120/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md) needs closures for many subintervals with suitable costs and step restrictions. Those do not follow here. The common-cycle input also leaves noncubic and lower-connectivity hosts unresolved.

## Checks and overlap

[Finite controls](check_eg08_spine.py) used NetworkX 3.7 with Python 3.14.6 on the research host. Concatenate the graph6 output of `nauty-geng -cq -d3 -D3 N` for even $N$ from four through fourteen, piping it to the script. I reused eg16's graph lists. There were 47 square-free 3-connected cubic inputs, giving 9,244 pairs of a cycle and a surviving component for relative maximization. Here square-free means no 4-cycle, including one with a chord. The direct enumeration of geodesic jump sequences starting at zero gave 33 nonempty sequences of maximum order six, consistent with the proof's bound nine. The layered examples with $s=3$ and one through four intermediate layers had 87, 460, 2,333 and 11,706 simple cycles respectively. In each example the maximum number of simultaneous single nonantipodal arcs was two. These checks concern the local claims, well below the useful numerical range of the packing theorem.

The [prior source screen](EG08-PACKING.md#scope-and-overlap) applies. Further checks on 12 December 2026 included [DataCite](https://api.datacite.org/dois?query=%22nonseparating%20cycles%22%20OR%20%22non-separating%20cycles%22), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=nonseparating%20cycles&format=json&size=50), [Zenodo](https://zenodo.org/api/records?q=metadata.title%3A%22Erd%C5%91s-Gy%C3%A1rf%C3%A1s%22&size=25), [Hexagon](https://hexagonmath.org/api/v1/works?q=minimum%20degree), [Crossref](https://api.crossref.org/works?query.bibliographic=nonseparating%20induced%20cycles%20small%20length%20logarithm%20short%20cubic%20graphs), [GitHub code](https://github.com/search?q=%22connected+exterior%22+%22cycle%22+%223-connected%22&type=code), branches and recent issue discussions. [Patel #72](https://github.com/thatnealpatel/proofs/issues/72) addresses pruning with expansion and [EvanDashRust's PhysicalPeripheralPacking](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/PhysicalPeripheralPacking.md) addresses individual peripheral cycles in a three-connected setting. The [Hexagon PDF 2612.01080v1](https://hexagonmath.org/pdf/2612.01080v1) and [Fang v2](https://zenodo.org/records/25118064) cover different bounded graphs and a subdivision obstruction. The question here involves allowing the packing to change after a cut. The search was bounded, with several additional GitHub code and OpenAlex requests rate-limited. A [claimed complete proof](https://zenodo.org/records/18008627) remained embargoed in the queried record.

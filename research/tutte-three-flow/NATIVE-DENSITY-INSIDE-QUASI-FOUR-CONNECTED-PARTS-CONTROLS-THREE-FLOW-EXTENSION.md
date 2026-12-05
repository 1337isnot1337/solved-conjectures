# Native density inside quasi-4-connected parts controls three-flow extension

Let $`J`$ be a connected ordinary terminal graph in the [spanning-triangle-tree reduction](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md), with five incidences per vertex including its genuine terminal legs. Suppose it admits a tree decomposition of adhesion at most three in which **every set of vertices in a bag induces at most twice its order many native edges**. The following two conditions each suffice for the full physical boundary theorem.

1. The girth is at least eleven.
2. The girth is at least nine and every three-vertex adhesion induces a native path of length two.

The conclusions include arbitrary simultaneous currents on two outside stars, conditional variation after one star is prescribed, full zero-sum ternary span and the singleton-or-bridge classification of the unpinned binary sums. With such parts at all required terminal nodes, the owner reduction extends the original three-flow across a spanning-triangle-tree shore for any fixed conserving choices on the other components. Girth and the outside-star geometry are understood as in the [adhesion-two theorem](SPARSE-PARTS-OF-THE-TUTTE-DECOMPOSITION-FORCE-THE-ORIGINAL-THREE-FLOW-EXTENSION.md).

For girth at least eleven, apply Grohe's decomposition of adhesion three. Its torsos are quasi-4-connected graphs or complete graphs of order at most four. A quasi-4-connected graph is 3-connected and every separation of order three cuts off at most one vertex on its smaller side. If the physical response theorem fails, some quasi-4-connected torso contains a vertex set whose **native** induced edges outnumber twice its order. The additional torso edges introduced at the adhesions do not enter the test. This localizes a possible failure strictly beyond the 3-connected torsos of Tutte's decomposition. [Grohe's decomposition theorem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.8/LIPIcs.ICALP.2016.8.pdf#page=2).

There is also a local genus obstruction. At girth eleven any dense native set contains a connected subgraph of minimum degree at least three and average degree greater than four, by removing sites of degree at most two and choosing a dense component. Its order $`s`$ is at least 486 by the strict irregular Moore bound at degree four. In a cellular embedding of this subgraph every face walk is nonbacktracking and hence has length at least eleven. With $`e\ge2s+1`$ edges, Euler’s formula gives its Euler genus at least
```math
                       2-s+(1-2/11)e\ge2+(7s+9)/11 .
```
In particular the native graph in the obstructing torso has Euler genus at least 313. If a torso has Euler genus at most $`h`$, a native dense witness there can always be chosen of order at most $`(11h-31)/7`$. These are bounds on an individual torso and its dense witness; the sum of the genera of the other parts is unrestricted.

## Why native adhesion edges help at girth nine

The path condition is hereditary: retaining all three sites retains both native path edges, and dropping a site leaves adhesion at most two. Take a leaf with private set $`X`$, adhesion $`A`$ of order $`a`$, and $`c=|E(A)|`$. Then $`2a-c\le4`$. In the [leaf absorption test](SPARSE-PARTS-OF-THE-TUTTE-DECOMPOSITION-FORCE-THE-ORIGINAL-THREE-FLOW-EXTENSION.md#absorbing-leaf-bags), a failed witness $`W\subseteq X`$ gives at least $`2|W|+1+c\ge2|W\cup A|-3`$ edges on $`W\cup A`$. A witness on at most three combined sites is impossible by girth and simplicity. The previous Moore estimate therefore gives at least 119 combined sites, hence at least 116 private sites.

With $`p\le3`$ pins in a leaf, write $`b=|E(X,A)|`$ and seed its $`r`$ nonquartic sites in the ordinary 3-core peeling argument. The bag bound on $`X\cup A`$ now includes the $`c`$ edges inside the adhesion. As in the [native degree count](SPARSE-PARTS-OF-THE-TUTTE-DECOMPOSITION-FORCE-THE-ORIGINAL-THREE-FLOW-EXTENSION.md#the-ordinary-3-core-at-a-stalled-prescription), the loss from those seeds and the exterior edges satisfies
```math
               2r+b\le4p+\min(3b,8a-b-4c)
                    \le4p+6a-3c\le24 .
```
Thus the same sixty-site Moore contradiction applies. In the final edge charge, $`s`$ sites assigned to a bag cost at most $`2s+2a-c\le2s+4`$, and a charge above $`2s`$ requires $`s\ge116`$. Using 116 in place of 117 in the [socket count](SPARSE-PARTS-OF-THE-TUTTE-DECOMPOSITION-FORCE-THE-ORIGINAL-THREE-FLOW-EXTENSION.md#counting-genuine-sockets-through-the-decomposition) gives the same conclusion.

## Small sides at girth eleven

Now allow any adhesion of order at most three. In each restricted decomposition an oriented tree edge has separator $`A`$, its two endpoint bags' intersection. Its exclusive side $`S`$ consists of the vertices appearing on the indicated side and outside $`A`$. Every neighbor of $`S`$ outside $`S`$ belongs to $`A`$. The exclusive sides are nested for successive edges pointing in the same direction along a path.

The irregular Moore bound at average degree $`d>2`$ and girth eleven, after pruning degree-zero and degree-one sites, is
```math
                  P(d)=1+d\sum_{i=0}^4(d-1)^i .
```
Suppose the graph is stalled for one of the joint prescriptions: at each site ordinary degree plus pins is at least four. There are at most six pins, at most two per site. For an exclusive side put $`s=|S|`$ and write $`p_S`$ for its pins. If $`S\cup A`$ induces a forest and $`s>0`$, then
```math
       4s-p_S\le2|E(S)|+|E(S,A)|\le(s-1)+(s+|A|-1)\le2s+1 .
```
In particular $`s\le p_S`$. Otherwise $`t=|S\cup A|\ge11`$ and the average degree on these vertices is at least $`(4s-p_S)/t\ge4-18/t`$. Since $`P(4-18/11)>25`$ and $`P(4-18/26)>164`$, we get $`s\ge162`$. Thus each side is either small, with at most six sites and a forest on its union with the adhesion, or has at least 162 sites. An empty side is small (its adhesion has at most three sites). The whole stalled graph itself has more than 100 sites: its minimum degree is at least two, hence its order $`t\ge11`$, and its average degree is at least $`4-6/t`$. [Irregular Moore bound, Alon, Hoory and Linial](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

We use the following elementary tree observation twice. Mark each tree edge whose two exclusive sides are both large. These edges form a connected subtree when nonempty, by nesting. At either end node of that subtree all its branches away from the subtree are small exclusive sides. Indeed a purported large branch there has a large opposite side containing the large side towards the subtree, so its edge would also be marked. If no edge was marked, orient each edge toward its large side when present and arbitrarily otherwise. A sink then has only small branches. This works for a single bag as well.

## Peeling with all the small branches present

When a marked subtree exists, choose an end node whose side away from its one marked edge has at most three pins. The two ends give disjoint exclusive sets, also when there is only one marked edge. Let $`B`$ be its original bag and $`A`$ its adhesion towards the marked subtree. In the sink case use the sink bag and take $`A=\varnothing`$. Write $`R`$ for its whole exclusive side, or for the whole graph at a sink. Thus $`R`$ consists of $`B\setminus A`$ and the disjoint small exclusive branches $`Y`$ at that node. There are at most $`p=3`$ pins in $`R`$ at an end and at most six at a sink.

Each nonempty $`Y`$, of order $`y`$, has its own adhesion in $`B`$. The forest bound gives $`|E(Y)|+|E(Y,B)|\le y+2`$. Any surplus above $`2y`$ is at most one and requires a singleton branch. Write $`l`$ for the number of such surplus branches. Each consumes at least one pin, so $`l\le p`$. Sparsity in the original bag and summation over the small branches now give
```math
                |E(R)|\le2|R|+l,\qquad
                |E(R\cup A)|\le2(|R|+|A|)+l .
```
As before, $`r`$ counts nonquartic sites in $`R`$, and $`b=|E(R,A)|`$. The deficiency below degree four in $`R`$ is at most $`p`$. The two displayed counts give
```math
           2r+b\le4p+4l+\min(3b,8|A|-b)
                 \le4p+4l+6|A|\le48 .
```
At an end the last bound is at most 42; at a sink the adhesion is empty. If the native quartic sites had empty ordinary 3-core, take the nonquartic seeds in $`R`$ first and append its quartic sites in the global deletion order. Each added site has at least two earlier neighbors except for losses on the $`b`$ actual outside edges. The first hundred sites would therefore span at least $`200-48=152`$ edges. Both an end and a sink have enough sites, and there are at most 24 seeds. This contradicts $`P(76/25)>100`$.

All induced subproblems inherit the ordinary bag sparsity and adhesions of order at most three. The low-site lift and the [owner-complement induction](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md#marked-sums-and-the-ternary-span) now supply the physical boundary statements once the socket counts below are checked.

## The number of missing incidences in a dense induced set

We need a second bound that applies without pins. For any induced graph $`H`$ in this decomposition put
```math
                       D=\sum_{v\in H}(5-\deg_H(v)).
```
If $`D\le28`$, then $`|H|\le6D`$. For an exclusive side put $`D_S=\sum_{v\in S}(5-\deg_H(v))`$. If $`S\cup A`$ is a forest and $`s>0`$, the preceding forest count gives $`5s-D_S\le2s+1`$, hence $`s\le D_S`$. If it contains a cycle and $`s>D_S`$, its average degree is at least $`4s/(s+|A|)\ge4-12/t`$ with $`t=s+|A|\ge11`$. Now $`P(4-12/11)>78`$ and $`P(4-12/79)>389`$. In particular each exclusive side either has $`s\le D_S`$ or has at least 387 sites.

Use the same marked-subtree observation, taking sides of at least 387 sites as large. If there is a marked edge, choose a subtree end with $`D_R\le14`$. Otherwise use a sink with empty parent adhesion. Write $`X=B\setminus A`$ and let $`Y`$ be all the side branches there, with total order $`y`$. They are disjoint and small, so $`y\le D_Y`$. The ordinary bag bound on $`X`$ gives
```math
           5|X|-D_X\le4|X|+5|A|+5y,\qquad
           |R|\le5|A|+6D_R .
```
Indeed all ordinary edges out of $`X`$ meet $`A`$ or $`Y`$. At an end $`|R|\le15+6\cdot14=99`$, contradicting its large side. At a sink this proves $`|H|\le6D`$. The estimate also sums over disconnected terminal graphs of total deficit at most 28.

If a component left by removal of a site of degree at most three had no old genuine terminal, then its missing incidences would all lead to the removed site. It has $`D\le3`$, so its order is at most 18. By simplicity it has minimum internal degree at least four, contradicting the girth-eleven Moore bound. This supplies the required socket in each such component.

For the [original-shore frontier test](ITERATED-OWNER-THREE-CORES-FORCE-PHYSICAL-EXTENSION.md#a-global-density-estimate-independent-of-recursion-depth), suppose a surviving set $`K`$ obstructs the required sockets. It has order at least 29, at most $`w\le11`$ sites of degree below five in $`K`$ and total positive deficiency below four at most $`\Delta\le6`$. Let $`U`$ be its sites in terminal parts. At most $`w`$ edges lead to its earlier slices. Thus the total deficit from degree five on $`U`$ is at most $`w+\Delta+w\le28`$, and $`|U|\le168`$. The number of strong sites in earlier slices is at most $`\Delta`$. Hence $`|K|\le168+w+\Delta\le185`$. On the other hand the average internal degree of $`K`$ is at least $`5-(w+\Delta)/|K|\ge5-17/29`$, and $`P(5-17/29)>185`$. This contradiction supplies the required four sockets in a bridge block and the fifth socket in the exterior.

## A dense 3-connected family already covered at girth nine

Start with a quartic three-vertex-connected core of girth at least nine. Take an Euler orientation. For each overlap path replace one directed core edge $`a\to b`$ by $`a\to u\to v\to w\to b`$ and add one outgoing edge from each of $`u,v,w`$ to three further distinct core sites. All outdegrees are two, so every induced subset in this enlarged bag is sparse and the entire bag has edge count twice its order. Use disjoint old sites for different paths in a bag. The [verifier](verify_three_site_adhesions.py) supplies attachment choices preserving girth in a four-edge-connected, three-vertex-connected quartic Cayley graph on 660 vertices.

Form an arbitrarily long chain by identifying successive overlap paths $`u,v,w`$ and their two edges. Each shared end has ordinary degree five, and the shared middle site has ordinary degree four. A cycle using both sides of an overlap contains an alternative path on each side between two distinct overlap sites. Each such path has length at least seven since it closes with a path of length at most two in the overlap. Thus the graph still has girth at least nine. Each join subtracts three sites and two edges from the sums, adding four excess edges above twice the order.

Deleting at most two sites leaves the surviving old vertices of each core in a connected component. Within a given core, each deleted old site or damaged replacement path can destroy at most one of three internally vertex-disjoint paths joining two surviving old vertices, as the old paths are edge-disjoint as well. Adjacent cores have three disjoint connections, one through each shared site, with distinct old endpoints. At least one survives. Every surviving shared end still has an old neighbor among its four. The middle site has two old neighbors of its own; if both are deleted, both ends remain. This proves three-vertex-connectivity. As in the [two-site construction](SPARSE-PARTS-OF-THE-TUTTE-DECOMPOSITION-FORCE-THE-ORIGINAL-THREE-FLOW-EXTENSION.md#four-edge-connected-examples-with-overlapping-bags) the old core detours preserve the lower bound four for edge cuts splitting a core. After contracting intact cores, neighboring cores have five edge-disjoint connections through the path. If all cores are on one bank, a shared end on the other bank has four incidences to cores; a lone shared middle site has degree four. This also proves four-edge-connectivity.

With at least two bags the entire graph is a dense 3-connected Tutte torso. Its path adhesions give all the required responses by the girth-nine theorem. On five bags the verifier checks 64 prescribed two-star words on 3,312 sites and 6,640 ordinary edges. The new theorem leaves dense native subsets inside quasi-4-connected parts unresolved.

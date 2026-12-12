# A nine-halves lower bound after any two independent deletions

Let $`G`$ be a simple cyclically six-edge-connected cubic graph of girth at least eight. Let $`ab`$ and $`cd`$ be any independent edges and put $`H=G-\{ab,cd\}`$, retaining the four ends as degree-two marks. If $`H`$ has a circular $`r`$-flow with $`r<9/2`$, then **$`G`$ has a nowhere-zero integer five-flow**. The flow can even keep the orientation of the given circular flow on $`H`$ and give the two restored edges unit current.

Consequently, for every such pair in a smallest five-flow counterexample, the smoothed deletion core has circular flow number in $`[9/2,5]`$. Indeed a smallest counterexample is cubic, cyclically six-edge-connected and has girth at least eleven. The deletion core is still connected and bridgeless. If a smaller cut is created, it comes from a cut of size at most three in $`G`$ containing the deleted edges needed to reduce its size to zero or one. In this cyclically six-edge-connected cubic graph any such nontrivial edge cut isolates a single vertex, and two independent deletions remove at most one of its incident edges. Smoothing preserves the flow number and reduces the order, so minimality supplies the upper bound. [Minimum-counterexample reductions and sources](README.md#tuttes-5-flow-conjecture).

## The four small directed bonds

Fix a circular $`r`$-flow for $`r<9/2`$ on $`H`$. At a shore with $`k`$ outgoing and $`l`$ incoming edges put $`F=4k-l`$. Suppose the given orientation fails to extend to a five-flow for all four unit orientations of the restored wires. The [two-wire cut criterion](FREE-WIRE-DIRECTIONS-AT-TIGHT-CIRCULAR-CUTS.md#an-exact-test-for-two-wires) supplies shores $`S_{ij}`$ with just $`i,j`$ among the marks and $`F=1`$, for $`i\in\{a,b\}`$ and $`j\in\{c,d\}`$. Every unit-capacity shore and its complement are connected. Its width is $`5k-1\le r/(5-r)<9`$, so it has one outgoing and three incoming edges. The orientation imbalance at each vertex, counted as outdegree minus indegree, is zero at a mark and is $`+1`$ or $`-1`$ at each ordinary cubic vertex.

Take $`A=S_{ac}`$ and $`B=S_{ad}`$, and write
```math
 I=A\cap B,\qquad O=V(H)\setminus(A\cup B),\qquad
 P=A\setminus B,\qquad Q=B\setminus A.
```
The regions contain respectively $`a,b,c,d`$. Unit-capacity uncrossing gives $`F(I)=F(A\cup B)=1`$ and no ordinary edge between $`P`$ and $`Q`$. In particular $`I,O`$ each have boundary four in $`H`$ and boundary five in $`G`$. The only restored edges between these four regions are $`ab`$ from $`I`$ to $`O`$ and $`cd`$ from $`P`$ to $`Q`$.

Any tight single-mark shore of either sign contains exactly three vertices. In fact both sides are connected. Cyclic six-connectivity makes one acyclic in $`G`$. A tree in a cubic graph has order equal to its boundary minus two, here three. If the tree is the side with the three other marks, those three vertices have total imbalance zero in $`H`$, contradicting its directed boundary imbalance of magnitude two. Thus the single-mark side is a three-vertex path. Its two ordinary vertices both have imbalance $`-1`$ on a tight shore or both $`+1`$ on the complement of one.

For every mark there are single-mark paths of both signs. Its two pair witnesses intersect in the negative path, while the complement of the union of the other two gives the positive path. The two paths meet only at the mark, since the ordinary vertices have opposite imbalances. The mark has degree two in $`H`$, so it is an endpoint of both paths. In particular $`I`$ and $`O`$ are paths of length two ending at $`a`$ and $`b`$ whose ordinary vertices have respectively negative and positive imbalance. Together with the restored edge $`ab`$ they form a path $`Z`$ of length five, possibly with additional edges among its six vertices.

## A short cycle in the original graph

Let $`e_H(I,O)`$ count ordinary edges joining $`I`$ to $`O`$. Counting the two remaining regions gives
```math
            |\delta_G(P)|+|\delta_G(Q)|=10-2e_H(I,O).
```
Indeed their only edge to one another is $`cd`$, and the ordinary edges leaving $`I,O`$ contribute $`8-2e_H(I,O)`$. Every forest with $`v`$ vertices and $`j`$ components in a cubic graph has boundary $`v+2j`$. Thus a region of width at most five whose complement contains the six vertices of $`Z`$ must itself be a forest, by cyclic six-connectivity, and has at most three vertices. As soon as $`|V(G)|>12`$, the displayed identity forces one of $`P,Q`$ to have width at most four. Otherwise both would have width five and $`G`$ would have at most twelve vertices. A cubic graph of girth at least six has order at least fourteen, by the disjoint trees of depth two growing on either side of an edge.

Say $`P`$ is the region of width at most four. The argument with $`Q`$ interchanges $`c,d`$. It is a connected tree of one or two vertices (two components of a forest already give width at least six). If $`P=\{c\}`$, its two ordinary edges lead to distinct vertices of $`Z`$ and produce a cycle of length at most seven. If $`P`$ has two vertices, it has three ordinary edges to $`Z`$. Among their three attachment sites on the five-edge path $`Z`$, two have path distance at most two, allowing coincident sites. Those two edges and their endpoints' paths in $`P`$ and $`Z`$ give a cycle of length at most five. Simplicity excludes coincident endpoints on both sides. This proves the asserted restoration at girth at least eight.

## The eight-port remainder at girth seven

At girth at least seven the two-vertex alternative is already excluded. A singleton $`c`$ or $`d`$ can attach to the five-edge path $`Z`$ only at its two extreme vertices, since closer attachments produce a cycle of length at most six. The same reasoning with $`S_{bc},S_{bd}`$ gives a second five-edge path through $`ab`$, using the negative path at $`b`$ and the positive one at $`a`$. These two five-edge paths share only $`a,b`$ and their joining edge. Indeed opposite-sign ordinary vertex pairs are disjoint by their imbalances. If the two negative pairs, or the two positive pairs, overlapped, their paths to $`a,b`$ would give an ordinary $`a`$-to-$`b`$ path of length at most four, making a cycle of length at most five with $`ab`$.

Since each of $`c,d`$ has only two ordinary edges, they attach to the two extreme vertices of different five-edge paths. The resulting twelve-vertex subgraph is a subdivision of $`K_4`$. Its opposite edges $`ab,cd`$ have length one, and the four edges around the cycle of marks have length three. It is induced: every vertex is at distance at most one from a mark and every two marks are at distance at most three, so a further internal edge creates a cycle of length at most six. Exactly eight edges leave this configuration, one from each internal subdivision vertex. If the graph has more than eighteen vertices, this is a cyclic eight-edge cut, since a forest with boundary eight has at most six vertices.

The eight exterior currents matter even for a four-flow on the opened configuration. Delete $`ab,cd`$ and orient the remaining twelve-cycle consistently. In cyclic order $`a,c,b,d`$ give the marks through-currents $`3,1,3,1`$. On the central edge of each length-three path use current two. At every ordinary vertex the difference determines an exterior current of magnitude one, so this is an integral four-flow on the eight-port fragment. Fix these eight exterior values, now working modulo five. A change to the current is constant along each length-three path. Every such path had the values $`1,2,3`$ in some order, so its shift belongs to $`\{0,1\}`$. Number the shifts $`x_1,x_2,x_3,x_4`$ consecutively around the cycle starting at $`a`$. To restore the two wires, conservation on their endpoint pairs gives
```math
    x_1+x_3=x_2+x_4,\qquad x_1\ne x_2,\qquad x_1\ne x_4
             \quad \text{in }\mathbb F_5 .
```
The inequalities force $`x_2=x_4=1-x_1`$, making the equality impossible whether $`x_1=0`$ or $`1`$. Therefore this particular boundary prescription cannot be extended locally. Whether an exterior always offers another prescription, or whether $`9/2`$ can be improved for minimum counterexamples, remains open.

## What forces the next possible width

The short-cycle contradiction used only the existence of a width-four witness for each of the four wire directions. Indeed for two crossing width-four witnesses the intersection and union have unit directed capacity. Their ordinary boundary widths sum to at most eight by submodularity, and each is a positive integer of the form $`5k-1`$, so both widths are four. The same argument applies to each pair of witnesses used to make the positive and negative single-mark paths.

For girth at least eight and any circular $`r<5`$ on the opened graph of a hypothetical counterexample, **some direction has only witnesses of width greater than four**. Pick one such witness with $`k`$ outgoing edges. Its $`4k-1`$ incoming edges and the two restored wires give a bond of $`G`$ of size $`5k+1`$, where
```math
                    2\le k\le\frac1{5-r}.
```
It separates both restored endpoint pairs. Compared with one unit at each incoming edge and $`r-1`$ at each outgoing edge, conservation in the reference flow $`f`$ gives the exact sum of nonnegative deviations
```math
 \sum_{e\ {\rm in}}\big(f(e)-1\big)
 +\sum_{e\ {\rm out}}\big((r-1)-f(e)\big)=1-k(5-r).
```
If the endpoint distance in $`G`$ between the two deleted edges is at least $`5k-1`$, this bond is cyclic. In fact both shores contain an endpoint of each deleted edge. A connected tree shore of boundary $`5k+1`$ would have $`5k-1`$ vertices, giving a path of length at most $`5k-2`$ between the edges.

In particular, for $`9/2\le r<14/3`$ the bond has size eleven. At $`r=9/2`$ every one of its seven incoming currents is one and both outgoing currents are $`7/2`$. Equivalently, after multiplying the reference bounds by two and taking an integer circulation in the same orientation in $`[2,7]`$, all nine ordinary currents directed outward across this bond are $`-2`$ modulo nine. Thus if two deleted edges have endpoint distance at least nine and no cyclic eleven-edge bond separates both endpoint pairs, their deletion core in a smallest counterexample has circular flow number at least $`14/3`$.

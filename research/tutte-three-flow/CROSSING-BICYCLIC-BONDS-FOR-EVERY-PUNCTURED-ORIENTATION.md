# Crossing bicyclic bonds for every punctured orientation

Consider a vertex-minimum four-edge-connected counterexample in its simple quintic form. Except possibly at one edge, the following holds for **every** ternary orientation of the punctured graph. Each ordinary site has a bond separating it from both roots with at most two arcs in the direction needed to reverse three paths there. Both shores contain at least two independent cycles. However the bonds cannot be chosen simultaneously without crossings. Every crossing of two such bonds has at most four physical edges between one specified pair of opposite corners, regardless of the widths of the bonds.

A laminar family of these bonds missing just $t$ ordinary sites gives an exact boundary reduction. Contracting its maximal shores leaves at most $t+4$ quotient sites and the sum of the maximal shores' widths is at most $7t+8$. This conclusion requires no prior bound on the individual cuts. [Routing to a fixed target across two shores](A-SINGLE-ENTERING-ARC-FOR-EACH-PARALLEL-CLASS-OF-THREE-FLOW-PORTS.md).

## A local alternative at every ordinary site

Let $G$ be a loopless four-edge-connected quintic graph, $e=uv$ and $H=G-e$. Choose a unit ternary orientation of $H$ with two outgoing arcs at each root and one or four at each ordinary site. Such an orientation exists at every edge of a minimum counterexample by contracting $e$, taking a flow on the smaller graph and separating the roots. If their residues were nonzero, filling $e$ would already give a three-flow. Sign the ordinary sites by $+1$ for outdegree four and $-1$ for outdegree one. Let $\sigma(W)$ be the sum of these signs in a root-free shore $W$. The total ordinary sign sum is zero. [Puncture orientation and protected fans](FIVE-PORT-EXTENSION.md).

For a negative site $w$, identify the two roots temporarily as a source. If three directed arc-disjoint paths reach $w$, take simple paths from the identified source and expand them. Two start at one root and one at the other since each root has just two outgoing arcs. Reverse the paths and insert $e$ from the double start toward the single start. The roots have outdegree one and $w$ has outdegree four, giving a three-flow on all of $G$. The positive-site test reverses every direction first.

Otherwise let $k\le2$ be the maximum number of paths to $w$. A minimum directed cut gives a root-free shore containing $w$ with $k$ entering arcs. It can be taken to be a bond in the original graph. Keep the connected component containing $w$ in the underlying undirected graph of the shore. Its entering capacity cannot increase. Absorb into it all components of the complement except the one containing the identified root. Each absorbed component is adjacent to the retained shore and has no edge to the rest of the complement, so the shore stays connected and the capacity again cannot increase. Minimality keeps the capacity at $k$. Splitting the roots and including $e$ keeps the connected complement connected.

Write $d(W)$ for its physical width. Since $e$ is in the complement,
```math
                 d(W)=3\sigma(W)+2k .
```
Thus $\sigma(W)\ge0$, even though the chosen site is negative. If $\sigma(W)=0$ then $k=2$ and $d(W)=4$. For a positive site the same proof yields a shore with $k\le2$ arcs **leaving**, $\sigma(W)\le0$ and $d(W)=3|\sigma(W)|+2k$. Call such a bond a witness for sites of the corresponding sign on its root-free shore. A neutral witness serves either sign.

For a witness with $k$ entrants let $a$ count negative sites in $W$ and $b$ count positive ordinary sites in the complement. Summing indegrees in $W$ gives $|W|+3a-k$ internal edges. Summing outdegrees in the complement of $W$ in $H$ gives $|W^c|+2+3b-k$ internal ordinary edges, since each root contributes two. Restoring $e$ gives the exact cycle ranks
```math
       \beta(G[W])=3a+1-k,\qquad \beta(G[W^c])=3b+4-k .
```
The first count has $a\ge1$, and both ranks are at least two. For a leaving witness exchange positive and negative. In particular the neutral witnesses are nontrivial four-cuts.

## The size of a laminar part

Take any laminar collection of witness shores, meaning two are disjoint or one contains the other. Include a shore only if it serves at least one ordinary site. Call a site missed if no shore in the collection serves its sign there. Let $t$ be the number missed and $p$ the number of misses in the union of the inclusion-maximal shores.

For each maximal shore $W$ one has
```math
         |\sigma(W)|\le \#\{\text{missed sites in }W\}.
```
For example, if $\sigma(W)>0$, every covered positive site in $W$ belongs to a proper witness of nonpositive sign sum inside $W$. Any such witness must lie inside by laminarity and maximality. The maximal nonpositive witnesses within $W$ are disjoint and have total sign sum at most zero. The remaining positive sites are all missed, proving the inequality. Negate the signs for $\sigma(W)<0$.

The maximal strict shores consequently number at most $p$. Write $h$ for the number of nontrivial four-bonds of $G$. Each maximal neutral shore uses a different one because all shores avoid the roots. Contract the maximal shores, keeping individual edge incidences. The uncontracted sites consist of the two roots and exactly $t-p$ ordinary sites. Hence the quotient order and total interface satisfy
```math
 |V(\mathrm{quotient})|\le t+h+2,\qquad
       \sum_{W\text{ maximal}}d(W)\le7p+4h .
```
Indeed $\sum|\sigma(W)|\le p$ and each width is at most $3|\sigma(W)|+4$.

For an exact three-flow test keep the actual boundary response of each contracted shore: the set of sign words on its labelled half-edges that extend to a unit ternary circulation at every site inside. Fix reference directions on the quotient edges and test the signs at the ordinary quotient sites, including the two restored roots in $G$, against these responses. The test is equivalent to a flow on $G$ because the maximal interiors are disjoint and the two outward signs on any shared edge must be opposite. Their joint list uses at most $2^{7p+4h}$ boundary sign words. The quotient and the tables have finitely many abstract possibilities for fixed $t,h$. Four-edge-connectivity is preserved by the contractions. The calculation gives neither an order bound for an individual contracted shore nor a uniform bound on $t$.

If every bond with two bicyclic shores has width at least $\lambda>4$, each maximal shore of a nonempty laminar collection contains at least $\lceil(\lambda-4)/3\rceil$ misses. Even without such a width gap, if no neutral witness is available, a laminar collection cannot miss only one site in a simple quintic graph. Its sole possible maximal shore would contain the miss and all the ordinary sites. It would have width at most seven, whereas the cut surrounding the two adjacent roots has width eight.

## Why a complete family crosses

In a global vertex minimum there are at most two nontrivial four-cuts, and either shore has order at most $n/2+1$ for $n=|V(G)|$. A simple quintic graph has order at least six, and the order-six graph is $K_6$, which has a three-flow: partition its vertices into two triples, orient each internal triangle cyclically and all nine crossing edges from one triple to the other. Thus $n>6$ in a minimum. A single neutral shore is too small to contain all $n-2$ ordinary sites. [Four-cut number, orders and exact two-cut structure](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#every-original-four-cut-is-within-one-vertex-of-a-bisection).

If a laminar family had no misses then every maximal shore would be neutral and those shores would partition the ordinary sites. When there are two four-cuts, their disjoint smaller shores $P,Q$ have size $n/2-1$, leaving exactly two vertices joined by an edge. Two disjoint shores chosen from the two cuts and covering precisely $n-2$ sites must both have the smaller size: choosing one larger shore makes their sizes sum to at least $n$. Thus the roots must be the two leftover vertices and $e$ their unique edge. This identifies the sole possible exception. It does not assert that a complete laminar family exists there.

At every other puncture and in every punctured orientation, even selecting just one local witness for each site necessarily gives a crossing. For any two crossing witnesses $A,B$, the four corners are $I=A\cap B$, $P=A\setminus B$, $Q=B\setminus A$ and $D=V\setminus(A\cup B)$. If both cuts are witnessed by at most two entering arcs, the directed cut identity gives
```math
 d^-(A)+d^-(B)=d^-(I)+d^-(A\cup B)+|E(P,Q)|.
```
The bound $|E(P,Q)|\le4$ follows, also for two leaving cuts by reversal. If $A$ uses entrants and $B$ uses exits, then
```math
 d^-(A)+d^+(B)=d^-(P)+d^+(Q)+|E(I,D)|.
```
Here $|E(I,D)|\le4$. Both roots lie in $D$, so the deleted edge does not change either diagonal count. These are bounds on the edges joining the specified opposite corners. Individual corner boundaries and the widths of the two crossing bonds may be larger.

The executable check constructs minimum directed witnesses or reverses physical fans at every ordinary site of two graph families. It checks both cycle-rank formulas, the diagonal identities and the laminar interface estimate. [Verification program](verify_punctured_orientation_crossing_bonds.py).

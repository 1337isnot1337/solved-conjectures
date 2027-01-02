# How small the three-flow count can be at a removable edge

For a connected graph $G$, let $F(G)$ count nowhere-zero ternary circulations with one reference orientation per edge. Fix a nonloop edge $e=xy$ and delete the edge itself when contracting it. Write $f(1)$ for the number of assignments of nonzero currents to **every original edge** with divergence $+1$ at $x$, $-1$ at $y$, and zero elsewhere. Write $f(0)=F(G)$. Then
```math
 F(G/e)=F(G-e)+F(G),\qquad f(1)=F(G/e)-F(G)/2.
```
Indeed each contracted row has a unique conserving split current on $e$, possibly zero. For prescribed dipole one, translating that current by one leaves a nonzero edge value except in one of the two nonzero split classes. Those classes have equal size by reversal.

Even among simple quintic five-edge-connected graphs **with** a three-flow, $F(G)/F(G/e)$ can be exponentially small in the number of vertices. This holds at an edge belonging to a matching of linear size removable while preserving four-edge connectivity. The same exponential suppression holds for $f(0)/f(1)$. In the opposite direction, every flowable graph of order $n$ satisfies
```math
 F(G)/F(G/e)\ge 2^{1-n}.
```
The [binary-cube bound](A-LINEAR-SPACE-OF-ATTAINABLE-DIPOLES-IN-THE-ORIGINAL-QUINTIC-GRAPH.md#the-size-of-each-attainable-fiber) gives $F(G)\ge2^{m-2n+2}$. Specifying the $m-n+1$ nonzero chord currents of a spanning tree in $G/e$ determines its flow, so the denominator is at most $2^{m-n+1}$. If contraction creates loops they are free chords. These two bounds locate the worst-case loss on the exponential scale.

## The comparison at five-edge connectivity

Use the [five-port chain](CORE-CONE-OBSTRUCTION.md#exact-concentration-and-its-scope) with $18k+9$ interior vertices, $k\ge1$. Its five port owners are distinct, and adding a common cap site gives a simple quintic five-edge-connected graph. A balanced boundary row has four signs equal and one opposite. The five positive counts for the position of its minority, after fixing the majority sign, give probabilities by normalization. In the established port order write $p$ for the probability of a minority in the first two positions, $q$ in the next two, and $j$ in the last position. The exact transfer matrices give $1-p=O((1955/2190)^k)$.

Take two copies, join their last ports by a wire, join both first ports and both second ports to a new site $x$, and the other four ports to a new site $y$. Add the single edge $e=xy$. The resulting graph has order $n=36k+20$. The port owners in each copy are distinct, so the graph is simple. All sites have degree five. Contracting each copy to a single site gives four sites with two single edges joining opposite pairs and two edges along each of the other four pairs. Its edge connectivity is five. A cut partly splitting both copies costs at least six. In fact any internal cut in a copy costs at least three, by putting its cap first on one side and then on the other. A cut partly splitting one copy with every other site on the same side costs at least five by the cap connectivity. If the other three quotient sites split, they contribute at least three crossings along their triangle, in addition to the three internal crossings. This proves that the new graph is five-edge-connected. Thus $e$ can start a greedy maximal deletion preserving four-edge connectivity, with at least $(n+4)/5$ edges in its final matching.

In $G/e$, for each pair of minority labels, the joining wire determines the relative majority signs of the two copies. There are two choices of their common reversal. The eight remaining boundary currents globally sum to zero, so their incidence with the contracted site imposes no further condition. The two minority labels are independent with probabilities $p,q,j$ in the three groups. In a copy with minority in the first two positions, its pair at $x$ sums to zero. Otherwise both signs there are the majority. The two majorities are opposite when the joining wire is the minority in both copies or in neither. Hence the split current at $e$ is nonzero precisely when one minority is in the first group and the other outside it, or when the labels belong to the second and third groups in either order. Consequently
```math
 0<\frac{F(G)}{F(G/e)}
   =2p(1-p)+2qj
   =O\big((1955/2190)^k\big).
```
For the one-dimensional section on this edge, the normalized Fourier coefficient at either nonzero frequency therefore equals
```math
 \frac{f(0)-f(1)}{f(0)+2f(1)}=-\frac12+\frac34\frac{F(G)}{F(G/e)}.
```
Thus it approaches the extremal negative value $-1/2$ exponentially quickly on actual five-connected graphs with positive counts at zero. The dipole on $e$ here is an actual coordinate in every removable matching containing it. Extending the matching leaves its counts at zero and at that coordinate unchanged. The calculation rules out a uniform or subexponential lower bound on this ratio at a prescribed edge. It leaves open whether some choice of edge or a joint choice among directions must always give a strictly positive count at zero.

## Which Fourier data can coincide at connectivity three

There is an exact comparison over arbitrarily many dipoles if all width-three cuts are allowed to isolate individual cubic sites. Take two adjacent sites $u,v$ and $r\ge2$ disjoint copies of $K_4$ on sites $a_i,b_i,c_i,d_i$. In each copy join $a_i,b_i$ to both $u$ and $v$, and mark $a_i b_i$. The marks form an actual matching $M$. Contract $uv$ to form a second graph, deleting $uv$. For $b\in\mathbb F_3^r$ let $f(b),g(b)$ count full assignments on the first and second graphs with opposite divergences $b_i,-b_i$ at the marked endpoints. With $k$ the number of its nonzero coordinates,
```math
 g(b)=4^{r-k}10^k,\qquad f(b)=\tfrac23\big(g(b)-4^r\big).
```
Thus $f(0)=0$, $g(0)>0$, and both are positive at every nonzero vector. After multiplying the second tensor by $2/3$, **every nonconstant Fourier coefficient agrees exactly**. Even as complete probability laws the normalized tensors differ in total variation by at most $2^{-r}/(1-2^{-r})$. Indeed $\sum_b g(b)=24^r$, and the constant subtracted has total mass $12^r$.

To compute these counts, the cubic sites $c_i,d_i$ must be a source and a sink in one of two orders. Their incident currents at each of $a_i,b_i$ cancel. With the mark absent and local opposite divergences prescribed as $t,-t$, record the net current into $u$ at residues $0,1,-1$. If $t=0$, both sites transmit a unit from one hub to the other, giving counts $(4,2,2)$. For $t\ne0$ each site's two links have equal signs, opposite to those at the other site, giving $(2,0,0)$. Filling the mark with either nonzero sign gives kernels $(4,0,0)$ at $b_i=0$ and $(6,2,2)$ otherwise. The two nontrivial Fourier coefficients of each kernel are four. Contracting the hubs selects the product of their masses; leaving $uv$ in place accepts either nonzero total hub current. Ternary inversion gives the displayed formula. Before filling the marks, the same calculation gives $\tfrac23(8^{r-k}2^k-2^r)$, positive on every proper coordinate-support stratum including all sign choices.

For the width statement, any cut separating $u$ from $v$ costs at least $2r+1$ even after deleting $M$. On a shore avoiding both hubs, a cell containing at least two of its marked endpoints pays at least four hub incidences. A cell containing one pays two hub incidences and at least two internal edges in the diamond $K_4-a_i b_i$. A nonempty cell portion consisting only of cubic sites costs three for a singleton and four for the pair. Contributions sum over cells. Thus every cut of width three in either the original graph or $G-M$ isolates one cubic site. This comparison explains why the nonconstant dipole frequencies and positivity of every proper boundary section alone cannot recover the zero target in that class. Four-edge connectivity excludes these cubic sites; the five-connected comparison above shows that it can still leave exponentially little relative mass at the target.

The [verifier](verify_physical_matching_contrast.py) compares native graph contractions, the minority-label calculation and the exact Fourier kernels.

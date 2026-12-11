# No cubic ball of radius three

**Research draft, 11 December 2026.** This tightens the [parallel uniform-bound proof on Erdős 757](https://github.com/1337isnot1337/solved-conjectures/blob/bdc867582/research/erdos-757-stability/UNIFORM.md), referred to below as the radius-five proof. Its notation, three-point deletion, small covers and analysis of an internal triple are used here. The improvement in this note is to classify the root directly, with no assumption about internal triples at its neighbors. No independent review or formal verification. The sharp constant is still open. See [sources](SOURCES.md).

Let $H$ be a smallest counterexample, by edges, to

```math
60\tau\le (13-\eta)n+15m+\tfrac{25}4 c,\qquad \eta=\tfrac1{1080}.
```

The class consists of linear triple systems without $F_7$, in which $r\ge2$ points span at most $r-2$ triples. We use $n,m,c$ for nonisolated points, edges and nontrivial components, and $\tau$ for the minimum size of a set hitting every edge. Write $A=13-\eta$, $C=25/4$, $D=2+\eta$, and $s=An+15m+Cc-60\tau$. Drop isolates. Write $R_i$ for the property that all points within distance $i$, including the point itself, have degree three. Distance is in the graph joining points on a common edge.

## Inputs and constants

The local estimates of the radius-five proof work for $0<\eta\le1/1000$. Here are details on the margins used. For any nonnegative decimal in this proof the finite expansion gives the exact rational number.

- Each light component ($s<20$) allows any point in a minimum transversal. Removing one redundant edge, meaning one whose deletion preserves $\tau$, costs at least $15-2C=2.5$ in slack. A light component reached by only one deleted edge would make it redundant.
- A cubic deletion in a piece of slack below 2.35 leaves one or two light pieces and no isolates. A replaceable piece in a split from a parent of slack at most $D$ has slack at most $D+3A+15+C-60<2.35$. In particular a point adjacent to a leaf cannot be cubic in a parent with slack below 2.35.
- The two-edge incompatibility test costs $60-2A-30\ge4$. Two incompatible degree-two points, when each light piece touches two of the erased edges, require slack at least $2A+45-60-C>4.74$ in the adjacent case, and $2A+60-60-3C>7.24$ otherwise. Thus the first-deletion argument works since $D+C-4<4.35$.
- For three deletions, $3D+C-A<0$, $3D+4C-2A<5.01$, $3D+4C-A<18.01$ and $3D+2C-A<5.51$. The small-cover test on $l=3,4,5$ points uses $2l\eta\le0.01$. In particular three cubic points cannot hit all triples at three other cubic points.
- Consequently the maximum degree of $H$ is three, and at any $R_2$ point there is no claw, meaning three pairwise nonadjacent neighbors. These conclusions use the arguments of the radius-five proof through “Covers of small sets”, before its final layer count.

Suppose that 0 is an $R_3$ point. Label the incident triples $012,034,056$. We use “A triple inside the neighborhood” of the radius-five proof here. Its argument needs only $R_3$. Indeed 0 and each of 1 through 6 are claw-free. The exclusion of **two** internal triples at one of these points uses claw exclusion only at that point and a three-point cover within its closed neighborhood. The later cases use claw exclusion only at 0 through 6, and all the outside labels used for the four- and five-point covers are within distance two of 0. No assumption on the degrees of points at distance four is used. Thus no triple lies wholly among 1 through 6.

## Seven cross graphs

Call 1 through 6 the neighbors. Points outside 0 through 6 are outside points. A pair of neighbors from different pairs of the partition $12,34,56$ is a cross pair if they are adjacent. Denote such an adjacency by $ij$ and its actual triple by $ija$, with $a$ outside. The cross graph has maximum degree two, since there is no internal triple.

If all three bipartite graphs between pairs are matchings, complete them to perfect matchings. The result is a six-cycle or two triangles. In the cycle, opposite points are paired so one color class is a claw at 0. In the triangle case a missing edge would give a claw with the point of the other triangle in the unused pair. Thus both triangles are complete. The last paragraph of “Excluding a cubic ball” in the radius-five proof applies verbatim, since all neighbors are claw-free. In detail, label them $x_i,y_i$ with cross edges within each letter and pair $x_iy_i$. Write $a_{ij},b_{ij}$ for the corresponding outside labels on $x_ix_j$ and $y_iy_j$. For distinct $i,j,k$, the neighbors $y_i,x_j,a_{ik}$ of $x_i$ have their first two nonadjacent. The full list of edges at $x_j$ shows it is nonadjacent to $a_{ik}$ as well. Thus $a_{ik}$ is one of $b_{ij},b_{ik}$. This gives nine edges on at most ten points.

Otherwise relabel with $13,14$ present. If 2 meets both 3 and 4 we get row I below. If it meets just 3 then 2 and 4 must between them meet 5 and 6, and they have one slot each. This is II. If 2 misses both 3 and 4 it meets at least one of 5 and 6, because a missed point must meet both 3 and 4. If it meets both, the rest is a matching on $34$ against $56$, giving III, IV or V. If it meets only 5 the result is VI.

| Row | Cross pairs |
| --- | --- |
| I | 13 14 23 24 |
| II | 13 14 23 25 46 |
| III | 13 14 25 26 |
| IV | 13 14 25 26 35 |
| V | 13 14 25 26 35 46 |
| VI | 13 14 25 36 46 |

Write $U_i$ for the outside points adjacent to $i$. Three observations suffice for the final five rows.

1. If $j,k$ are nonadjacent neighbors of $i$ among 1 through 6, then $U_i\subseteq U_j\cup U_k$ by claw exclusion.
2. All outside neighbors of $i$ are pairwise adjacent, since any two not on a common edge with $i$ would otherwise form a claw with 0. If $i$ has just one cross pair $ij$ labeled $a$, the remaining edge at $i$ has form $ipq$ with $p,q$ outside. Then $a$ must meet $p,q$ on **distinct** edges, since $p,q$ already lie together. Consequently $a$ cannot label any second cross pair.
3. If $13a,14b$ are edges then $a,b$ cannot both belong to $U_3\cap U_4$. Otherwise $0,a,b$ cover all edges at $1,3,4$, violating the three-point cover test.

**II.** Write $13a,14b,23c,25d,46e$. Applying observation 1 at 1 with $2,4$ forces $a=d$ or $a=e$, because $a$ is distinct from $b,c$. Observation 2 at 5 and 6 excludes both.

**III and IV.** Write $13a,14b,25c,26d$, and in IV add $35e$. Observation 1 at 1 with $2,3$ and $2,4$ gives $U_1\subseteq U_2\cup(U_3\cap U_4)$. In III, observation 2 at 3 and 4 makes $U_1$ disjoint from $U_2$, contrary to observation 3. In IV, observation 2 at 4 means $b$ cannot equal $c,d$ or $e$, although $b$ must be in $U_2\cup U_3$.

**V.** Write $13a,14b,25c,26d,35e,46f$. At 3 the pair $4,5$ forces $a=f$ or $a=c$. At 5 the pair $3,6$ forces $c=a$ or $c=f$. Thus $a=c$, and symmetrically $b=d$. Now $a$ has to be adjacent to $b,e$ by observation 2 at 1 and 3. If $b=e$, the three cross triples at that point leave no edge for adjacency with $a$. Otherwise the remaining edge at $a$ is $abe$, giving ten edges on at most eleven points.

**VI.** Write $13a,14b,25c,36d,46e$ and let the other edges through 2 and 5 be $2pq,5rs$. Observation 2 at 2 makes $c$ different from all four other labels. As in III and IV, $U_1\subseteq U_2\cup(U_3\cap U_4)$. By observation 3 at least one of $a,b$ is in $U_2$. Both cannot be, since $2ab,012,13a,14b,034$ would form $F_7$. Interchange 3 and 4 if necessary so that $a\in U_2$ and $b\notin U_2$. Hence $b=d$ and $a\ne e$ by observation 3. At 6 the pairs $3,5$ and $4,5$ give $U_6\subseteq U_5\cup(U_3\cap U_4)$, so $e\in U_5$. It is impossible for $b$ also to lie in $U_5$, by the same $F_7$ test at 6.

Now $a$ must be adjacent to $b,c$ by observation 2 at 1 and 2. Its known edges $13a,2pq$ allow neither adjacency, so $abc$ is an edge. Likewise $e$ must be adjacent to $b,c$ by observation 2 at 6 and 5, forcing $ebc$. This contradicts linearity.

## Row I by a four-point incompatibility argument

Write $13a,14b,23c,24d$. By observation 2 the adjacencies $ab,ac,bd,cd$ hold. Linearity permits only the coincidences $a=d$ or $b=c$. If both occur we have six edges on seven points, ignoring $056$. If only $a=d$ occurs the last edge at $a$ must be $abc$, giving seven edges on eight points. The other coincidence is symmetric. So all four labels are distinct.

Delete 0 through 4 with their seven incident edges. The set $`X=\{a,b,c,d\}`$ stays connected by the four adjacencies above. All points of $X$ and $`Y=\{5,6\}`$ have degree two in the remainder $R$. These are all the exterior contacts of the deleted edges, so there are no new isolates. The deleted edges are covered by $0,1,2$. If $R$ has $k$ components then

```math
s(R)<180-5A-7\cdot15+C(k-1)=10+5\eta+C(k-1).
```

Each component away from $X$ touches only $056$, so it cannot be light. Since $20(k-1)\le s(R)$ we have $k=1$. The transversal number must fall by exactly three, since otherwise the bound drops by at least 60. Every member of $X$ is incompatible in $R$ with every member of $Y$. Indeed a minimum transversal containing a label $z$ and a point of $Y$ hits $056$ and the edge $ijz$ with $i$ in $12$, $j$ in $34$. Adjoining the other point of $12$ and the other point of $34$ covers all remaining edges of $H$.

Every edge $g$ of $R$ is critical. Otherwise deleting it leaves either two or three light pieces, since $s(R)<10.01$ and we save 15 before the component adjustment. No isolate can occur. Each piece must contain a point of $X\cup Y$ since otherwise it meets only $g$ among the eight edges erased from $H$. The complete bipartite incompatibilities then give a forbidden pair in distinct pieces. With three pieces we can hit $g$ from the spare piece. With two, if either prescribed point lies on $g$ we are done as well. Otherwise take the piece containing two points of $g$. They are nonadjacent there, and the piece has slack below $10.01-15+C=1.26$. The two-edge test lets us take one of these two points together with its prescribed point. In all cases we obtain a minimum transversal of $R$ through the forbidden pair.

Some pair in $X$ against $Y$ must be nonadjacent in $R$. Otherwise the four remaining edges at 5 and 6 use only $X\cup Y$, giving eleven edges on eleven points in $H$. Delete such an incompatible nonadjacent pair from $R$. The transversal number falls by exactly one, since each point is available but the pair is not. The four removed edges have eight remaining incidences. With $j$ surviving components of which $h$ are not light, and $i$ isolates, criticality gives

```math
20h<10.01+60-2A-4\cdot15+C(j-1)-Ai,\qquad 2j-h+i\le8.
```

These force $h=i=0$ and $j=4$. Each piece then touches two different removed edges and every removed edge has two contacts. The resulting 2-regular bipartite graph has a perfect matching. Choosing minimum transversals through the matched contacts covers $R$ with one too few points, the last contradiction. No $R_3$ point exists.

## Charging the first two layers

Let $L_j$ denote the points at distance exactly $j$ from the set $L_0$ of points of degree below three, and put $k=|L_0|$. Every point lies in layers 0 through 3. Clearly $|L_1|\le4k$ and $|L_3|\le4|L_2|$. We improve the intermediate estimate to $|L_2|\le8k$.

For $x\in L_1$ charge the number of its neighbors in $L_2$ equally to its $r$ neighbors in $L_0$. Each receives at most $4/r$ since an edge to $L_0$ uses two of the six neighbors and its other point is in $L_0\cup L_1$. There is no leaf adjacent to a cubic point in $H$. Suppose $r=1$ with unique low neighbor $v$. In $H-x$, $v$ is a leaf. Its component has slack below 2.35. This holds by the first deletion count if connected. In a split, a replaceable side must contain $v$ because otherwise it has two compatible degree-two terminals on distinct edges. The remaining split with a private edge on both sides is impossible by the first-deletion argument on the side without $v$, since all its terminals have degree two.

Consequently on the other edge through $v$, every point that was cubic in $H$ must have lost an edge through $x$ by the leaf test. Each such point is in $L_1$ and uses one of the four remaining neighbor positions of $x$, by linearity. If $v$ has four cubic neighbors then each gives charge at most two, also true when $r\ge2$. If $v$ has three cubic neighbors, the two on the same edge give at most three each, while the third gives at most two since it has another low neighbor. With at most two cubic neighbors the crude bound of four per neighbor suffices. Thus every $v$ gets charge at most eight, proving the estimate.

In total $n\le(1+4+8+32)k=45k$. Write $d=n-m-2\ge0$ by sparsity. Then $k\le3(n-m)=3d+6$ by summing degree deficits. [Ouahchi's Theorem 1](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/main/paper.tex) gives

```math
s(H)\ge d+\tfrac14-\eta n \ge d+\tfrac14-\frac{45(3d+6)}{1080}=\tfrac78d\ge0.
```

This contradiction gives the claimed inequality. By the progression reduction in the radius-five proof, this yields the candidate Sidon fraction

```math
\boxed{\frac8{15}+\frac1{64800}} .
```

The [finite checker](check_radius_three.py) verifies the rooted cross graphs and the numerical margins for the cover test. All reductions above are by hand.

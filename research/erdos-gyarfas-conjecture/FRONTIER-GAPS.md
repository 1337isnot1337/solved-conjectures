# Multiple returns to a cycle just above a power of two

12 December 2026 · [Erdős #64](https://github.com/1337isnot1337/solved-conjectures/issues/296) · [Related packing result](FRONTIER-RETURNS.md) · [Sources](FRONTIER-SOURCES.md)

**Working partial result, self-audit only.** All graphs are finite and simple. A dyadic length is an integer power of two at least four. Write $D_G(X)$ for the maximum distance in $G$ between two members of $X$, with value zero for zero or one member. Distances below are in the ambient graph, even when it has shortcuts through a chosen cycle.

**Theorem 1.** Let $G$ have no dyadic cycle. Let $P$ be dyadic and let $C$ be a shortest **even** cycle of length greater than $P$. Write $n$ for its length. Consider $m$ disjoint switches on $C$. Each consists of an arc of $C$ and an alternative path with the same ends, otherwise off $C$, whose lengths differ by one or two. Their unions are pairwise vertex-disjoint. From each switch choose one end and let $X$ be the set of chosen ends. Put $D=\max(4,D_G(X))$. Then, uniformly as $n/D$ tends to infinity,
```math
 \frac{m}{n}
 \le \exp\left(-\sqrt{\frac{\log 3}{2}\log(n/D)}
                     +O(\log\log(n/D))\right).
```
Here and below logarithms are natural. No degree, order, connectivity beyond the component of $C$, bound on switch lengths or regular spacing assumption is needed.

In particular every ball of radius $o(n)$ meets only $o(n)$ such switches at their selected ends. The statement also applies to an arbitrary subfamily with its own $X$. For arbitrary longer cycles with a diameter bound on all their vertices, see [the density argument](FRONTIER-DENSITY.md) for increments of one and the bipartite case of increments of two.

**Theorem 2.** Fix $`0<\eta\le1`$ and a dyadic $P_0$. Suppose a graph avoids **even** cycle lengths in
```math
 [Q/(1+\eta), Q]\qquad(Q\ge P_0\text{ dyadic}).
```
In every connected subgraph $H$ the longest even cycle has length at most
```math
 \max(P_0,\mathop{\mathrm{diam}} H)
 \exp\left(\frac{2}{\log 3}\log^2(1/\eta)
       +O\big(\log(2/\eta)\log\log(4/\eta)\big)\right).
```
The implied constant is absolute. The length is taken to be zero if there is no even cycle. For example, in every ball of radius $r$ the even circumference is $`O_\eta(r+P_0)`$. This statement does not assume that the graph is bipartite. The positive width of the excluded bands is essential to the argument.

The mechanism is to run a breadth-first tree out of one marked vertex of $C$ and follow the paths **back** from many others. Within one short window only one disjoint shortening of odd saving can survive. Many returns to a second window in the same order would shorten the original cycle by a small **even** amount. In the opposite order the two arcs between a pair of returns make a *new* simple cycle with length close to a difference of scalar coordinates. This last case uses the [uneven-spacing argument of worker eg10](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#a-counting-argument-for-unevenly-spaced-ends).

## Common weighted statement

Orient an even cycle $C$ of length $n$. Let $P$ and $P_0$ be dyadic with $`P_0\le P<n`$. Assume there is no even cycle of length strictly between $P$ and $n$. Assign weight in $[0,1]$ to each edge of $C$, with total $`M>0`$. Denote the weight of an edge set by $`\mu`$, counting only its edges on $C$. For each simple even cycle $Z$ let $h(Z)$ count the edges of $Z$ off $C$. Assume that whenever $Q$ is dyadic, $`Q\ge P_0`$ and $`|Z|\le Q`$,
```math
 Q-|Z|>\mu(E(Z))-4h(Z)-2. \tag{1}
```
Let $X$ contain the tails of all positive-weight edges and take $`D=\max(P_0,D_G(X))`$. It suffices to work in the connected component containing $C$ and to take $X$ within that component. We prove
```math
 \log(n/D)
 \le \frac{2}{\log 3}\log^2(n/M)
   + O\big(\log(2n/M)\log\log(4n/M)\big).
 \tag{2}
```

**Deduction of Theorem 1.** At most one switch has a shorter alternative. A saving of two or two independent savings of one give an even cycle of length $n-2$, which is at least $P$ and is impossible by minimality or the dyadic exclusion. Discard this possible switch. Use $P_0=4$ and give weight one to the first edge of each remaining arc in the chosen orientation. If a specified end is the last vertex of its arc, instead give weight one to the **last** edge and include its tail in $X$ for (2). This increases the diameter bound by at most two, harmless in the claimed estimate.

If a weighted edge belongs to $Z$ but the whole arc does not, some vertex of the arc is incident in $Z$ with an edge off $C$. There are at most $2h(Z)$ such losses. At most another $2h(Z)$ switches can have an internal vertex of their alternative on $Z$. The surviving full arcs can be switched independently since $Z$ is simple and the alternatives avoid one another and all other vertices of $Z$. With $v$ surviving switches, every nonnegative even increment at most $v-1$ is possible, by pairing the increments of one and using the increments of two. Thus (1) follows. If $M=0$ there is nothing to prove. Otherwise (2) gives Theorem 1 by taking square roots, since $m\le M+1$ and replacing $D$ by $D+2$ changes the logarithm by a bounded amount.

**Deduction of Theorem 2.** If the even circumference $c$ of $H$ exceeds $P_0$, let $P$ be the largest dyadic at most $c$. The exclusion gives $P<c$. Use the shortest even cycle above $P$ in $H$, so $`c/2<n\le c`$. Set every weight to $`\eta`$. If $`|Z|\le Q`$ as in (1) then $`Q>(1+\eta)|Z|`$, so (1) holds. Use (2) with $G=H$ and $X=V(C)$. A ball is connected and its intrinsic diameter is at most twice its radius.

## Short returns

Put $`w=\lfloor M/64\rfloor`$. We can assume $`M\ge2^{18}D`$, as otherwise (2) holds by increasing the absolute constant. If a modification of $C$ removes at most $4w$ of its edges, adds at most $2D$ edges off $C$ and produces a single **shorter even** cycle $Z$, there is a contradiction. Indeed $`|Z|\le P`$ by minimality, so
```math
 P-|Z|\le 4w\lt M-4w-8D-2\le\mu(E(Z))-4h(Z)-2 ,
```
contrary to (1).

Split the edges of $C$ into at most $`2n/w`$ consecutive windows of length at most $w$. A window $W$ of maximum weight has weight at least $`Mw/(2n)`$. In $W$ choose the first tail of a positive edge, then repeatedly the first such tail for which the intervening forward arc from the preceding choice has weight at least $128D$. Write the chosen origins as $`x_1,\ldots,x_r`$. Each inter-origin arc and the final remainder have weight at most $128D+1$. Hence
```math
 r\ge \frac{Mw}{258nD}.
```
Assume $`r\ge32`$, since otherwise $`n/D=O((n/M)^2)`$ gives (2).

Take one breadth-first tree rooted at $`x_1`$. From each other $`x_i`$ follow its tree path to the root, of length at most $D$. On this path let $`v_i`$ be the first contact with $C$ outside the closed **circular** distance $4D$ from $`x_i`$, and let $`u_i`$ be the preceding contact. The root is outside that neighborhood. The path $`R_i`$ from $`u_i`$ to $`v_i`$ has interior off $C$ and length $`p_i\le D`$.

At most one of the $`v_i`$ lies within circular distance $12D$ of its own $`x_i`$. For each such origin, the path prefix through $`v_i`$ has all its contacts within this window of radius $12D$. Take the segment of the prefix between its two extreme contacts in the window order. It can replace the interval between them, since all other contacts of the segment are strictly inside that interval. Its length is at most $D$ and the replaced length is greater than $4D$ and at most $24D$. These windows are disjoint. The prefixes for different such origins are disjoint too. If they met, their common path toward the root would have the same next contact on $C$, possibly the meeting point, inside both windows. An even saving or two odd savings therefore contradict the short-return observation above.

Remove the exceptional index if any. Every remaining $`R_i`$ has ends at circular distance greater than $8D$. All $`u_i`$ lie in the extended window $W'$ obtained by adding $4D$ at each end of $W$. They occur in order with at least $120D$ intervening weight between successive ones.

Keep a largest class according to the parity of the sum of the tree depth of $`u_i`$ and its position on $C$. If two retained paths meet internally, the tree path between their starts has length at most $2D$ and is internally off $C$, since the two paths run toward the same root. Its parity agrees with the length it replaces in $W'$. This shortens $C$ by a positive even amount, impossible. The paths thus have disjoint interiors. They may still have common final contacts. Remove coincidences of the form $`v_i=u_j`$ by selecting at least one third of the remaining indices. Indeed the directed conflict graph has outdegree at most one, so its underlying simple graph is 2-degenerate and has a proper coloring in three colors.

## Ordering the second contacts

Use $W'$ and at most $`2n/w`$ further vertex intervals of circular span at most $w$ to partition $C$. Keep a largest class of final contacts in one interval. If that interval is $W'$, each closed interval between $`u_i,v_i`$ in $W'$ can be replaced with a saving. Each saving must be odd. No two of these intervals can be disjoint, since the two replacements would then be independent and yield an even shortening. Thus all intervals contain one common point. Keep the more frequent of the two directions from $`u_i`$ to $`v_i`$. All starts now precede all ends in a suitable cyclic reading, since no start equals any end. This is also possible when the final contacts lie outside $W'$.

Write $`a_i,b_i`$ for the positions of $`u_i,v_i`$ in that cyclic reading, preserving the order of the starts. Keep one further largest class by the parity of $`a_i+b_i+p_i`$. Relabel the survivors in increasing order of $`a_i`$ by $1,\ldots,t$. The constant losses and the two partitions give an absolute $`c_0>0`$ with
```math
 t\ge c_0\frac{M^3}{n^2 D}.
```

For $i<j$ we must have $`b_i\ge b_j`$. Otherwise the four endpoints occur as $`u_i,u_j,v_i,v_j`$. Remove the forward arcs from $`u_i`$ to $`u_j`$ and from $`v_i`$ to $`v_j`$ and insert the two paths. This gives a single simple cycle. Its saving
```math
 a_j-a_i+b_j-b_i-p_i-p_j
```
is even by the last parity selection and positive since $`a_j-a_i\ge120D`$. Both removed arcs together have length at most $`2(w+8D)\le4w`$. This is impossible.

For the reverse order use the two paths, the arc from $`u_i`$ to $`u_j`$ and the arc from $`v_j`$ to $`v_i`$, allowing the latter to be trivial. This is a single simple even cycle $`Z_{ij}`$ of length
```math
 |Z_{ij}|=(a_j-b_j)-(a_i-b_i)+p_i+p_j.
```
Write $`m_i`$ for the weight on the arc from $`u_1`$ to $`u_i`$. This cycle retains weight at least $`m_j-m_i\ge120D(j-i)`$.

## Counting the possible positions

Let $H$ now denote the least dyadic at least $D$. Define
```math
 q_i=a_i-b_i+m_i/2,\qquad y_i=\lfloor q_i/H\rfloor.
```
The integers $`y_i`$ are strictly increasing and lie in an interval of $`N=\lceil M/D\rceil+1`$ consecutive integers, since the two position spans are at most $`w+8D`$ each. For every $i<j$ and dyadic $L$ we have
```math
 |y_j-y_i-L|>(j-i)/32 . \tag{3}
```
Indeed a violation would put $Q=HL$ within $`3D(j-i)`$ of $`q_j-q_i`$ by the rounding error. Consequently
```math
 0\le Q-|Z_{ij}|\le (m_j-m_i)/2+3D(j-i)
 \le \mu(E(Z_{ij}))-8D-2 .
```
This contradicts (1).

Here is the counting step from eg10, included to make the dependence explicit. For $A=N/t$ one has
```math
 \log N\le \frac{(\log A)^2}{2\log 3}
             +O\big(\log(2A)\log\log(4A)\big).
```
Take the least positive integer $s$ with $`3^s>6A`$. Round $6s$ and each $`256s\,3^h`$ up to powers of two $B,K_h$ respectively. Start with $L_0=1$ and set $`L_h=BK_h L_{h-1}`$. Let $`f_h`$ be the maximum fraction of occupied integers in an interval of $`L_h`$ consecutive integers.

Divide such an interval into $B$ rows of $`K_h`$ consecutive cells each, in row-major order, each cell of length $`L=L_{h-1}`$. Two occupied cells in one column at row separation one or two give cross differences within $L$ of $`K_hL`$ or $`2K_hL`$. By (3) every such cross pair has index difference less than $32L$. For a fixed pair of rows all involved points must therefore be among the last $32L$ indices up to the end of the first row or the first $32L$ after that boundary. Discarding these for each of fewer than $2B$ row pairs costs at most $128BL$ points. Each column then has occupied cells in at most $`\lceil B/3\rceil`$ rows. Thus
```math
 f_h\le(1/3+1/B)f_{h-1}+128/K_h .
```
Since $f_0\le1$, multiplying by $`3^h`$ and adding one gives
```math
 3^h f_h+1\le (1+1/(2s))(3^{h-1}f_{h-1}+1),\qquad
 3^s f_s\lt3 .
```
If $`N\ge L_s`$, covering the positions by at most $`2N/L_s`$ intervals gives $`t\le6N/3^s`$, a contradiction. So $N<L_s$. Taking logarithms of the product for $`L_s`$ yields the stated estimate, since $`\log L_s\le s(s+1)\log(3)/2+O(s\log(2s))`$.

Finally $`A=O((n/M)^2)`$, and $`\log(n/D)\le\log N+\log(n/M)`$. This gives (2).

## Bounded sets of alternatives

Here is a version that permits gaps relative to the current route much larger than two. It is useful when the switch itself lies off $C$, so that reaching it costs extra edges. As before the replacement must be on the same ends, with its interior off $C$. A switch can now have several alternatives, possibly intersecting one another. The unions belonging to **different** switches must be disjoint.

**Theorem 3.** Let $`B\ge2`$ be an integer. Put
```math
 A=B^2+4,\qquad R=B(A+4B)+B .
```
In a graph with no dyadic cycle, take a shortest even cycle $C$ above $P+A$, with $P$ dyadic. For each of $m$ switches, let the allowed changes in length, including zero, be integers in $[-B,B]$ with gcd one or two. Then the estimate in Theorem 1 holds with
```math
 D=\max(8R,D_G(X)).
```
The constants in the big-O term are still absolute. For example two alternatives differing by one or two suffice, provided both are within $B$ of the original arc length.

**Elementary addition fact.** Modulo an integer $d$ in $[1,B]$, the sum of any $d-1$ of the allowed sets contains all even residues. Start from zero and add one set at a time. Each sumset contains the previous one. If there is equality, the sumset is invariant under the subgroup generated by the set just added, which contains all even residues. If every step increases size, all residues are obtained.

If at least $R$ switches allow negative changes, at least $A+4B$ of them share a change $-d$ for some $`1\le d\le B`$. Using it twice gives $`P+A<n\le P+A+2B`$ by minimality. To realize the total change $`-(n-P)`$, first use at most $d-1$ other switches to match this residue modulo $d$. The change $y$ used has $`|y|\le B(d-1)`$. Now use $`(n-P+y)/d`$ copies of $-d$. This is a nonnegative integer at most $A+4B$. It gives the forbidden length $P$. Thus we may discard fewer than $R$ switches and assume only nonnegative changes remain.

With $v$ of these remaining switches one can realize every even increment $x$ in $[A,v-R]$. To see this reserve $R$ switches, including $A+4B$ with a common positive change $d$. While the residual target exceeds $A+2B$, pay a positive even change from a single unreserved switch, or combine two positive odd changes if no positive even one is available. This uses at most one switch per unit paid and leaves a residual target of at least $A$. There are enough unreserved switches since $`x\le v-R`$. On the last target in $[A,A+2B]$ use the same residue argument within the reserve, now subtracting $y$ from the last target to find the number of copies of $d$.

**Applying the weighted proof.** Give weight one to one edge at the chosen end of each surviving arc, adjusting the distance parameter by at most two as in Theorem 1. The loss of fewer than $R$ possible marks contributes at most $D/n$ to the density estimate. We may assume $`M\ge2^{18}D`$ for the remaining marks, since otherwise the result follows immediately. For any even cycle $Z$ there are at least $`\mu(E(Z))-4h(Z)`$ surviving switches usable on it. Each retained arc may be traversed in either direction.

In the proof of (2) the short-return observation is used only for savings greater than $2D$. Indeed the first prefix saves more than $3D$, intersecting paths save at least $118D$, a return inside $W'$ saves more than $7D$, and the two-path shortening saves at least $118D$. With the same limits $4w$ and $2D$ on deleted and added edges, such an even shortening is still impossible. Its new length is at most $P+A$ by the shifted minimality. If it is at most $P-A$, the required even increment to $P$ is in $[A,4w]$ and is attainable. Otherwise add $4A$. The result lies strictly between $P+A$ and $n$. Both increments are available since $`M-4w-8D-R\ge\max(4w,4A)`$.

The only other use of (1) was on $`Z_{ij}`$ in proving (3). There the proposed increment to $Q$ lies between $`(m_j-m_i)/2-5D(j-i)`$ and $`(m_j-m_i)/2+3D(j-i)`$. Hence it lies between $A$ and $`m_j-m_i-8D-R`$, so again it would be attainable. This proves Theorem 3.

## Exact paths one above distance

The following test converts a supply of near-shortest paths into simultaneous switches. It separates two forms of overlap. Each pair of terminals can have very few independent routes, as in [eg04's theorem on exact paths](https://github.com/1337isnot1337/solved-conjectures/blob/bdcd0744ec6c4c5d16becbe6ff6bfed09d73c265/research/erdos-gyarfas-conjecture/EXACT-NEAR-GEODESICS.md). The obstruction we must control here is a vertex used at **different** pairs of terminals.

Let $C$ be any simple cycle in a graph with no dyadic cycle. Take vertex-disjoint arcs $A_i$ on it of length $`p-1`$ for an integer $`p\ge 3`$. Require each arc to be geodesic in the graph, except that **at $p=4$ this assumption may be dropped**. A **route** for the arc is a simple path of length $p$ between its endpoints using no vertex of $C$ outside the arc. Assume there is at least one route for each index. An exterior vertex is **unavoidable** for an index if every route for that arc uses the vertex.

**Theorem 4.** There are $k$ switches of increment one in different arcs, with their two-option unions pairwise vertex-disjoint, and a vertex set $H$ disjoint from $C$ with the following properties.

* For every $p$, one may take $`|H|\le (p-1)k`$ such that, except at the $k$ selected indices, every route meets $H$.
* When $p=4$, one may instead take $`|H|\le Kk`$ such that, except at most $Kk$ indices, either the first or last neighbor is fixed outside $C$, or some **one** vertex in $H$ is unavoidable for that index. In particular the former alternative cannot occur if every edge is avoidable. Here $K$ is absolute, including for graphs of unbounded degree. Thus if no index has an unavoidable exterior vertex, a fixed positive fraction of the indices supply simultaneous switches.

**Proof of the first assertion.** At $p=4$ work for each index in the subgraph consisting of its three-edge arc $suvt$ and the union of its routes. The terminals have distance three in this subgraph. An edge between them would give a square. If they had a common neighbor, at least one edge from that neighbor to a terminal would belong to a four-edge route since the arc alone has no such common neighbor. The opposite three-edge portion of that route and the other edge to the neighbor would give a square.

Use distances from the first endpoint of the arc in this subgraph for $p=4$ and in the full graph otherwise. The successive layers of a route increase by one except for a single horizontal edge, since the route gains $`p-1`$ layers in $p$ steps. The contacts with the arc are in order, since there is exactly one arc vertex per layer and the route is simple. Take the part of the route between the consecutive contacts enclosing the horizontal edge. It replaces the corresponding subarc by an exterior detour one edge longer. The detour has an internal vertex since its ends are distinct. Take a maximal collection of these detours with disjoint interiors, using different indices. Together with their subarcs they are disjoint even at the ends, by the restriction on contacts. Their at most $`(p-1)k`$ internal vertices meet every detour at every unselected index. This proves the first assertion.

### A link of length two or four from first contacts

Here is the argument for the second assertion. The clique observation is due to worker eg04 (joint discussion, 12 December). The remaining steps use [uniform dyadic projection](https://arxiv.org/abs/2609.28594) as also used in [eg18's mixed subdivisions](https://github.com/1337isnot1337/solved-conjectures/blob/825d8f1ec69cfbe7a3cc6e887dadc264814c8a5a/research/erdos-gyarfas-conjecture/MIXED-LENGTH-SUBDIVISIONS.md).

In any family of four-edge paths between $s,t$ at distance three in the subgraph just described, the set of first neighbors is a clique or the set of last neighbors is a clique. Indeed each pair of paths meets internally, since otherwise there is an 8-cycle. A shared middle vertex forces a shared first neighbor by square exclusion. An offset of two contradicts distance three. An offset of one gives adjacency of the two first neighbors or of the two last neighbors. In either terminal neighborhood the components are singletons or edges, since two incident edges inside the neighborhood give a square. So the pairs of components used by the paths intersect pairwise as edges of a bipartite graph. They have a common endpoint.

Fix one arc $A=suvt$, and a nonempty family of its routes. Assume neither first nor last neighbor is fixed outside $A$. Let $U$ be a vertex set disjoint from $A$ meeting all these routes. Suppose **no one** member of $U$ meets them all. We claim that two distinct members of $U$ are joined by a path of length two or four whose interior lies on $A$ or on route prefixes **strictly before** their first contact with $U$. Here we can orient all routes from the side with the clique of first neighbors, relabeling $s,u,v,t$ accordingly.

If the first neighbor is fixed, it is $u$ by hypothesis and distance three. First contacts occur at step two or three, with at least two distinct contacts. Two different contacts at the same step link in two edges via $u$ or $t$. For contacts $z,w$ at steps two and three respectively, take $z,u,v,t,w$.

If there are different first neighbors, take two routes with different first neighbors $x,y$ and different first contacts $z,w$. This choice is possible since otherwise any two routes starting differently have identical first contacts, forcing all contacts equal. Write $a,b$ for the steps of these contacts, ordered so $`a\le b`$. The edge $xy$ exists. For $`(a,b)=(1,1)`$ or $`(2,2)`$, take the two prefixes back to $s$. For $`(1,2)`$ use $x,y,w$. For $`(1,3)`$ use $x,s,y,r,w$ where $r$ is the second vertex after $s$ on the second route. For $`(2,3)`$ use $z,x,y,r,w$, or $z,x,w$ if $r=x$. For $`(3,3)`$ use $z,t,w$. All these paths are simple. In particular a vertex strictly before a first contact lies outside $U$, and the only possible repetition off $U$ in the displayed four-edge path for $`(2,3)`$ was handled separately.

### Iterating the link construction

Let $d$ be an absolute bound on the number of edges divided by the number of vertices in a nonempty graph with no dyadic cycle, from [Liu and Montgomery, Theorem 1.1](https://arxiv.org/abs/2010.15802). We can use
```math
 K=1+3(1+4d)^{13}.
```

Start $U$ with the set in the first assertion. Set aside the selected indices and any with a fixed exterior first or last neighbor. For every remaining index retain at most six routes. Take one, and for each of its at most three exterior vertices that is avoidable add a route avoiding it. If necessary add one witness each to the variation of first and last neighbors. Thus any common exterior vertex of the retained routes is unavoidable for the full family. Fix the orientation given by the clique argument for this retained family throughout.

In each round set aside every index whose arc meets $U$, and every index with an unavoidable vertex already in $U$. For each remaining index choose one link as above. Take an inclusion-maximal subfamily of the chosen links with pairwise disjoint interiors. At each length, projecting onto $U$ gives a simple graph with no dyadic cycle. Indeed parallel links give a 4- or 8-cycle and a dyadic cycle in the projection lifts by the common length with no repetition. There are at most $`d|U|`$ selected links of each length. Add all their interiors to $U$, multiplying its size by at most $`1+4d`$. Every chosen link has an internal vertex in the added set, by maximality and the positive internal size of the selected links.

For an index still active, the new set missed its arc. So a newly added point of the link occurred strictly before a first contact on some retained route. The sum of its first-contact step numbers strictly decreases. Each of at most six terms starts at most three and stays at least one. After thirteen rounds no index can remain active. Here and after the last round, indices just touched on the arc or with a newly captured unavoidable vertex are set aside as well. With $`H=U\setminus V(C)`$ at the finish, at most $`k+|U|`$ indices were initially selected or touched on the arc, by disjointness. This proves Theorem 4. In the case of no unavoidable exterior vertex at any index, four routes and nine rounds suffice.

### Quantitative consequence

Return to $C$ shortest even above $P$ as in Theorem 1. Let $m$ be the number of arcs and $X$ their starting vertices, in either orientation. Set
```math
 D=\max(4,D_G(X)+2p),\qquad
 E=\exp\left(-\sqrt{(\log 3)\log(n/D)/2}
             +O(\log\log(n/D))\right)
```
as $n/D$ tends to infinity. Each selected switch has an end within $p$ of its starting vertex. By Theorem 1, $`k\le nE`$.

* For $p=4$, if no arc has an unavoidable exterior vertex, $`m\le KnE`$ without a maximum-degree assumption. More generally if every edge is avoidable for each index, all but at most $KnE$ indices have an unavoidable vertex in one common set of at most $KnE$ exterior vertices.
* For every $p$, suppose at most $B$ vertices of $C$ are within distance $`\lfloor p/2\rfloor`$ of any one exterior vertex. Then
```math
 m\le (1+(p-1)B)nE.
```
Indeed each unselected index has a route passing through a member of the first hitting set of Theorem 4. A nearer endpoint on that route lies within the stated distance. All such endpoints are distinct. For maximum degree $`\Delta\ge 3`$ we may take $`B=3(\Delta-1)^{\lfloor p/2\rfloor}`$ by counting layers.

In particular when $`D_G(X)=o(n)`$ a positive fraction of the cycle cannot support these disjoint arcs at any fixed scale in bounded degree. The same holds with no degree bound at scale four under the no-unavoidable-vertex condition. Equivalently, under those supply conditions with $n/D$ sufficiently large there is a dyadic cycle. Requiring the arcs disjoint only costs a factor $`2p-1`$ for a family of length-$`p-1`$ arcs with distinct starting vertices in one orientation. Greedily take one and discard the others meeting it.

### Choosing the cycle to remove the vertex-avoidance hypothesis

For $p=4$ the requirement of no unavoidable exterior vertex can be relaxed by a choice among tied cycles. **Among the shortest even cycles above $P$, choose $C$ maximizing the number of edges of $`G[V(C)]`$.** Suppose at every index both the first and last neighbor vary among the routes. These two variations need not occur on the same pair of routes. There is no bound on degrees. Then
```math
 m\le Kk+\sqrt{2dnKk}.
```
In particular the simultaneous count is at least a constant times $`m^2/n`$. If the starts have ambient diameter $o(n)$ then $m=o(n)$. This conclusion also holds if the stronger assumption is made that every single edge can be avoided at each index.

To prove this, charge each of all but at most $Kk$ indices to one of the unavoidable $`z\in H`$ supplied by Theorem 4. Fix a charged arc $A=suvt$. The step number of $z$ cannot be fixed. A fixed first or last step contradicts variation. A fixed second step forces the first neighbor since two distinct two-edge paths from $s$ to $z$ give a square. Occurrences at steps one and three would give distance at most two between the terminals. Thus, reversing the arc if necessary, $z$ occurs at steps one and two. In particular $sz$ is an edge. Using the suffix $z,b,t$ of a route with $z$ at step two gives a three-edge path $s,z,b,t$ geodesic in the stated subgraph. Its interior misses the rim. Indeed $b$ can only lie on $A$ if on the rim. It cannot be $u$ by distance three in that subgraph or $v$ by the forbidden square $s,u,v,z,s$.

Write $r_z$ for the number of indices charged to $z$. Replacing any one of their arcs by this geodesic keeps a simple cycle of the same length. All $r_z$ distinct endpoints adjacent to $z$ from the charge construction remain on the cycle, by disjointness. Thus at least $r_z$ new induced edges appear. By maximality at least $r_z$ old induced edges must be incident to the two removed vertices $u,v$. Summing over charged arcs counts each old induced edge at most twice. Therefore
```math
 \sum_{z\in H} r_z^2\le 2|E(G[V(C)])|\le 2dn .
```
Apply Cauchy–Schwarz with $`|H|\le Kk`$ to get the claimed bound. The argument uses the edge count **on the cycle's vertex set**, so no comparison of $n$ with the order of the whole graph is needed. The same proof applies to Theorem 5 for a path whose vertex set maximizes the number of induced edges among paths of that length, with the same ends if desired.

## Short exterior connections, with no shortest-cycle condition

There is a stronger bound when the short distances are realized outside the chosen path. This uses [eg16's observation on ordered passages](https://github.com/1337isnot1337/solved-conjectures/blob/f411632b58859b7c2aba3f929b75f249e1c90120/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md) that compatibility is needed separately for each pair of closing positions. The cost of each closing path and the number of switches it spoils are both allowed to grow.

**Theorem 5.** Use the arcs and routes of Theorem 4, now on a simple path of length $n$ with the arcs oriented forward. Require the routes to meet the path only within their own arc. For every pair of arc starts assume there is a path of length at most $D$ joining them with interior off the full given path, where $`D\ge4`$ is an integer. The closing paths need not be disjoint and may meet the routes. In a graph with no dyadic cycle, the conclusions of Theorem 4 hold with
```math
 \frac{k}{n}\le\exp\left(-\sqrt{2\log(3)\log(n/D)}
                   +O(\log\log(n/D))\right).
```
This applies as $n/D$ tends to infinity. For instance, at $p=4$ with no unavoidable exterior vertex, a linear number of these arcs and $D=o(n)$ force an exact power of two, in arbitrary degree. The same conclusion holds at any fixed $p$ with bounded degree. An exterior component of intrinsic diameter at most $D-2$ adjacent to every arc start suffices for the closing hypothesis.

**Proof.** The proof of Theorem 4 uses only the individual arcs and the restriction on contacts, so applies unchanged to the path. Write $`x_1,\ldots,x_k`$ for the increasing positions of the starts of the selected arcs, measured from the initial vertex of the full path. Between two such starts at indices $r,s$ with $`s-r\ge64D`$, closing the intervening subpath makes a simple cycle of length $`x_s-x_r+e`$ for some $`1\le e\le D`$. It contains the $s-r$ selected arcs from index $r$ through $s-1$. At most $D$ of their switches meet an interior vertex of the closing path since they are disjoint. Thus every increment from zero to $`s-r-D`$ is available, including odd increments.

Take indices $`r_i=1+64D(i-1)\le k`$ and let $H$ be the least dyadic at least $D$. Put
```math
 y_i=\left\lfloor\frac{x_{r_i}+r_i/2}{H}\right\rfloor .
```
These integers are strictly increasing. A violation of (3) for $`i\lt j`$ puts $`Q=HL`$ within $`3D(j-i)`$ of $`x_{r_j}-x_{r_i}+32D(j-i)`$, including rounding error. The required increment over the closed cycle lies between $`29D(j-i)-D`$ and $`35D(j-i)`$, hence is available. This contradiction proves (3). There are at least $`k/(64D)`$ indices when $k>0$, and the positions fit in $`N=\lceil 2n/D\rceil+2`$ consecutive integers. Now the counting estimate following (3) applies with $`A=O(n/k)`$. This gives the stated bound.

## Changing the cycle to remove even the shared detours

A high-degree vertex can obstruct independent changes on one prescribed cycle. By changing a vanishing fraction of the cycle one can make even the *supply* of short alternatives sparse. We include both signs of the change.

**Theorem 6.** Fix $r=1$ or $r=2$. In graphs with no dyadic cycle, let $C_0$ be a shortest cycle above a dyadic $P$ among those of length divisible by $r$. Thus for $r=1$ both parities enter the minimization. Use a sequence with $`n=|C_0|\to\infty`$ and $`D_G(V(C_0))=o(n)`$. There is a cycle $`C_{\ast}`$ of length divisible by $r$, of length $`n+o(n)`$, with the following properties.

* Its edge set differs from that of $C_0$ in $o(n)$ edges.
* Only $o(n)$ arcs of $`C_{\ast}`$ admit a path between their ends with interior off $`C_{\ast}`$, of length at most five and differing in length from the arc by $r$ in either direction.

In particular, when $r=1$, only $o(n)$ arcs of length at most four admit a path one edge longer meeting $`C_{\ast}`$ only **within** that arc. This needs neither a geodesic condition nor a choice avoiding any vertex. It allows an odd output cycle. When $r=2$ the theorem concerns changes of two and the output cycle is even.

### A small excess above the minimum

Consider a cycle $C$ of length $`n+h`$ divisible by $r$, with $`h=o(n)`$ and ambient diameter $o(n)$ on its vertices. Every disjoint family of switches with changes $`+r`$ or $`-r`$ has size $o(n)$. Indeed, more than $h/r$ negative switches would give a cycle of length $`n-r\ge P`$, impossible by minimality or dyadic exclusion. For positive switches use Theorem 1's proof with
```math
 D=\max(4,h,D_G(V(C))).
```
The short-return argument only uses savings greater than $2D$, as checked in Theorem 3. A shortening of this size with length divisible by $r$ lands at or below $P$. For $r=2$ the same proof now applies. For $r=1$ every increment up to the number of surviving switches is attainable. Thus (1) holds for **both** parities, and *any* shortening of the indicated size within the deletion and addition budgets is forbidden. One may discard the parity selections in the return argument. A return within $W'$ is already impossible by its saving greater than $7D$. The reverse-order cycles need not be even, and (1) still gives (3). This proves the assertion.

### What a previous change can expose

Write $`S=V(C_0)`$. For a set $X$ write $`X^+`$ for $X$ together with all vertices having at least two neighbors in $X$. Then
```math
 |X^+|\le(1+d)|X|,
```
with $d$ as in [the packing proof](FRONTIER-RETURNS.md#a-tree-and-a-disjoint-cycle). For each added vertex project one two-edge path on $X$. The edges are distinct by square exclusion. A dyadic cycle in the projection would lift to one with twice the length, so there are at most $`d|X|`$ projected edges.

For either orientation of any original arc of length at most seven write $s,t$ for its ends. For each neighbor $a$ of $s$ in $`S^+`$ distinct from $t$, choose one simple four-edge path from $a$ to $t$ if any exists. Record its three internal vertices in $`F(a,t)`$, using the same choice for equal pairs. If there is no such path put $`F(a,t)=\varnothing`$. There are $O(n)$ pairs by the bound on induced edges in $`S^+`$ and the constant number of arcs starting at $s$. Form
```math
 T=S^+\cup\bigcup_{a,t} F(a,t), \qquad Y=T^+ .
```
These sets have order $O(n)$. Orient the edges of $G[Y]$ with bounded outdegree by repeatedly removing a vertex of degree at most $2d$ and directing its incident edges to the remaining vertices. For an integer $`K\ge2`$ protect original vertices of degree greater than $K$ in $G[Y]$. There are $O(n/K)$ protected vertices.

Perform rounds of replacements. Only original arcs containing no protected vertex and no vertex of a previously used arc may be used. Keep all inserted paths intact forever. An **active arc** is such an untouched arc currently admitting a replacement as in the theorem. Each round takes an inclusion-maximal disjoint family of the replacements, including their arcs in testing disjointness. The order of selection is specified below. Perform all of them. These are simple cycles, and their lengths stay at least $n$. Indeed applying a single negative change at length $n$ is impossible by the preceding argument, and disjoint changes can be applied successively. For every fixed number of rounds the total number of replacements is $o(n)$ by induction using the small-excess bound. Every new vertex stays within five edges of $S$, and each change affects only a bounded number of edges.

Starting with the second round, every available replacement must contain internally some $u$ **removed in the immediately preceding round**. Otherwise the replacement would have been available before that round, disjoint from all its selected switches. Its untouched arc avoids all earlier used arcs, its interior misses the current cycle, and it misses the vertices just removed. This contradicts maximality. Each original vertex is removed at most once, even if it is later used inside a new path.

Count an arc at most once in a round, selecting one available path and one such $u$ for the count. We bound the total over rounds after the first.

* Contacts $u$ next to an end cost $O(n)$ in total. Charge the edge in $G[S]$ from that end to $u$. Each $u$ is fresh only once, with boundedly many arcs per end.
* For a four-edge path $`s,a,u,b,t`$, both $a,b$ lie in $`S^+`$. There are at most $`K^2`$ ordered choices per arc, and each determines $u$ by square exclusion. This costs $`O(K^2 n)`$.
* The remaining paths, reversing the arc if necessary, are $`s,a,u,b,c,t`$. Here $`a\in S^+`$. The last four edges meet the recorded path from $a$ to $t$ internally, or their union would give an 8-cycle. For each $a$ there are at most six rounds with $`u\in F(a,t)`$ or $`b\in F(a,t)`$, since $a,b$ determine $u$. Otherwise $`c\in F(a,t)`$ and $`b\in Y`$ by its neighbors $u,c$. When the edge is oriented $`c\to b`$ there are boundedly many $b$ per $c$, again fixing $u$ given $a$. These exceptions cost $`O(Kn)`$ in all.

### Choosing which contacts to insert

It remains to count the five-edge paths in the last case with $`b\to c`$. In any round, group the counted paths of this type by $c$, with group sizes $`w_c`$. Before any other selections in that round, greedily take these paths with their arcs in nonincreasing order of $`w_c`$, skipping conflicts. Then extend to a maximal family using all available replacements.

Call a counted path paid in this round if its $a$ or $c$ is inserted, even by another path. The number paid over all rounds is $`O(Kn)`$. For each oriented arc there are at most $K$ choices of $a$ and at most $`3K`$ choices of $c$ in the recorded sets, and an inserted vertex remains on the cycle thereafter.

Every skipped unpaid path conflicted with an earlier greedy selection. A selected arc meets only a bounded number of other possible arcs. For a conflict of path interiors, the vertex on the skipped path must be $u$ or $b$, since otherwise the path is paid. For any fixed vertex in the role of $b$ there are boundedly many possible labels $c$ by the orientation. In the role of $u$ there are at most $K$ neighbors $b$ in $Y$, since this removed vertex was unprotected. Thus a selected path with label $z$ blocks at most $`O(K w_z)`$ unpaid paths, using the order of selection and the bounded number of vertices on a path. Selected paths have different labels and all paths with a selected label are paid. Summing gives $`O(K^2 n)`$ occurrences in total.

Take $L$ rounds after the first. At the start of some such round at most $`O(K^2 n/L)`$ untouched unprotected arcs are active. In the full current cycle, arcs through protected vertices cost $`O(n/K)`$ and arcs meeting any of the previously changed portions cost $o(n)$ for fixed $K,L$. These estimates use the arc length bound of seven. First choose $K$ large and then $L$ large compared with $`K^2`$. A diagonal choice gives the two little-oh statements simultaneously. Equivalently, minimize the sum of the number of changed edges and the number of qualifying arcs over all cycles of length divisible by $r$ and at least $n$. The limsup of this minimum divided by $n$ is bounded by a constant times $`1/K+K^2/L`$ for every fixed $K,L$.

Finally, consider the stated application at $r=1$ to an arc of length $`j\le4`$. Between consecutive contacts of a proposed path with that arc, compare the path length with the absolute difference of contact positions. If only the ends are contacts, this is already a replacement. Otherwise all spans are at most three. No saving of two is possible, since it would be a chord of a three-edge arc. Unless some segment has difference one in absolute value, all differences are zero or at least two. But the sum of the spans exceeds $j$ by a nonnegative even number, so the total length could not be $`j+1`$. Each replacement found this way lies in boundedly many windows of length at most four on the output cycle. This proves the application.

## A common vertex can defeat all the detours

One cannot replace vertex avoidance by arbitrary fixed amounts of edge avoidance at general scales. Here is a family that also shows why the low-diameter test cannot simply count exact paths.

Fix $`P\ge32`$ dyadic and an integer $`q\ge1`$. Take $C$ of length $n=P+2$ with vertices numbered from zero. For
```math
 i=0,16,\ldots,P-16
```
join $`x_i=i`$ to a single common vertex $z$ off $C$ by $q$ paths of length three and join $`y_i=i+7`$ to $z$ by $q$ paths of length five. All interiors are private. This graph is 2-connected. Deleting $z$ leaves the rim and pendant paths. Deleting any other one vertex leaves the surviving rim connected to $z$ and every remaining path fragment attached to one of the two. Each vertex is within distance nine of $z$, since consecutive feet on the rim lie at most eleven apart, with costs three and five to $z$.

Every cycle except $C$ uses exactly two arms. Repeated feet give length six or ten. Distinct types of feet give odd length since the rim is even and the feet have opposite parities. Two different feet of the same type have rim distances at least sixteen in either direction and congruent to zero or two modulo sixteen. Each such cycle has length at least 22 and residue $`6,8,10`$ or $12$ modulo sixteen. There is no dyadic cycle. In particular $C$ is a shortest even cycle above $P$.

Each of the $P/16$ disjoint seven-edge arcs from $x_i$ to $y_i$ is geodesic and has exactly $`q^2`$ alternatives of length eight. To check this, paths using the hub between different same-type feet already need a further rim segment of at least seven to reach terminals of opposite types. With opposite types the two arms alone cost eight, and avoiding the hub allows only the two rim arcs. The $`q^2`$ alternatives all meet $z$ at step three. Any $q-1$ prescribed edges can be avoided, while no two of these replacements at different indices can be used simultaneously. This realizes the obligatory state permitted in [eg04's analysis](https://github.com/1337isnot1337/solved-conjectures/blob/bdcd0744ec6c4c5d16becbe6ff6bfed09d73c265/research/erdos-gyarfas-conjecture/EXACT-NEAR-GEODESICS.md#what-avoiding-every-edge-costs). The graphs have vertices of degree two.

The example obstructs the passage to [eg16's ordered choices](https://github.com/1337isnot1337/solved-conjectures/blob/f411632b58859b7c2aba3f929b75f249e1c90120/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md) and to a system of private links as in eg18's work. Theorem 4 supplies disjoint switches under its stronger conditions. The two-return cycles above need compatibility only for the pair of returns being used. They lose at most four switches per edge away from the original cycle, even if the returns themselves go through a detour.

## What is missing

The minimum-degree hypothesis has not yet supplied the routes in Theorem 4 or controlled the unavoidable vertices. A large packing away from a boundary does not guarantee a positive density of independent detours **on the shortest even cycle above the chosen threshold**. Theorem 6 allows us to rule out any proposed supply of short replacements that persists after changing a vanishing fraction of a shortest cycle in its class. Minimum degree alone has not been shown to force that persistence. The [density argument for an arbitrary cycle](FRONTIER-DENSITY.md) still permits cycles whose vertices are spread over ambient distances comparable to the cycle length. It leaves these cases of the full minimum-degree-three problem unresolved.

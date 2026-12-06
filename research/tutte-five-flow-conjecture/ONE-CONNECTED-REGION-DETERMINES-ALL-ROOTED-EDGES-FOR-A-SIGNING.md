# One connected region determines all rooted edges for a signing

Let $`K`$ be a connected simple cubic graph, fix a vertex $`s`$, and choose signs $`\chi_v\in\{-1,1\}`$ of sum zero with $`\chi_s=1`$. Subdivide a marked edge $`e`$ at $`c`$ and attach a port there. Prescribe three outward units at $`s`$ and three units outward on the port. At each original vertex other than $`s`$, the four nonzero residues modulo five have odd representatives $`-3,-1,1,3`$, and their outward sum must be $`5\chi_v`$. The sign at the removed source is a convention. Every modular solution supplies such a bisection, since the full sum at the subdivision, including its port, is five. Indeed its two ordinary arms have even sum congruent to two modulo five in the interval from minus six to six, hence sum two.

For these fixed signs, either all marks fail or there is one connected set $`W\subseteq V(K)\setminus\{s\}`$ such that **a nonincident mark succeeds exactly when both its endpoints belong to $`W`$**. An incident mark succeeds exactly when its other endpoint belongs to $`W`$. One bipartite matching and one directed reachability search determine this set for all marks at once. The statement applies also to signs that have equality in the ordinary balanced-valuation cuts. Taking the union of the resulting edge sets over *all* bisections gives the exact positive support of the [rooted five-flow test](A-ROOTED-DIPOLE-OBSTRUCTION-DESCENDS-THROUGH-TWO-AND-THREE-EDGE-CUTS.md).

## Cuts on the original graph

Put $`L=K-s`$. For $`X\subseteq V(L)`$, let $`j(X)`$ count the edges from $`s`$ to $`X`$, and let $`\chi(X)`$ denote the sign sum. Define

```math
p(X)=\frac{3|\delta_K(X)|-5\chi(X)}2,
\qquad g(X)=p(X)-2j(X).
```

These are integers by cubic parity. The exact cut test for any mark is

```math
 g(X)\ \ge\ \mathbf{1}[X\text{ contains an endpoint of }e]
 \qquad(X\subseteq V(L)).
```

For a nonincident mark delete $`s`$ and retain the subdivision $`c`$. The ordinary divergence at $`v\in V(L)`$ is $`5\chi_v+j(\{v\})`$, and at $`c`$ it is two. The total is zero. Write each ordinary current in a fixed reference direction as $`-3+2z`$ with $`0\le z\le3`$. At every site the prescribed divergence has the parity of its ordinary degree. Integral transshipment therefore makes it necessary and sufficient that the upper divergence on each cut be at most three times the width. The complementary cuts supply the lower inequalities.

For $`\ell=|e\cap X|`$, $`\kappa=\mathbf{1}[\ell=1]`$ and $`d=|\delta_K(X)|-j(X)-\kappa`$, placing $`c`$ outside and inside the shore gives the two upper bounds

```math
 5\chi(X)+j(X)\le 3d+\min(3\ell,4-3\ell).
```

The identity $`3\kappa-\min(3\ell,4-3\ell)=2\mathbf{1}[\ell\ge1]`$ proves the test. If $`e=sv`$, then the unit from $`s`$ into $`c`$ and the port three force the odd representative from $`c`$ to $`v`$ to be three. Removing $`c`$ asks for the same divergence on $`L`$ with two extra units at $`v`$. The same cut test follows.

## One spare slot

Give each $`v\in V(L)`$ a number $`k_v`$ of slots and make three copies of each edge of $`L`$. Each copy can be assigned to a slot at either endpoint, with one copy per slot. The capacity formula gives

```math
 k_v=\frac{9-5\chi_v}{2}-2j(\{v\}),\qquad
 g(X)=\sum_{v\in X}k_v-3|E(L[X])|,\qquad g(V(L))=1.
```

All capacities are nonnegative since $`K`$ is simple. Hall's condition for assigning every copy is exactly $`g(X)\ge0`$ on all vertex sets. Necessity counts the copies with both endpoints in $`X`$. For sufficiency take $`X`$ to be the union of endpoints of any chosen copies and apply the same inequality. If Hall fails, the cut test rejects every edge. Otherwise exactly one slot is spare at a vertex $`w`$.

Direct each copy towards its assigned endpoint. Let $`W`$ be the set reachable from $`w`$, including $`w`$ itself. Along any directed path the assignments can be reversed in order, moving the spare slot to the last vertex. The complement $`B=V(L)\setminus W`$ satisfies $`g(B)=0`$, since all its slots are full and every copy across its boundary is assigned outside. Conversely every set with $`g(X)=0`$ uses all its slots for internal copies. It excludes the spare vertex and no incoming copy enters it, so it misses $`W`$. Thus $`B`$ is the unique largest zero set, independent of the assignment. The cut test now gives the claimed edge criterion. In a simple cubic graph a viable signing has $`|W|\ge2`$. A singleton would need $`k_w=3\deg_L(w)+1`$, which exceeds its capacity both at and away from neighbors of $`s`$. In particular $`W`$ always contains an edge.

An ordinary balanced valuation on $`K`$ additionally needs $`p(Y)\ge0`$ on every shore. For a viable signing this holds exactly when $`W`$ contains a neighbor of $`s`$. In fact $`p(X)\ge0`$ on $`L`$, and

```math
 p(X\cup\{s\})=g(X)+2-j(X).
```

The only negative possibility is a zero set containing all three source neighbors. This occurs precisely when $`B`$ contains them all. On the binary cube take $`s=000`$, give its closed neighborhood positive signs and all other sites negative signs. The ordinary cut at that closed neighborhood has $`p=-1`$. The rooted marks that succeed are exactly the three edges incident to $`111`$, as checked by the verifier below. Restricting the union over bisections to ordinary balanced valuations would therefore omit genuine fixed-sign solutions.

## Changing the signs and enlarging the region

Choose a viable signing maximizing $`|W|`$ over all bisections with the given source. If $`B`$ is nonempty it contains a positive vertex. Indeed a negative vertex has capacity at least five, whereas $`3|E(L[B])|\le9|B|/2`$. The reachable region contains a negative vertex. All its internal and crossing copies together occupy its slots apart from the spare. There are at least $`3|W|`$ such copies since $`L`$ has minimum degree two, while positive vertices have at most two slots each.

For **every** positive $`u\in B`$ and negative $`v\in W`$ there is a shore $`X\subseteq V(L)`$ containing $`v`$ and excluding $`u`$ with $`g(X)\le5`$. To prove this, reverse the signs at $`u,v`$. This raises the capacity at $`u`$ by five and lowers that at $`v`$ by five. If every separating $`X`$ in the stated direction had $`g(X)\ge6`$, each would still have positive slack. All other slacks stay fixed or increase. Every new zero set would then be an old zero set missing $`u`$, since every old zero set misses $`v`$. Its maximal union would lie in $`B\setminus\{u\}`$. Thus the new signing would be viable with a strictly larger reachable region, contradicting the chosen maximum. In an assigned graph $`g(X)`$ counts the directed copies entering $`X`$ plus one if the spare vertex belongs to $`X`$. The bound is on these directed copies. An upper bound on the undirected cyclic cut width would require another argument.

## The blocking shore below circular flow number five

Suppose the signing satisfies $`5|\chi(Y)|\lt3|\delta_K(Y)|`$ on every nonempty proper shore. Then $`p(Y)\ge1`$ on those shores. The signing is viable. For $`j(X)=0`$ this follows from $`g(X)=p(X)`$, and for $`j(X)\ge1`$ from $`g(X)=p(X\cup\{s\})+j(X)-2`$, including $`X=V(L)`$. A nonempty zero set has exactly one source neighbor and satisfies $`p(X\cup\{s\})=1`$. Hence whenever $`B`$ is nonempty, $`B\cup\{s\}`$ contains exactly one neighbor of $`s`$ and its cut is a bond. A disconnected shore with $`p=1`$ would be a disjoint sum of at least two components of positive slack. For its complement use the reversed signs, which give the same slack on the complementary shore.

If these signs certify a circular $`r`$-flow for $`r\lt5`$, the bond width $`d`$ satisfies

```math
 d\equiv4\pmod5,\qquad d\le\frac r{5-r}.
```

Indeed $`5\chi(B\cup\{s\})=3d-2`$ and the [balanced valuation bound](FIVE-FLOWS-ACROSS-A-MINIMUM-CUT-WITH-TWO-BIPARTITE-SHORES.md) gives $`|\chi(B\cup\{s\})|\le(1-2/r)d`$. In particular **every triangle-free cyclically five-edge-connected cubic graph with circular flow number below $`9/2`$ passes every rooted test for every choice of source and marked edge**. Indeed $`d\lt9`$ forces $`d=4`$. One shore is a tree, since the cut is cyclically too small and both shores are connected. A tree on a shore of width four has exactly two vertices by cubic degree counting. If this is the complement of $`B\cup\{s\}`$, its two vertices are the two source neighbors outside that shore. The edge between them completes a triangle. Consequently the only possible nonempty $`B`$ is a single neighbor of $`s`$, so every mark with both ends outside the closed neighborhood succeeds for this signing.

The remaining marks succeed in every ordinarily five-flowable simple cubic graph without a cut vertex. An inactive mark would make the ordinary current on the mark and the entire source star independent, with all possible values in their support, by the [five-port partition identity](A-ROOTED-DIPOLE-OBSTRUCTION-DESCENDS-THROUGH-TWO-AND-THREE-EDGE-CUTS.md#the-exact-inactive-five-port-response). For an incident mark its current is already specified by that star. For a mark meeting a neighbor of the source, choose the source current towards the neighbor and the outgoing marked current there to be equal. Their contributions at the neighbor cancel, forcing its third edge to carry zero. This rules out independence and proves the all-pairs assertion. A connected cubic graph with a circular flow has no bridge and therefore no cut vertex.

More generally let $`D`$ be the distance from $`s`$ to the nearer endpoint of a failed nonincident mark, let $`g_0`$ be the girth, and let $`\lambda`$ be the minimum width of a cyclic cut (infinite when absent). Every strict certifying signing at that source then has a blocking bond of width

```math
 d\ \ge\ \min\{\lambda,D+3,g_0+1\},\qquad
 d\equiv4\pmod5,\qquad r\ge\frac{5d}{d+1}.
```

If the source shore is a tree, it contains $`s`$ and an endpoint of the failed mark. Its $`d-2`$ vertices must accommodate their distance. If the opposite shore is a tree, it contains the two outside neighbors of $`s`$. Their path there, closed through $`s`$, gives a cycle of length at most $`d-1`$. This proves the lower bound in the two acyclic cases, and the cyclic case follows by definition.

At the endpoint five the matching criterion still holds. What remains in the [smallest-counterexample reduction](A-ROOTED-DIPOLE-OBSTRUCTION-DESCENDS-THROUGH-TWO-AND-THREE-EDGE-CUTS.md#an-exact-reduction-on-a-physical-cubic-graph) is to force some signing whose reachable region contains both ends of a prescribed opposite wire in at least one of the four tests.

The [exact verifier](verify_rooted_five_flow_signing_shores.py) compares the cut criterion against integral current feasibility, including incident marks, the Petersen graph at the endpoint five, and a strict signing on the flower snark of order twenty.

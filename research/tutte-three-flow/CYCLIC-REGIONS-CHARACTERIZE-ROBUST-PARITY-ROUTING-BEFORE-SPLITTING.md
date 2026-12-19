# Cyclic regions characterize robust parity routing before splitting

Let $H$ be a connected multigraph whose vertices have degree three or positive even degree. Require indegree $d(v)/2$ at every even vertex. Prescribe the indegree parity at every cubic vertex, consistently with the total indegree $|E(H)|$. At the protected cubics require indegree one or two, according to that parity. At all other cubics either indegree of the prescribed parity is allowed. Write $a(W),b(W)$ for the numbers of protected and free cubics in $W$, and $a,b$ for their totals.

Every consistent prescription is realizable **if and only if**
```math
 |\delta(W)|+b(W)-a(W)\ \ge\ 2\kappa(H-W)-2
 \tag{1}
```
whenever every component of $H-W$ contains both a cycle and a cubic vertex. Include $W=V(H)$, with zero components. This criterion applies to the original graph, before any even vertex is split. In particular:

- If the cyclic edge connectivity is $p\ge2$ and $a\le p+1$, every consistent prescription is realizable exactly when $b\ge a-2$.
- If $a<2p$, the only other possible obstructions are single cyclic cuts. On a shore $W$ with connected cyclic complement containing a cubic, it is necessary and sufficient to check $a(W)-b(W)\le |\delta(W)|$, together with $b\ge a-2$. A forest shore automatically passes.

Take $p=\infty$ when the graph has no cut with a cycle on either side. The four-constraint sign test and its [cubic residual criterion](FOUR-EXTREME-STAR-CONSTRAINTS-IN-AN-ARBITRARY-TERNARY-ROUTING-BLOCK.md#arbitrarily-many-cubic-restrictions) also apply to individual residuals of graphs with smaller cyclic connectivity.

## A failed prescription gives a physical shore

Use the characterization of orientations whose degrees lie between parity-compatible bounds $g(v),f(v)$. Reversing every edge changes the outdegree convention to indegrees. For disjoint sets $A,B$, let $U=V(H)\setminus(A\cup B)$, and let $q(A,B)$ count the components $C$ of $H[U]$ for which $f(C)+|E(C)|+e(A,C)$ is odd. Here $f(C)$ is the sum of the upper bounds and $e(A,C)$ counts the edges between the two sets. The characterization requires every slack
```math
 \eta(A,B)=f(A)-|E(A)|+\sum_{v\in B}d(v)-|E(B)|-g(B)-q(A,B)
```
to be nonnegative. Modulo two this slack is $f(V)-|E(H)|$, hence it is even for a consistent prescription. First apply the formula to simple graphs. [Ma and Lu, Theorem 2](https://www.sciencedirect.com/science/article/abs/pii/S0012365X25000482).

Suppose a prescription fails, and choose $A,B$ with negative slack. For an exterior component $C$ containing only even vertices put $u=e(A,C)$ and $v=e(B,C)$. At every site in $C$ the unique bound is half its degree. It follows that $C$ is counted in $q(A,B)$ precisely when $u-v\equiv 2\pmod4$. Absorb the entire component into whichever of $A,B$ has more of its contacts. The change in twice the slack is
```math
 -|u-v|+2\mathbf 1_{\{u-v\equiv2\pmod4\}}\le0.
```
The status of the remaining exterior components is unchanged. Continue until every exterior component contains a cubic.

Set $W=A\cup B$, $k=\kappa(H-W)$. In $A$ the difference $2f(v)-d(v)$ is at least $-1$ at a protected cubic and at least $1$ at a free cubic. The same bounds hold for $d(v)-2g(v)$ in $B$. Both expressions vanish at even vertices. Consequently
```math
 2\eta(A,B)\ \ge\ |\delta(W)|+2e(A,B)+b(W)-a(W)-2k.
```
Negative slack is at most $-2$. Dropping $2e(A,B)$ therefore gives a violation of (1). If an exterior component $C$ is a tree, absorb it into $W$. Its boundary size equals $2+a(C)+b(C)+\sum_{v\in C,\ d(v)\text{ even}}(d(v)-2)$. Thus the left side of (1) minus its right side decreases by $2a(C)+\sum_{v\in C,\ d(v)\text{ even}}(d(v)-2)\ge0$. After all such absorptions, every remaining exterior component is cyclic and contains a cubic. This proves sufficiency.

Conversely, suppose a proper $W$ violates (1). Prescribe odd parity at its protected cubics, forcing indegree one, and even parity at its free cubics, giving indegree at most two. The number of edges that can enter $W$ is at most
```math
 r=(|\delta(W)|+b(W)-a(W))/2 .
```
For every exterior component, the parity of the number of its edges entering $W$ is determined by its total prescribed indegree parity, its number of internal edges, and its boundary width. Each component has a cubic site at which this parity can be chosen. Require the number to be odd on every component, with one exception if needed to make the sum congruent to $r$ modulo two. This is consistent globally but needs at least $k-1$ edges to enter $W$, whereas $r<k-1$. For $W=V$ a violation has $a-b\ge4$ since the number of odd-degree vertices is even. The same initial choices leave the maximum total indegree short by $(a-b)/2\ge2$. Changing at most one cubic parity to enforce consistency increases that maximum by at most one. This proves necessity.

For a multigraph, subdivide every edge twice, including loops. This gives a simple graph with the same orientation problem, since the new sites must have indegree one. A violating shore in the subdivision projects to a violating native shore. First move every new degree-two site from the shore into its exterior. If it meets the old exterior zero times, the boundary grows by two and a new component appears; if once, both counts stay fixed; if twice, the boundary drops by two and at most two components merge. Thus the cut margin in (1) never increases. After these moves, a component consisting solely of dummy sites comes from an entire subdivided wire with both native ends in the shore. Suppressing such a wire drops the boundary by two and the component count by one. Every other exterior component contains an old exterior component with a cycle and a native cubic, and both survive suppression. The direct necessity proof above also applies to multigraphs. This proves (1) in the stated generality.

## Selecting protected sites by a matroid

Make $d(v)/2-1$ compulsory slots at every even vertex and one elective slot at every cubic. A slot can claim any edge incident to its site. The protected sites have universal routing exactly when their slots and all compulsory slots have **distinct representative edges whose simultaneous deletion leaves the graph connected**.

Indeed (1) may be tested on all $W$. Besides absorbing exterior trees, absorb any entirely even exterior component: its boundary is positive and even on a proper shore, so changing $W$ this way decreases the cut margin by $|\delta(C)|-2\ge0$. The empty shore cannot violate (1). In the cographic matroid the rank of all edges incident to $W$ is their cardinality plus one minus the number of components after deletion. These components are the isolated sites of $W$ and the components of $H-W$. Subtracting the number of compulsory slots in $W$ leaves
```math
 \frac{|\delta(W)|+a(W)+b(W)}2 + 1-\kappa(H-W).
```
Requiring this number to be at least the $a(W)$ elective slots is (1). Rado's independent-transversal theorem gives the representatives: it suffices to check all slots at a set of owners, since deleting some of their slots without deleting any owner preserves the available edges. [Rado's theorem and independent representatives](https://doi.org/10.1093/qmath/os-13.1.83).

Consequently if even the compulsory slots are dependent, some parity prescription already fails with no protected sites. Otherwise the sets of simultaneously protectable cubics are the independent sets of a matroid on the native cubic vertices: take the matroid of slots induced by independent representatives in the cographic matroid and contract the compulsory slots. Given two robust sets of unequal size, one site of the larger can be added to the smaller while preserving robustness. Greedy selection in order of decreasing weight finds a maximum-weight set when weights are nonnegative. One may also require one different site from each of several prescribed groups by applying the independent-transversal theorem once more in this contracted matroid. These choices preserve feasibility for all consistent parities; their actual orientations can depend on the parity.

## One owner from each of arbitrarily many pairs

In a connected bridgeless native network, fix up to three cubic sites and any collection of disjoint pairs of other cubic sites. **One can select a site from every pair so that all selected and fixed sites are protected simultaneously for every consistent choice of cubic parities.** There is no spacing condition between the pairs, and the weights or number of even transits do not enter. In a triangle-bank network, protecting an ordinary source triangle forces it to send two units in the signed-layer construction. Thus one can require at least one active ordinary source in each pair, together with any fixed, required protected sites within the allowance of three.

To see this, let $X$ be any set of cubic candidates and write $n_3(W)=a(W)+b(W)$. The deficiency form of Rado's theorem gives the number of slots that must be omitted from the compulsory slots and $X$. Using the preceding rank calculation it is
```math
 D(X)=\max_{W\subseteq V(H)}
 \left(|X\cap W|-n_3(W)/2-
 |\delta(W)|/2+\kappa(H-W)-1\right).
```
The empty shore contributes zero. For a nonempty $W$, every component of its complement has at least two attachments, so the last three terms after $-n_3(W)/2$ total at most $-1$. Hence $D(\varnothing)=0$ and $D(X)\le\max(0,\lfloor |X|/2\rfloor-1)$. After contracting the independent compulsory slots, the rank of $X$ is $|X|-D(X)$. In particular
```math
 r(X)\ge\min\{|X|,\lceil|X|/2\rceil+1\}.
```
For the entire cubic set of order $n_3\ge2$ equality follows by taking $W=V(H)$. Thus a maximum robust set protects exactly $n_3/2+1$ cubics, and any robust set can be extended to that size.

The prescribed sites $Z$, with $|Z|\le3$, are independent. Any $j$ of the disjoint pairs together with $Z$ contain $2j+|Z|$ distinct candidates, whose rank is at least $j+|Z|$ by the bound. The pairs therefore satisfy all independent-transversal inequalities after contracting $Z$. The limitation on fixed sites is sharp already on the four-vertex complete graph: protecting all four allows the consistent all-odd prescription, but four indegrees of one sum to only four on six edges.

## A pairing whose owners can be chosen independently

There is a single pairing $Q$ of all cubic sites, depending only on the bridgeless graph, such that **every choice of one member per pair is robust, even after adding any one other cubic site**. This gives a distribution on just two complementary selections for an arbitrary prescribed pairing, and independent choices on $Q$ itself.

Use the global case of Nash-Williams' odd-vertex-pairing theorem: a connected bridgeless graph has a pairing of its odd sites such that $|\delta_Q(C)|\le |\delta_H(C)|-2$ for every proper nonempty shore $C$. The pairs need not be edges of $H$. [Király and Szigeti, Claim 4 and Theorem 7](https://pagesperso.g-scop.grenoble-inp.fr/~szigetiz/articles/kisz19.pdf).

Give the members of every $Q$-pair opposite signs, in any order. For a nonempty proper $W$, each component $C$ of $H-W$ has absolute sign sum at most $|\delta_Q(C)|$. Summing these bounds and using the zero total on $V$ gives
```math
 \left|\sum_{v\in W}\sigma_v\right|
 \le |\delta_H(W)|-2\kappa(H-W).
```
For either sign class, the left side bounds its protected excess on $W$. Adding any one site of the other class increases that excess by at most two, so (1) still holds. The full shore passes as well, since the two classes have equal size. In particular, fix one $Q$-pair and keep both its members. All $2^{n_3/2-1}$ choices on the other pairs are robust sets of maximum cardinality.

For a separately prescribed collection of disjoint pairs, complete it arbitrarily to a pairing $P$ of all cubics. If two additional sites must be protected in both lists, pair those two sites together when completing $P$. Alternate signs on the even circuits of $P\cup Q$, retaining both copies of any common edge. Either sign class is a transversal of $P$ and of $Q$. It can gain the other fixed site when there are two, or the sole fixed site if it lacks it. Thus only two complementary choices are needed on the prescribed pairs. A fair coin between them gives every owner marginal one half. More generally each circuit may have its signs reversed independently. These lists are chosen before any of the parity requests.

## Fair choices for an arbitrary prescribed pairing

In a connected bridgeless graph, let $Z$ be fixed cubic sites, choose disjoint pairs of other cubics, and let $O$ consist of all remaining cubics. A distribution on robust sets can include $Z$ always, select one member of every pair with each member equally likely, and omit $O$ always **if and only if** every shore satisfies
```math
 |Z\cap W|-|O\cap W|\ \le\ |\delta(W)|+2-2\kappa(H-W).
 \tag{2}
```
In particular, at cyclic edge connectivity $p\ge2$, **any number of pairs allows fair choices with up to $p$ fixed sites**, subject only to the necessary global condition $|O|\ge |Z|-2$. The sets support all future consistent parity requests.

To prove (2), assign a weight $x_v$ of one on $Z$, zero on $O$ and one half on each paired cubic. From the rank formula for $D(X)$, the independent-set polytope of the robust-site matroid on the cubics consists of all $0\le x_v\le1$ satisfying
```math
 x(W)\le n_3(W)/2+|\delta(W)|/2+1-\kappa(H-W)
```
for every shore. Indeed, necessity follows from the rank of the cubic sites in $W$. Conversely, adding $|X\setminus W|$ to the right side bounds $x(X)$ for any candidate set $X$, and the minimum over $W$ is its rank. The chosen weights satisfy these inequalities precisely under (2). Intersect with the partition matroid allowing at most one member of each pair and unrestricted singleton classes. Edmonds' matroid intersection polytope theorem expresses $x$ as an average of common independent sets. Its weights of zero and one and its total weight one on each pair guarantee the stipulated choices in every set of positive probability. [Edmonds' polyhedral matroid intersection theorem](https://math.mit.edu/~goemans/18438F09/lec12.pdf).

As with (1), it suffices to check cyclic exterior components containing cubic sites, and the full shore. Absorbing an exterior tree $C$ of a proper $W$ decreases the right side of (2) minus its left side by
```math
 n_3(C)+|Z\cap C|-|O\cap C|+
 \sum_{v\in C,\ d(v)\text{ even}}(d(v)-2)\ge0.
```
An exterior component with only even sites has at least two attachments in a bridgeless graph, and absorption again cannot increase the slack. A forest shore with connected exterior passes since its boundary is at least its number of cubics. For $k\ge2$ cyclic exterior components, $|\delta(W)|\ge kp$, so the right side is at least $(p-2)k+2$. The full shore gives exactly the global condition. It follows also that for $|Z|\le 2p-2$ the only additional checks required are single cyclic cuts. For three fixed cubics in an arbitrary bridgeless graph the only possible obstruction is a shore containing all three, excluding every omitted cubic, whose exterior components each have exactly two attachments.

Both thresholds are sharp on the hub graphs below. In the two-hub graph place $p+1$ fixed and one paired cubic at the first hub, and $p-1$ omitted cubics and its partner at the second. The first shore fails (2) by one. In the three-hub graph place $2p-1$ fixed and one paired cubic at the middle hub. Pair it with one cubic at an end and omit every other end cubic. Any single-cut test passes because $2p-1$ edge-disjoint paths can match the fixed sites to the omitted sites through the hubs. The middle shore has boundary $2p$ and two exterior components, and fails (2) by one.

## When only one cyclic cut can matter

For a violating $W$ with $k\ge2$ cyclic exterior components, the complement of each contains another cycle. Hence $|\delta(W)|\ge kp$. Both sides of (1) are even. A violation then gives $a\ge (p-2)k+4\ge 2p$. If $k=1$, a forest $W$ has $|\delta(W)|\ge a(W)+b(W)$ by the degree sum. Thus a violation requires a cyclic cut and $a\ge p+2$. At $k=0$ the only requirement is $b\ge a-2$. This gives both stated thresholds, also covering the case of no cyclic cut.

Both width thresholds can be attained in the stated class of graphs. Take two hubs joined by $p$ parallel edges. Attach $p+2$ protected cubics to the first hub and $p$ free cubics to the second, each by three parallel edges. Both hubs have even degree. A cyclic shore and its cyclic complement must contain different hubs, so the cyclic width is $p$. The first hub's shore has protected excess $p+2$ and width $p$. The global count passes but universal routing fails.

For the second threshold take three hubs on a path, with each link replaced by $p$ parallel wires. Attach $2p$ protected cubics at the middle hub and $p$ free cubics at each end hub in the same manner. Again all hubs have even degree, and the cyclic width is $p$. Pair each protected site to a distinct free site by an edge-disjoint path through the hubs, one path per connecting wire. These paths prove $a(W)-b(W)\le|\delta(W)|$ for every shore. Yet the middle hub and all its protected sites form a shore of width $2p$ with two cyclic exterior components containing cubics. They violate (1). Thus $2p$ protected sites can already require testing multiple exterior regions, even when every single cut passes. The examples use hubs of unrestricted even degree; subdividing the parallel wires gives simple examples with the same orientations and cyclic cuts.

In the [signed triangle-bank construction](ORIENTING-FOUR-ODD-SOURCES-IN-A-TRIANGLE-BANK-NETWORK.md#arbitrarily-many-odd-sources-in-a-bridgeless-incidence-graph), prescribe odd indegree at the cubic sites. When the total number of cubics in each connected incidence component is divisible by four, this agrees with the required total parity. A successful orientation yields the two arc-disjoint signed layers and a nowhere-zero three-flow through the original banks with the actual paired bare edges. Condition (1) guarantees that orientation without spacing between protected sites and allows even sites of unrestricted degree in the orientation theorem. The physical implication uses interfaces for which the two signed layers are known to lift. Failure of (1) provides an obstructed parity prescription, which can differ from the all-odd prescription of the physical graph.

[Direct enumeration of all orientations, protected sets and parity prescriptions on mixed graphs](verify_mixed_cyclic_routing.py).

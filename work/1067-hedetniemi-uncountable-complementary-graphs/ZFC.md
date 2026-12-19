# How much overlap can the partial maps have?

Let $h$ be the adjacency bit on unordered pairs of $\omega_1$ in a witness to [Soukup, Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2). Thus both factors have uncountable chromatic number while their categorical product has countable chromatic number. A partial map $p$ on $\omega_1$ is allowed if $p(x)\lt x$ throughout its domain and
```math
h(p(x),p(y))=h(x,y)\quad\text{whenever both values exist and differ}.
```
The [product coloring criterion](COMPONENTS.md) gives countably many such maps enumerating every predecessor from every vertex. The question here is how often a *single* map can do useful work on several vertices at once.

Let $\mathcal P$ be any countable family of allowed maps, whether or not it enumerates the predecessors. The following are necessary conditions.

* **ZFC.** For each bit $r$, the pairs of bit $r$ on which every common map is constant cannot be covered by countably many complete bipartite subgraphs of the graph of bit $r$. In particular these pairs cannot all touch a fixed countable set.
* **Under Martin's axiom for $\aleph_1$ dense sets.** There are three vertices $z,x,y$, with $z$ below both $x$ and $y$, satisfying
```math
h(z,x)=h(x,y)\ne h(z,y)
```
such that every member of $\mathcal P$ defined on all three is constant there. There is no requirement that a member defined on just two of them be constant.

Both assertions hold anew on any uncountable restriction, using maps on that restriction with images in it, by enumerating in order type $\omega_1$. The first rules out total predecessor enumerations even if totality is required only above a fixed countable ordinal. The second rules out an enumeration that can always make a nonconstant simultaneous move on a triple of the indicated shape. It uses a single comparison of two families of finite sets, one for each bit.

## Pairs

Call the pairs in the first assertion terminal. For any other pair of bit $r$, apply a common map with distinct images. Continue on its image until reaching a terminal pair. The bit stays $r$ and the larger ordinal strictly decreases, so this takes finitely many steps.

If the terminal pairs of this bit had the indicated cover, pull it back by every finite composition of the maps, including the identity. A preimage of a complete bipartite graph with disjoint shores is again such a graph, allowing empty shores, because the two images on a cross pair differ. These countably many graphs would cover every pair of bit $r$. This contradicts the [induced matching theorem](DIRECTED-OPEN.md). In fact a countable set meeting every terminal pair would give the forbidden cover by stars.

For example, suppose every map in a predecessor enumeration were defined at every vertex above some countable ordinal $\delta$. For $y>x>\delta$, choose a map sending $y$ to $x$. Its value at $x$ is strictly smaller, so the pair is not terminal. This contradicts the first assertion.

## Preparing the two families

For distinct $u,u'$ and distinct $v,v'$, the symmetric refinement $f$ of the countable product coloring satisfies
```math
f(u,v)=f(u',v')\quad\Longrightarrow\quad h(u,u')=h(v,v').
```
Indeed use the pair of product colors in the two orders. There is no uncountable homogeneous set of either bit by the [homogeneous-set argument](ONE-COHEN.md#structural-reductions-for-arbitrary-candidates).

For each $`r\in\{0,1\}`$ let $Q_r$ consist of the finite sets homogeneous of bit $r$, including singletons and the empty set, ordered by reverse inclusion. Neither poset satisfies the countable chain condition under the stated axiom. Here are the details. If $Q_r$ did, consider those conditions for which the union of all their extensions is countable. If these were dense we could take a countable maximal antichain of them. Every singleton would be compatible with a member, giving a countable cover of $\omega_1$ by countable sets. Thus below some condition the union of extensions of any condition is unbounded. Requiring an element above each given ordinal now gives $\aleph_1$ dense sets in that cone. Martin's axiom gives a filter whose union is uncountable and homogeneous, a contradiction.

For each bit take an uncountable antichain and pass to a delta system of fixed finite size. Discard its root. The resulting nonempty petals are pairwise disjoint, and the union of any two petals still fails to be homogeneous of this bit. Indeed all incidences with the common root already have the right bit. With both families available, select one petal from each in each of $\omega_1$ stages. All positions within a stage are distinct, and the stages occur in strictly increasing blocks. This is possible since only countably many petals of either family can meet a given countable initial segment.

Use fixed coordinate sets $I_0,I_1$ for the two petals of each tuple $\bar v_\alpha$. By thinning to an uncountable subsequence, make the finite array of $f$-values within each tuple constant across tuples, and reindex by $\omega_1$. For any $\alpha\lt\beta$, the diagonal bits
```math
h(v_\alpha(i),v_\beta(i))\quad (i\in I_0\cup I_1)
```
are all equal. This follows from the implication for $f$ by taking any two coordinates. Their common bit can depend on $\alpha,\beta$.

## Separating pairs by low values

Close $\mathcal P$ under nonempty finite compositions. The family is still countable and its members still satisfy both requirements. For each countable nonzero limit ordinal $\beta$ put
```math
\delta_\beta=\sup_{\alpha\lt\beta}(\max\bar v_\alpha+1).
```
Thus earlier tuples are below the cut and the current tuple is at or above it.

For two different coordinates $i,j$ of the same petal $I_r$, say that a map separates them low at $\beta$ if its two values there are defined, distinct and at least one is below $\delta_\beta$. We can find a stationary set $S$ of such limit indices on which, for each of these finitely many pairs, either

1. no map in the enlarged family separates them low, or
2. a fixed map separates them low throughout $S$, with one specified coordinate having a fixed value.

Process one pair at a time on the current stationary set. If the absence of a low separation occurs on a stationary subset, restrict to it. Otherwise restrict to a stationary set with one fixed map and choice of low coordinate by countable completeness of the nonstationary ideal. Each low value is bounded by $\max\bar v_\alpha$ for some $\alpha\lt\beta$. Apply the pressing-down lemma to the least such index to get a stationary subset with a fixed countable bound, then thin to a fixed value.

In case 2 the cross bits between these two coordinates of *any* two different tuples indexed in $S$ are $r$ in both orders. To see this, let the fixed low value be $a$ and the other value in tuple $\beta$ be $b_\beta$. Then $b_\beta\ne a$ and $h(a,b_\beta)=r$ by the within-petal bit. The same two images compute the cross bit when the low coordinate comes from any other tuple.

## A descent on triples

Take $\alpha\lt\beta$ in $S$ and let $r$ be their common diagonal bit. The two petals for $r$ have nonhomogeneous union. Thus some distinct $i,j\in I_r$ satisfy
```math
h(v_\alpha(i),v_\beta(j))\ne r.
```
They must fall under case 1. Set $z=v_\alpha(i)$, $x=v_\beta(i)$, $y=v_\beta(j)$ and $\delta=\delta_\beta$. We have
```math
z\lt\delta\le\min(x,y),\qquad
h(z,x)=h(x,y)=r,\qquad h(z,y)\ne r.
```
Furthermore **every** map in the enlarged family with distinct values on $x,y$ has both values at or above $\delta$.

If a map defined on all three is nonconstant there, it must separate $x,y$. Otherwise the two different bits from $z$ would have the same pair of distinct images. Consequently its three images are distinct, with the first below the cut and the other two at or above it. The bit pattern survives. The assertion about every further map also survives by closure under composition. We may therefore repeat the move. This must stop since the first ordinal strictly decreases, leaving a triple with the claimed property.

## Limits

The triple argument only needs both finite homogeneous-set posets to have uncountable antichains. Martin's axiom supplies this for a witness. A general predecessor enumeration can split its domains so widely that the three vertices have no common map. The pair and triple obstructions do not prove nonexistence of a witness, and the unconditional ZFC question remains open here. Written proof with author checks only.

## Allowing the maps to run both ways

The terminal condition only checks one downward step. A stronger obstruction survives **all finite paths**, including moves using inverse relations. Here is a formulation in which the graph bit is initially absent.

Fix a countable family of partial regressive maps on $\omega_1$ enumerating every predecessor at every vertex. On unordered pairs of distinct vertices generate an equivalence relation by
```math
\{x,y\}\sim\{p(x),p(y)\}
```
whenever both images exist and differ. Write $\Omega$ for the set of classes and $[x,y]$ for a class. A move in either direction is allowed, always keeping the two endpoints distinct. A representative of a class is any one pair in that class, chosen once and for all.

### A splitting criterion

For $S\subseteq\Omega$ say that $S$ is small if there is an uncountable set $A$ with no pair whose class belongs to $S$. In that case **all** vertices can be partitioned into countably many sets avoiding $S$ on pairs. Indeed, for each $x$ choose a map having uncountably many preimages of $x$ in $A$. Such a map exists because all members of $A$ above $x$ enumerate $x$, using only countably many maps. If $x,y$ chose the same map, lift them to distinct points of $A$ by that map. Their class is unchanged. This proves the assertion, and the converse follows by taking an uncountable piece.

Consequently small sets are closed under subsets and finite unions, and $\Omega$ is not small. For the fixed family a witness constant on classes exists **exactly when $\Omega$ can be partitioned into two sets neither of which is small**. A split defines the bit and excludes uncountable homogeneous sets of either bit. The maps give the product coloring by the [map criterion](COMPONENTS.md). Conversely the homogeneous-set argument for a witness rules out smallness of either bit. In particular the unrestricted problem can be asked purely about finding a predecessor enumeration whose small sets fail to decide some subset of its pair classes.

### Rectangles from paths

Every single class is a countable union of complete bipartite graphs, each having all its cross pairs in that class. More generally, for **any** union of classes, saturating any complete bipartite subgraph of this union under the moves yields a countable union of such subgraphs. It suffices to check one step and then take all finite words in the countable alphabet.

For an inverse step take the preimages of the two shores. For a forward step take the images on the domain and discard coincidences. Two possibly overlapping image sets $B,C$ give all the pairs between them with different endpoints. Assign distinct binary sequences to the vertices. Split $B,C$ at each digit in opposite directions, in both orders, giving countably many disjoint-shore rectangles covering exactly those pairs. For a single class start from its representative.

For a witness constant on classes, write $\ell(x,y)$ for the least possible **smaller** endpoint of a pair in $[x,y]$. For each countable $\delta$ and each bit, the pairs of that bit with $\ell(x,y)\lt\delta$ are a countable union of complete bipartite graphs. Start from the stars of that bit centered below $\delta$ and saturate them. Under the open coloring axiom the vertices therefore have a countable partition on each piece of which **every** pair has $\ell(x,y)\ge\delta$. Indeed each bit's relation is open in a separable metric topology obtained by recording shore memberships and distinct real labels. It has no uncountable clique. Apply the axiom twice and intersect the two countable partitions. See the [open coloring axiom statement](https://pi.math.cornell.edu/~justin/Ftp/OCA_c2.pdf#page=1).

### Every choice of representatives carries the two bits

There is a stronger unconditional conclusion than merely having uncountably many classes. Suppose a witness is constant on the classes. Color the chosen representatives in any countable number of colors. For **each** bit $r$ and every uncountable vertex set $X$ there are an uncountable $I\subseteq X$ and pairwise disjoint representatives $e_i$ for $i\in I$ with the following properties.

* The representatives have bit $r$ and the same assigned color.
* For $i\ne j$ **all four** pairs joining $e_i$ to $e_j$ belong to $[i,j]$.

To prove this, first choose a single map $p$ for uncountably many $i\in X$ such that its fibers over these $i$ are uncountable. Choose a pair $d_i$ of bit $r$ in each fiber. For every $i$ fix a path taking $d_i$ to its representative $e_i$. Thin to uncountably many indices with the same assigned color and the same finite word of moves, and label the endpoints consistently along each path.

For each of the finitely many positions in a path record a digit distinguishing its two endpoints and the bit at that digit on its first endpoint. Thin once more to make these records constant. The first endpoint at a given position on **any** path now differs from the second endpoint at that position on **any other** path. Thus both opposite-coordinate comparisons between paths are legitimate throughout. Their classes at every position equal $[i,j]$, as seen by applying $p$ at the start.

For each endpoint position thin further so its values are either constant or injective as the index varies. This is possible by regularity of $\omega_1$. A constant endpoint would make both opposite-coordinate comparisons have bit $r$, by the within-pair bit at that position. This would make the index set uncountably homogeneous, a contradiction. Hence every endpoint position is injective. Both same-coordinate comparisons now travel along the same paths too, proving disjointness and the assertion about all four classes.

In particular take the representative minimizing the smaller endpoint and then the larger one. Such pairs are terminal and remain minimal even after arbitrary finite detours through larger pairs. In each bit they still contain, in a single assigned color, a countably infinite induced matching in the original graph. Apply the Erdős–Dushnik–Miller relation to the index set as in the [induced matching proof](DIRECTED-OPEN.md). This also shows why a countable family of chain graphs cannot cover even just these representatives for a given bit.

This argument does not supply an enumeration satisfying the splitting criterion or show that all enumerations fail it under a forcing axiom.

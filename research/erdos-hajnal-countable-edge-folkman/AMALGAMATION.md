# One-sided records and the limits of transferring a generic Folkman graph

[Erdős #595](https://www.erdosproblems.com/595), [#1174(i)](https://www.erdosproblems.com/1174) and [Problem 7.91(i), p. 11](https://raw.githubusercontent.com/plby/lean-proofs/fbde2f6e550546e6779cb184582463fff7d86e60/favorite/favorite.pdf#page=11) ask for a $`K_4`$-free graph in ZFC that arrows a triangle in countably many edge colors. See [#1090](https://github.com/1337isnot1337/solved-conjectures/issues/1090). Write $`G\to_\mu 3`$ if every $\mu$-edge-coloring of $G$ has a monochromatic triangle.

The first result would bring down a witness with small incoming neighborhoods, regardless of its total size. The second shows why applying this to the entire generic graph fails. Even after removing every edge captured by a short list of maps into old $`K_4`$-free graphs, the remainder of a Shelah graph still arrows a triangle. This leaves open both the ZFC question and the possibility of extracting a suitable subgraph.

## 1. One record per vertex

Let $V\subset W$ be a forcing extension adding no new sequences of ordinals of length $`<\lambda`$, for $\lambda$ regular uncountable. Fix an infinite $`\mu<\lambda`$. Call a graph sparse here if it has an orientation with fewer than $\lambda$ incoming edges at each vertex.

**Transfer.** If some sparse $`K_4`$-free graph $G$ in $W$ satisfies $`G\to_\mu 3`$, then there is a $`K_4`$-free witness in $V$.

Relabel the vertices by an ordinal $\theta$. Split the oriented edges into two graphs, one going forward in the ordinal order, the other going forward in the reverse order. For each of these ground linear orders $\prec$ make the following graph $U$ in $V$.

* A vertex is a triple $(x,S,L)$ with $`x<\theta`$, with $S$ a set of fewer than $\lambda$ predecessors of $x$ under $\prec$, and with $L$ any triangle-free graph on $S$.
* For $x\prec y$, join $(x,S,L)$ to $(y,T,J)$ just when

```math
x\in T \quad\text{and}\quad S\cap T\subseteq N_J(x).
```

Equal first coordinates never give an edge. In a four-clique with increasing first coordinates $a,b,c,d$, the record at $d$ contains $a,b,c$. Its graph must join $a$ to $b$ since the record at $b$ contains $a$. It must also join $c$ to both $a$ and $b$. This contradicts the triangle-free requirement.

In the corresponding part of $G$, record at $x$ its incoming neighbors and the graph induced on them by $G$. The latter is triangle-free because they all see $x$. Each record individually belongs to $V$ by the sequence hypothesis. Every edge of the part is respected, since a common incoming neighbor of its two endpoints is adjacent to the earlier one. This gives a homomorphism into $U$ in $W$. If both ground graphs admitted avoiding $\mu$-colorings in $V$, pull them back and add the part index in $W$. This contradicts the arrow, since $2\mu=\mu$.

The same argument applies when one first sets aside $\mu$ triangle-free pieces. More generally one can use any $\mu$ maps to ground $`K_4`$-free graphs covering the remaining edges. Each edge needs just one index at which its endpoints have adjacent images. The earlier [compactness argument](COMPACTNESS-DESCENT.md) instead extracts a whole small subgraph. [Linked forcing](LINKED-ABSOLUTENESS.md) gives another way to obtain a cover.

## 2. Deleting the edges captured by ground graphs

Fix also an infinite cardinal $\rho$ in $V$. Take $\theta$ sufficiently large as specified below. Use the interleaving forcing from [Shelah, Lemma 5.1, pp. 188–191](https://shelah.logic.at/files/95854/289.pdf#page=22) with vertices the increasing pairs from $\theta$. A condition has a support of fewer than $\lambda$ ordinals and specifies a $`K_4`$-free graph on all increasing pairs from its support. Edges are permitted only between pairs $(a,b),(c,d)$ with $`a<c<b<d`$ or the reverse interleaving. Stronger conditions extend the support and preserve the entire induced graph on the old vertices. Write $P$ for the forcing and $G$ for the generic union.

**Deletion theorem.** In the extension take $`\delta<\lambda`$, ground graphs $`F_\nu`$ for $`\nu<\delta`$, each having no clique of size $\rho$ in the ground model, and arbitrary maps

```math
f_\nu:V(G)\longrightarrow V(F_\nu).
```

Delete from $G$ every edge $xy$ such that $`f_\nu(x)f_\nu(y)`$ is an edge of $`F_\nu`$ for some $\nu$. The remaining graph still satisfies $`G_{\rm rem}\to_\mu 3`$.

In particular the maps themselves can be new. All $`K_4`$-free ground targets qualify with $`\rho=\aleph_0`$. By Section 1 the generic graph still arrows after deleting **any sparse subgraph**. One may additionally delete $\mu$ triangle-free pieces, since an avoiding coloring of the remainder would combine with a new palette on those pieces. Thus a short global cover of this kind cannot recover a witness from the generic graph.

We give the details of the forcing argument. Shelah's construction and the stabilization of the pair color are the starting point. The extra requirement here is to defeat all the indicated maps at once. The proof below uses two finite-exponent partition steps and keeps track of overlaps without assuming nested elementary models.

A chain of length $`<\lambda`$ has a common extension by union, so $P$ adds no new ordinal sequences of length $`<\lambda`$. No preservation of larger cardinals is needed. A short list of ground graphs can be fixed in the ground model, by bounding the ranks of its entries and coding the entries by ordinals. Work below a condition $p$ fixing that list, with names for the maps and for a $\mu$-coloring $c$ of the remaining edges. Extend the coloring name to all vertex pairs by a default value. We will extend $p$ to force a surviving monochromatic triangle.

Use free amalgamation of conditions agreeing on their intersection. Keep the old graphs, add no other edges and isolate any new mixed vertices. Every clique of size at least two is then contained in one of the two graphs. In particular the amalgam is a condition. Write $P[D]$ for the conditions supported in $D\subseteq\theta$, and restrict conditions to $D$ by restricting their supports and taking the corresponding induced graphs.

## 3. The support system

We need interleaved vertices $`w_i=(a_i,b_i)`$ for $`i<\rho`$ with all the $`a_i`$ increasing below all the increasing $`b_i`$. There will be single supports $`D_i`$ containing $`a_i,b_i`$, pair supports $`D_{ij}`$ containing $`a_i,b_i,a_j,b_j`$, and a common root $`D_*`$. These supports are auxiliary sets of ordinals, possibly much larger than forcing supports. They have the following properties.

1. The single supports intersect pairwise in $`D_*`$. No ordinal of $`D_*`$ lies strictly between $`a_i`$ and $`b_i`$. Hence no vertex based on $`D_*`$ can be adjacent to $`w_i`$.
2. For distinct indices, $`D_{ij}\cap D_{ik}\subseteq D_i`$ and $`D_{ij}\cap D_k\subseteq D_*`$. For disjoint index pairs $`D_{ij}\cap D_{k\ell}\subseteq D_*`$. All supports include the support of $p$.
3. The single and pair structures giving these supports have coherent isomorphisms for increasing changes of indices, preserving memberships, the indicated vertices, the parameters and the forcing decisions below. The single isomorphisms fix $`D_*`$ pointwise. On common elements the corresponding single and pair isomorphisms agree.
4. Every condition in $`P[D_i]`$ or $`P[D_{ij}]`$ belongs to its respective structure, and every condition in the structure has support there. A decision possible above such a condition about the indicated vertex or pair can be made inside the same structure.

Here are details justifying the system. They also give one sufficient size for $\theta$. Use the finite-exponent [Erdős–Rado theorem](https://users.renyi.hu/~p_erdos/1956-02.pdf) twice. Put

```math
\sigma=2^{\lambda+\rho},\qquad
\tau=\beth_7(2^\sigma)^+,\qquad
\theta=\beth_7(\tau)^+.
```

Here the superscript means cardinal successor, and $`\beth_0(\eta)=\eta`$, $`\beth_{k+1}(\eta)=2^{\beth_k(\eta)}`$. Each thinning will homogenize the diagrams on up to eight indices. We may code all smaller subdiagrams in the coloring of eight indices and retain a set with no last element.

Take a sufficiently large $H(\chi)$ with membership, constants for all the parameters (including the names, all ordinals below $\lambda$ and the support points of $p$), and predicates for the relevant forcing decisions. Include the relations saying that two proposed images are adjacent in $`F_\nu`$. Use elementary hulls of size $\sigma$, closed under sequences of length $`<\lambda`$. These exist by taking Skolem hulls and adjoining all such sequences at successive steps of a $\lambda$-stage construction, since $`\sigma^{<\lambda}=\sigma`$. This closure and the inclusion of $\lambda$ and all its elements give property 4 by elementarity and the coding of the conditions.

For each four-set $u$ of ordinals below $\theta$, take such a hull $`B_u`$ containing its points, with a fixed enumeration of length $\sigma$. Color increasing tuples of up to eight points by the full diagrams of the enumerated hulls on all their four-subsets. Include the positions of the distinguished points, all equalities across the enumerations, and the relations on entries of different hulls. There are at most $2^\sigma$ diagrams per arity. Thin to a homogeneous set of size at least $\tau$ and take a subset $I$ of size $\tau$ with at least sixteen spare homogeneous points between consecutive retained points and on either outer side of any finite selection.

We use the following observation twice. Suppose an entry of the hull indexed by $u$ equals an entry of the hull indexed by $v$. For tuples taken from the spaced set, the value of that first entry stays the same when varying the private coordinates of $u$ while fixing $u\cap v$ and keeping their positions. Indeed, change just one private coordinate in its slot. Choose replacements for the private coordinates of $v$ so that the joint order pattern holds for **both** choices of that coordinate. In the gap concerned, use spare points below the lesser choice and above the greater choice, leaving the other slots unchanged in order. The same entry on the replacement tuple for $v$ witnesses equality to both values. Changes in several coordinates follow by moving to the coordinatewise minimum of the two increasing tuples from left to right, and then up to the destination from right to left. The observation applies equally to two different types of enumerated hulls once their joint diagrams have been homogenized.

For each two-set $t$ from $I$ take a hull $`A_t`$ as above containing its points and containing as elements all members of

```math
\bigcup_{u\cap v=t}(B_u\cap B_v),
\qquad
\bigcup_{u\cap v=\varnothing}(B_u\cap B_v),
```

where $u,v$ run over four-sets from $I$. These unions have size at most $\sigma$ for fixed $t$. By the observation each value is determined by the pattern, a position in an enumeration and the fixed common coordinates. Enumerate the $`A_t`$ as well.

Now thin $I$ again, using the diagrams of **both** families together on up to eight indices, obtaining a homogeneous set of size greater than $\rho$. Take a spaced subset of order type $\rho+\rho$ and use its two blocks for the $`a_i,b_i`$. Put

```math
t_i=\{a_i,b_i\},\qquad
D_i=A_{t_i}\cap\theta,\qquad
D_{ij}=B_{t_i\cup t_j}\cap\theta.
```

The observation with empty intersection shows that any overlap of disjoint single indices lies in all single hulls, at fixed enumeration positions. The same holds on the single side for a disjoint single and pair. The prescribed unions in $`A_t`$ handle the pair-pair overlaps. This gives the intersection assertions, taking $`D_*`$ to be the common single intersection. An ordinal in that root has the same location relative to **every** spaced two-set by the observation and the diagrams. It can neither coincide with an endpoint nor lie strictly between the points of every two-set, since two of the closed intervals may be disjoint. This proves the gap assertion. Matching enumeration positions gives the isomorphisms, with coherence on overlaps by the joint equalities. In particular no inclusion $`D_i\subseteq D_{ij}`$ has been used.

## 4. Avoiding all the maps, then fixing the color

Choose $q$ in the first single structure extending $p$, containing the two coordinates of $`w_0`$ in its support, and deciding the sequence of all $`f_\nu(w_0)`$. This is possible by closure and property 4. Transport it to copies $`q_i`$ on the single supports. They agree on $`D_*`$. For each $\nu$ the decided images are ground vertices, and the truth of adjacency in $`F_\nu`$ between any two of them is constant over increasing index pairs by the joint diagrams. If true, they would be $\rho$ distinct vertices forming a ground clique in $`F_\nu`$. Thus whenever we can put an edge between two of the $`w_i`$ under their respective conditions, that edge survives all deletions.

For $`i<j`$, consider pairs of single conditions $u,v$ on $`D_i,D_j`$ extending $`q_i,q_j`$ and agreeing on $`D_*`$. Call them coherent. Let $B(u,v)$ be the free amalgam with the **one** edge $`w_iw_j`$ added. It is a condition, since any common neighbor of the endpoints before that addition would have to be based on the root. For $`\xi<\mu`$ let

```math
(u,v)\in A^{ij}_\xi
\quad\Longleftrightarrow\quad
\text{some } r\in P[D_{ij}]
\text{ extends } B(u,v)\!\upharpoonright D_{ij}
\text{ and forces }c(w_iw_j)=\xi.
```

The default extension of $c$ makes this definition meaningful even if the restriction has lost some map decisions. Property 4 gives membership in at least one $`A^{ij}_\xi`$. A color once impossible stays impossible under coherent strengthening, since $B(u,v)$ grows by induced extension. Indeed the restrictions of each enlarged single condition to the old single supports are fixed and the only cross edge stays fixed. Membership is preserved by transport between increasing pairs. The joint diagrams identify the intersections with $`D_{ij}`$, and the pair isomorphism transports the displayed decision.

Call a coherent pair **permanent for** $\xi$ if every coherent strengthening lies in $`A^{ij}_\xi`$. Above any coherent pair there is a permanent pair for some color. Otherwise run through the $\mu$ colors, at each step strengthening to exclude that color. Unions at limits and at the end are coherent by $`\mu<\lambda`$. The resulting pair would exclude all colors.

We also need the same color on all three pairs. Regard a single condition as a template on $`D_0`$, with copies on the other single supports. Say $\xi$ is possible for a template if two ordered copies admit a coherent strengthening permanent for $\xi$. Again impossibility persists under strengthening the template. The same elimination argument now on single conditions gives a stronger template and one $\xi$ possible for **every** strengthening of it.

Take a permanent pair for this $\xi$ above two copies of the template. Put the first member at index 0 and use the second, transported back, as a stronger template. Split it into a permanent pair at indices 1 and 2 for the same $\xi$. Extend the condition at index 0 by freely adjoining their common larger root. This is possible since its old root agrees. We have three coherent conditions, permanent for $\xi$ on all pairs by transport and persistence of permanence.

## 5. The final amalgamation

Keep these three single conditions and process pairs in the order $01,02,12$. At each step the current graph is a condition on the union of the single supports used so far and the supports of the pair decisions already made. Its restrictions to $`D_i`$ are the current single conditions. Start with the free union of the three singles.

For the next pair $ij$, first add just $`w_iw_j`$ to the current graph. We verify below that this gives a condition. By permanence choose a deciding $r$ on $`D_{ij}`$ as in Section 4. Its support meets the old support only in the current single supports at $i$ and $j$, by property 2. On these two supports there have been no cross edges except the one just added. In detail, an earlier decision on $`D_{ik}`$ can meet $`D_j`$ only in $`D_*`$, and a vertex using coordinates private to both $i$ and $j$ was isolated. Thus the old graph with the one added edge restricts there to $B(u,v)$ for the current single conditions. It agrees with $r$ on the shared support, including the mixed vertices. Freely amalgamate with $r$. The new single restrictions strengthen the old ones and agree on the root, so all unused pairs stay permanent.

It remains to check each edge addition. Outside the root, before processing $ij$ any common neighbor of $`w_i,w_j`$ must be based on the third single support $`D_k`$. Indeed an edge incident with $`w_i`$ can only have come from the single at $i$ or an earlier pair involving $i$, and similarly for $j$. The intersection assertions and the absence of root neighbors give the claim. For the first two steps there is no such common neighbor since one endpoint has no processed pair. At the third step, any common neighbor is based on $`D_0`$ and its edge to $`w_1`$ was already present after step $01$. Hence all its coordinates belonged to the single at index 0 when processing $02$. The only edge from $`w_2`$ into that old single outside the root at step $02$ was $`w_2w_0`$. There is therefore at most one common neighbor. No addition completes a four-clique.

The final condition extends $p$ and all three decisions, forcing a surviving triangle of color $\xi$. This proves the deletion theorem.

## Scope

The argument gives a restriction on attempts to descend a forcing construction. The ground targets can be very large and the maps need not be fixed before forcing. The result does not say that a generic graph has no arrowing subgraph with small incoming neighborhoods. It also does not turn an arbitrary coloring of the one-sided records into an avoiding coloring of the whole generic graph. Neither direction of the ZFC problem is settled.

Written argument and author self-check only. No independent review or Lean verification.

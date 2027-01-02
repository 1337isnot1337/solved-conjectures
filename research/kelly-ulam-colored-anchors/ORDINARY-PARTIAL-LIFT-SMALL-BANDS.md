# Kelly–Ulam: all degree bands of at most three vertices, without internal regularity

2 January 2027. Positive ordinary-deck structural theorem. Direct written proof and self-audit; independent mathematical review and formalization not yet obtained. The general reconstruction conjecture remains open.

## 1. Statement

Partition the realized vertex degree values of a finite simple graph G into nonempty named groups, requiring that any two degree values in different groups differ by at least two. The vertices whose degrees lie in one group form its degree band. In particular, one may take the maximal consecutive runs of realized degrees as the groups; sizes count vertices, not just distinct degree values.

**Theorem.** If G has at least three vertices and every degree band contains at most three vertices, G is reconstructible from its ordinary vertex-deleted deck. There is no condition on the induced graphs within those bands. There is no bound on the number of bands, total graph order, or cross-band adjacencies other than the stated degree separation.

This removes the internal degree-gap hypothesis from the small-band consequence of [disjoint orbit gluing](ORDINARY-DISJOINT-ORBIT-GLUING.md). We prove a more general partial-lift lemma first, with a group bound that charges a nonliftable two-vertex symmetry atom nothing in the resulting exponent.

## 2. Skeleton and partial lifting setting

As in [ordinary multiband active-star reconstruction](ORDINARY-MULTIBAND-ACTIVE-STAR-RECONSTRUCTION.md), the full ordinary deck determines the parent degree multiset, and every surviving vertex's card degree belongs to exactly one of the disjoint possible ranges of the named bands (original degree d can only become d or d−1). The omitted degree is the parent edge count minus the card edge count. Thus the deck canonically marks all bands in each card. For at least two bands, each bare internal graph F_i is visible intact on a card deleting in another band. Any same-deck graph necessarily has the same bare internal graphs and the same named band sizes. The one-band case of the theorem has order at most three and is covered by the classical small-order result.

Fix a labeled representation S of the disjoint union of these bare graphs. Let Γ be its band-preserving automorphism group, and E the potential cross-band edge coordinates (unordered simple pairs). The unknown cross-array x is determined up to Γ exactly when the ordinary parent is determined up to isomorphism, since any parent isomorphism preserves bands.

For the partial-lift lemma assume:

* Γ is a full product of independent symmetric groups on named skeletal atoms W_i, each lying in one band.
* A nonempty set L of vertices, a union of whole Γ-atoms, is recognized in the deck as a set of deletion occurrences. In each card deleting such a vertex, the bare skeleton can be restored by adding the internally omitted vertex and all its internal edges uniquely on the fixed surviving vertex set. Thus the card gives the cross data missing that vertex's star, aligned up to Γ.
* All other deletion occurrences may be ignored. No internal lift is assumed for them.

Write U for the union of atoms outside L, and let Γ_L be the product of the symmetric factors on the atoms contained in L. Let W_i in U have sizes s_i. For any same-deck candidates the above skeleton and packet are the same; in the application below this follows explicitly from the recognized bare band graphs.

**Partial-lift lemma.** G is reconstructible if

```math
|\Gamma_L|\prod_{W_i\subseteq U}\max(1,s_i!/2)<2^{|L|-2}.
```

In particular if the nonliftable atoms all have size one or two, their factors contribute nothing. In that case the sufficient condition is simply |Γ_L|<2^(|L|−2), even when there are arbitrarily many nonliftable pairs and their combined symmetry factor is arbitrarily large.

## 3. Marginal laws from only the liftable packet

For any v∈L, let M_v⊆E be the set of cross coordinates incident to v. The selected ordinary cards determine the marginal of the uniform Γ-orbit law μ_x on E minus M_v.

Indeed, after its internal restoration every selected card has a labeled skeleton alignment with one distinguished omitted vertex w∈L. Sum the indicator of the desired retained pattern over transformations g∈Γ taking w to v, sum over all selected card occurrences, and divide by |Γ|. Alignment choices disappear in this sum. In the actual parent coordinates the pairs (w,g) with g(w)=v and w∈L contain exactly one pair for each g, because L is Γ-invariant. This establishes the marginal formula. There is no need to restore the omitted vertex of any other card.

For any coordinate motif B⊆E, denote its physical endpoint set by V(B). If |L minus V(B)| is positive, the orbit-count polynomial

```math
I_B(x)=\sum_{C\in\Gamma B}\prod_{e\in C}x_e
```

is known from the same packet: sum its retained orbit-image occurrences across the selected cards and divide by |L minus V(B)|. All orbit images C have the same number of endpoints in L, so each present image is counted exactly that many times. The images are distinct edge sets, not a list with group-element multiplicities. This is a partial-packet orbit version of Kelly counting, and does not assert invariance for motifs containing all L vertices.

Suppose two different feasible cross-array orbits have the same ordinary deck. Let f be the signed difference of their uniform probability laws. Write m(T) for the sum of f(x) times the product of x_e over e∈T. The preceding star-marginal equalities force m(T)=0 whenever some v∈L is not incident to T. Also m is Γ-invariant, and every I_B with some L vertex absent has the same constant value on both support orbits. Choose an inclusion-minimal T with m(T) nonzero; such a T exists because the monomials span the functions on the binary cube.

## 4. Connectedness after contracting the nonliftable atoms

Build an auxiliary graph from the physical edge set T on its endpoint vertices. It contains every member of L by the marginal condition. For each atom W_i contained in U that meets V(T), include all vertices of that atom and add all edges within it as auxiliary edges. Do not add auxiliary edges inside any atom of L. The auxiliary edges are used only to group components, not as selected cross coordinates.

Any nonliftable atom used by one auxiliary component is exclusive to that component, since all its vertices are now connected by auxiliary edges. Every auxiliary component here contains at least one T edge: each endpoint originated in an edge, and the newly added vertices are in atoms meeting such endpoints.

Suppose at least two auxiliary components meet L. Partition the components into two nonempty groups, each meeting L, assigning any remaining components to either group. Let B,C be the corresponding subsets of T edges. Both omit a liftable vertex, so both I_B and I_C have common constant values on the two orbits. Expand their product against f:

```math
0=\sum_{B'\in\Gamma B,\ C'\in\Gamma C}m(B'\cup C').
```

The endpoint sets of B and C originally cover L without overlap. Their images each preserve their L cardinality. If images overlap anywhere in L, their union omits some other member of L, so that term vanishes by the marginal condition. Images cannot overlap in U because the nonliftable atoms used by B and C are disjoint collections, preserved individually by Γ. Thus all terms that can be nonzero have disjoint full endpoint sets.

For any such tuple, restrict the two Γ-elements realizing its images to their respective original endpoint sets. The restrictions combine to an injective map preserving each atom. Within each atom the unused domain and range vertices have the same cardinality; extend the combined map arbitrarily by a bijection of those remaining vertices. The full map belongs to the product Γ. It takes T=B∪C to B'∪C', so the summand equals m(T). At least the original pair contributes. The resulting positive multiple of m(T) contradicts zero.

It follows that all L vertices lie in one auxiliary component. There cannot be another component having T edges but no L vertex. To see this, let B be its nonempty edge set and A=T minus B. Then I_B is known since it avoids all L, and m(A)=0 by inclusion-minimality. The identity

```math
0=I_B(x)m(A)\;\text{(with its common constant value)}
  =\sum_{B'\in\Gamma B}m(A\cup B')
```

follows rigorously by multiplying that invariant by the monomial for A and summing against f. The U atoms used by B are completely disjoint from the atoms touched by A. Any image of B can therefore be achieved by a Γ permutation on just those atoms, identity on all other atoms, fixing A. All summands again equal m(T), contradiction.

The auxiliary graph is thus connected. Contract each used U atom to one vertex, retaining every L vertex as a distinct vertex. If q is the number of used nonliftable atoms, the resulting graph has |L|+q vertices and is connected. All edges between distinct contracted vertices are contributed by T; parallel edges are harmless. In fact a cross edge cannot have both ends in a single atom, as each atom is contained in one band. Hence

```math
|T|\ge |L|+q-1.
```

The connectivity conclusion concerns the auxiliary graph, not the true cross-edge graph of either parent.

## 5. Cancellation of the nonliftable symmetry cost

For the inclusion-minimal nonzero moment T, expansion of the factors 1−x_e gives the signed marginal at any assignment on T: its value is m(T) times the sign determined by the parity of the number of zeros. Each of the two disjoint full orbits must therefore realize at least 2^(|T|−1) distinct assigned patterns on T, since half the patterns have positive signed mass and half negative. This is the prior group reconstruction parity argument of Alon–Caro–Krasikov–Roditty.

On the other hand, a pattern on T obtained by applying Γ to a single full array depends only on the group transformations on atoms meeting V(T). Every permutation on an unused nonliftable atom is irrelevant: the inverse image of each selected cross coordinate has endpoints in the same atoms as that coordinate. The number of possible patterns is at most

```math
|\Gamma_L|\prod_{\text{used }W_i\subseteq U}s_i!.
```

Combining with the connectivity lower bound gives the necessary condition for a distinct mate

```math
2^{|L|-2}\le
 |\Gamma_L|\prod_{\text{used }W_i\subseteq U}(s_i!/2)
 \le |\Gamma_L|\prod_{W_i\subseteq U}\max(1,s_i!/2).
```

The last inequality only replaces possible factors below one by one and includes all others. This proves the partial-lift lemma. Its key point is the cancellation: meeting a nonliftable pair contributes a factor of two in possible patterns, but the connected test needs one additional edge for that contracted atom and hence contributes a factor of two to the lower bound. There is no dependence on the number of unused pairs.

## 6. All band graphs on at most three vertices

For a graph on at most three vertices there are exactly the following possibilities for a nonempty band. If its internal graph is complete or edgeless, every deletion has a unique fixed-survivor internal restoration (join to all retained band vertices or none respectively). Its group is the full symmetric group on the band. Call these good bands.

The only other band graphs are the path on three vertices and the disjoint union of an edge with one isolated vertex. Call these bad bands. Each has a distinguished vertex, namely the middle vertex of the path or the isolated vertex of the edge-plus-isolate graph. Its two other vertices form a symmetric atom of size two, and the distinguished vertex is fixed. Deleting the distinguished vertex is uniquely recognizable in the bare deficient band by the number of internal edges lost: two versus one for the path, and zero versus one for the edge-plus-isolate. Its missing internal adjacency is forced on the fixed survivors (both or neither). We choose only this single deletion occurrence from that band. We make no assertion that deleting one of the other two vertices permits unique internal restoration. The selected packet is recognized equally in any same-deck graph since the bare band graphs and every card's band partition are recognized.

Let b be the number of bad bands and a the number of vertices lying in good bands. Then n=a+3b, |L|=a+b, Γ is the product required by the lemma, and

```math
|\Gamma_L|\le 6^{a/3},
```

since the good band sizes are at most three, and 1!,2!,3! obey j!≤6^(j/3). Every nonliftable atom is a pair. It remains to check |Γ_L|<2^(a+b−2).

For n≥14:

* If b≥3, then |Γ_L|≤2^a<2^(a+b−2), even if there are no good vertices.
* If b=2, then a≥8 and 6^(a/3)<2^a=2^(a+b−2).
* If b=1, then a≥11. At a=11 the desired inequality follows from 6^11<2^30 after cubing 6^(11/3)<2^10. The ratio decreases with a, so all larger a also satisfy it.
* If b=0 and a≥15, use 6^5=7776<8192=2^13 and the same decreasing ratio. At a=14 the product of factorials is at most 6^4·2=2592<4096; this follows by grouping as many triples as possible and pairing the remainder (replacement of two pairs by a triple and singleton increases the product).

For 3≤n≤13 the general reconstruction conclusion is already proved by [McKay's 2022 computer searches](https://arxiv.org/abs/2102.01942v4). This is an explicit use of prior verification rather than a new finite computation. These cases finish the stated all-orders theorem.

## 7. Prior sources, exact scope and audit

The parity step is established in [Alon–Caro–Krasikov–Roditty (1989), Theorem 2.1/Remark 2.2](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf). Proper orbit counting and the component product argument build on Kelly's lemma and the Kocay/Tutte framework (see [Thatte (2005)](https://arxiv.org/abs/math/0507375v2) and [Thatte (1994)](https://doi.org/10.1016/0012-365X(92)00061-U)); prior group-action reconstruction context [Thatte, math/0608071](https://arxiv.org/abs/math/0608071). The preceding disjoint-gluing note applies when the entire skeleton is liftable. Here we use only the liftable packet, count motifs missing one of its vertices, group components by nonliftable atom use, and cancel the corresponding symmetry charge. These are distinct additional steps, not an assertion of new priority for the classical algebra.

The full five-page [Stacho (1992), Reconstruction of graphs with certain degree-sequences](https://emis.de/ft/15726) was read via the accessible EMIS mirror. Theorems 1–2 add uniqueness conditions on certain vertex-deletion signatures to separated degree conditions, and Theorem 3 gives a reconstruction-matrix condition on a double deletion; they do not state the unconditional small-band result above. [Širáň (1982), Reconstruction of graphs with special degree-sequences](https://dml.cz/handle/10338.dmlcz/129060), as also identified in Stacho's introduction, is prior for neighbor conditions involving consecutive degrees. Focused searches by consecutive degree runs, degree multiplicity, degree separation and group reconstruction did not establish an earlier statement of the precise small-band theorem. This is not an exhaustive priority finding. Earlier Kelly–Ulam campaign notes on colored skeletons and orbit moments are expressly reused.

The hypothesis is on the total number of vertices in each separated degree group. It is not the condition that every individual degree occurs at most three times: a long run of adjacent realized degrees can form one large band even if each occurs once. No assertion is made for that larger class or the general conjecture. The small-band theorem is self-audited only, not yet independently reviewed or formalized.

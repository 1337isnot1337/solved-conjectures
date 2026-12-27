# Canonical deck-persistent spectral refinement

**27 December 2026, partial research toward [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** The earlier clean hidden-card program required persistent vertex colors. This note obtains such refinements directly from a complete ordinary uncolored deck, without exterior forests or initially labeled anchors. It is a sufficient reconstruction procedure with genuine unresolved failure cases, not a universal resolution. Self-audit only; independent review and formal verification are absent. Priority is uncertain.

## 1. A round of exact full and card responses works on any colored deck

Start with any finite simple graph G, m>=3, whose complete vertex-colored deletion deck is given. The initial coloring is allowed to be monochromatic, in which case this is just the ordinary Kelly–Ulam deck. No labels on individual surviving vertices are supplied.

For the current colors let V consist of all indicator rows and the ones row, D(x)=sum_c x_c P_c, and E=(D-A)^(-1). The recovery in [CARD-TRANSFER-DERIVATIVE.md](CARD-TRANSFER-DERIVATIVE.md) and [COLOR-PENCIL-TRANSFER.md](COLOR-PENCIL-TRANSFER.md) applies to this entire graph, not merely to a hidden core:

- The colored card has known surviving color indicators and omitted old color (from multiplicity deficits).
- The uncolored polynomial and complement polynomial of the current graph are reconstructible from the ordinary subdeck by [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/). Its all-ones coronal is thus known on the common diagonal.
- The full transfer H=pVEV^T, p=det(D-A), follows from the rank-one constant recovery on the common diagonal and multivariate polynomial derivative integration. These are the earlier exact identities; none needs exterior-forest recognition when the input is already the complete colored deck.
- For each actual omitted card occurrence recover the full omitted response and diagonal

```math
b_v=VEe_v,\qquad a_v=E_{vv}.
```

The square-root sign is fixed by the common-diagonal leading ones term +1/z. Thus the full inventory of paired (old color,b_v,a_v) and its multiplicities are known, and each card identifies its omitted full fingerprint type.

Call these tuples the **full types**. A type may occur more than once; no individual identities within repeated types are assumed. All diagnostics are exact rational functions in the labeled old-color variables; old labels can be given a deterministic order.

For the actual card omitting some v of known full type, compute its local paired fingerprint at every surviving site j:

```math
c_j=V_0 E_0e_j,\qquad d_j=(E_0)_{jj},
\qquad E_0=(D_0-A_0)^{-1},
```

with its old color. Here A_0 is the actual card adjacency and V_0 its persistent observation rows. There is no hidden correspondence between j and full sites.

## 2. Supported matching edges define a sound new color partition

For each actual card, remove exactly one occurrence of its known omitted full type from the full inventory. Collapse the remaining repeated full types into supply nodes and repeated local types (old color,c_j,d_j) into demand nodes. Their capacities are the respective multiplicities.

A full type (old color,b_i,a_i) can correspond to a local type only if the old colors agree and there is a rational scalar t satisfying

```math
c_j=b_i-b_vt,\qquad d_j=a_i-a_v t^2.
```

The scalar, if it exists, is unique by the nonzero ones response of b_v. It must also have on the common diagonal leading term n/z+O(z^-2) for n in {0,1}, since for the true correspondence t=E_vi/a_v=(E_0 nvec)_j, where nvec is the actual missing binary neighbor mask on the card. These necessary tests are over the exact field (the indicated leading coefficient is an exact Laurent coefficient). Additional necessary spectral or combinatorial tests are permitted, but none is required here.

Build the finite compatibility bipartite graph of the resulting supply and demand classes. A feasible allocation is a nonnegative integer edge flow meeting all capacities. At least one feasible allocation exists, namely that of the actual graph. An edge is **supported** if some feasible allocation gives it positive flow. This is a finite transportation feasibility test, for example with a lower bound one on that edge; it need not choose a preferred matching.

For each local demand type J in each supplied card, list all full types with supported edges to J. Define a single equivalence relation on the full types, globally across the complete deck, by identifying all types in each such list and taking the transitive closure. Every identified set lies within one old color, because compatibility retains old colors. Give the resulting equivalence classes new color names (for example the canonical finite set of their original full type descriptors).

**Refinement lemma.** The new-color deck is determined by the old-color deck, and the new coloring of the full graph refines its old coloring.

Proof: The full type of an actual surviving vertex always has a supported edge to its actual local type, since the actual occurrence allocation is feasible. All supported full types of that local type belong by construction to exactly one new class. Thus the new color of every actual card site is determined from its local type, and equals the new color of its full type. No cross-card surviving-vertex correspondence is used. Repeated local types get one color; all multiplicities are retained. The omitted full type is also known from its own paired card response, so it is omitted with precisely its new color. This is exactly the colored deck of the full recolored graph. QED.

The coloring is canonical at the level of isomorphism types: it is a deterministic function of old labeled colors, rational full types, local types and feasibility. Any old-colored card isomorphism preserves these local types, and any two same-deck full realizations have the same full type inventory and derived equivalence classes. A choice of an arbitrary matching would not have this property.

### Maximality relative to the stated relaxation

Among assignments of new colors to full types that give a single persistent color to each local fingerprint class for **every** feasible allocation in the chosen compatibility relaxation, this is the finest possible assignment. If two full types can each supply the same local type in two feasible allocations (not necessarily the same allocation), their color must agree with the one fixed color of that local type. Hence they must be identified, and the transitive closure is necessary. Conversely the construction satisfies every such identification.

This is maximal only relative to the specified local type/flow relaxation. Actual card adjacency or simultaneous consistency across different cards can rule out further allocations. We do not assert that every feasible allocation corresponds to a genuine graph completion, or that this is the finest imaginable canonical coloring.

## 3. Iterate without ever introducing assumed colors

Apply the refinement lemma, then apply the exact response extraction again with independent potentials for the newly obtained colors. Repeat. Every round either increases the number of nonempty colors, or leaves the vertex partition unchanged up to its named refinement. Since it is a proper refinement of a finite partition whenever there is a strict increase, there are at most m-1 strict increases starting from the monochromatic graph. Stop when there is no strict refinement.

The result is a canonical sequence of colored deletion decks, all determined by the original ordinary deck. This has several sufficient outcomes:

- If the resulting partition is discrete, every surviving vertex label is known on every card. For any two full vertices choose a card omitting a different vertex (m>=3), and read their adjacency. Thus the graph is reconstructed.
- If all remaining color classes have at most three vertices, use the earlier colored reconstruction result of [Weinstein 1975](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf), not a new small-class discovery.
- If the resulting colored pencil meets any of the earlier sufficient criteria, such as the invariant one-line-per-color theorem, higher-dimensional rank-one exclusion criteria, or wedge-level three-core criterion, apply them to the whole graph. No forest recognition hypotheses are then needed, because the complete colored deck has been obtained by this procedure rather than assumed.

This is an ordinary-graph reconstruction **scheme with explicit sufficient termination certificates**, not a proof that every graph reaches one of them. In particular the monotonicity of the partition does not by itself prove discreteness.

## 4. Degree-gap refinement is contained in this process

There is a useful concrete link to the classical degree-based recognition methods.

For a full vertex i let d(i) be its vector of neighbor counts by old color, known as the z^-2 coefficients of the corresponding indicator rows of b_i on the common diagonal. Likewise d_0(j) is known from the actual local c_j (or directly from the old-colored card). If a compatible edge gives t=n/z+O(z^-2), then

```math
d(i)=d_0(j)+n e_{\operatorname{color}(v)},\qquad n\in\{0,1\}.
```

This follows by comparing the z^-2 terms of b_i=c_j+b_vt, since the leading term of b_v is its own old-color incidence vector. Thus two full types compatible with the same local type have identical degree-profile coordinates except possibly the omitted color, where their scalar values differ by at most one. Supported edges satisfy this in particular.

Initially there is just one color, and the ambiguity graph on full types can connect only sites whose ordinary degrees differ by at most one. Consequently its connected components are contained in the maximal runs of consecutive degree values, so the new coloring refines the usual separated-degree-band persistent coloring. In later rounds it refines the components of the graph of permitted unit-coordinate moves among full degree profiles. It can split these components further by the full rational identities and feasible allocation constraints. We do not assert that this is the usual stable Weisfeiler-Leman coloring, nor that it always refines it.

A further sound filter comes directly from the actual color-degree inventories. Fix a card omitting color q, a surviving old color c, and all full degree-profile coordinates other than q. Let h_k count the full survivors with q-coordinate k and let l_k count the actual card sites with q-coordinate k and those same other coordinates. Let n_k be the actual number of those full-survivor sites of q-coordinate k adjacent to v. Then

```math
l_k=h_k-n_k+n_{k+1}.
```

With n beyond the maximum full coordinate equal to zero, this determines every n_k by downward recurrence. Thus every actual allocation has exactly n_k bit-one edges out of that full profile group. Include such constraints in a strengthened finite integer feasibility test if useful. Their use preserves the refinement lemma because the true allocation satisfies them. The basic maxflow relaxation does not require these extra constraints; no claim of a polynomial-time algorithm for the strengthened system is made.

For an elementary illustration of strictness over degree bands, take any regular graph with at least two different vertex closed-walk profiles (for example a connected cubic graph formed from K4 and the cube by removing one edge of each and cross-connecting their endpoints). In a d-regular graph every b_i is 1/(z-d) under the initial ones observation; there are sites in triangles and sites outside all triangles in the example, so some diagonal a_i differ. Two distinct full types with identical b cannot share a compatible local type: t would be identical, so the diagonal equation forces identical a. Thus the very first refinement separates all distinct diagonal spectral profiles, whereas the degree-band coloring is monochromatic. Regular graphs are classically reconstructible; this example demonstrates the operation, not a new regular-graph theorem.

## 5. Optional exact actual-card completion filter

The compatibility flow described above is a relaxation. There is also a stronger finite test that can separate actual card vertices even when their local spectral pairs coincide.

Do not collapse the actual local sites; assign one of the surviving full-type occurrences to every actual site j subject to the same local compatibility equations, allowing arbitrary order within identical full-type copies. The assignment provides an exact rational vector t on the actual card. Test

```math
nvec=(D_0-A_0)t.
```

It must be a constant binary vector for a genuine completion. Let w_v be the known full observation column (color indicators and ones) of the omitted type. Also test the two common-data identities

```math
nvec^T E_0 nvec=x_{\operatorname{color}(v)}-1/a_v,
\qquad V_0E_0 nvec=b_v/a_v-w_v.
```

They follow from the ordinary block inverse formula. Every actual source assignment passes. Conversely an assignment passing these tests yields an actual simple colored candidate by adjoining v with neighbor vector nvec. The same block formula guarantees its full p, aggregate transfer, B columns and a diagonals match the recovered data in the chosen assignment: the Schur complement is 1/a_v, its omitted response is b_v, and the surviving responses and diagonals are exactly the compatibility equations. This does not guarantee equality of every ordinary card other than the chosen one.

One can compute, for each individual actual card site, all full types that occur there in assignments passing this stronger test, then merge them globally as in section 2. This is again a sound persistent recoloring, generally a refinement of the basic local-type version. The sets of passing assignments transform equivariantly under old-colored isomorphisms of the actual cards, because their equations use the actual adjacency and persistent rows. Thus even if two local spectral types coincide, this stronger assignment-based test does not introduce arbitrary labels. It is finite but may be exponential; no general efficiency or guaranteed splitting claim is made.

## 6. Primary-source review and audit

[Weinstein 1975](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf), particularly Lemma 5, Proposition 6 and Theorems 8–10, already uses recognized degree-separated colors, rigid-color reductions and reconstruction for small color classes. These are not new results. [Arvind–Köbler–Verbitsky, arXiv:2406.09351v1](https://arxiv.org/pdf/2406.09351), published TCS 2025, studies reconstructional color refinement when cards are given only up to color-refinement equivalence; it proves connectedness recognition, not this exact persistent colored-deck matching construction. [Verbitsky–Zhukovskii, ESA 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2023.100) and the related walk-count canonization literature use walk vectors to label a full supplied graph; that is not the same as tracking those labels through missing vertices in every ordinary card. [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) and [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) give the ordinary spectral and rooted antecedents. The earlier derivative and matrix-transfer extractions are the prerequisites for the new matching-supported refinement. Bounded direct searches today did not locate an exact prior statement, but priority remains uncertain and this scheme does not solve general reconstruction.

Audit:
- Initial monochromatic deck is available for every ordinary graph of order at least three; no extra labels, forests, or unproved recognition supplied.
- Each full type is a whole pair (b,a) with old color and multiplicity. It is not assumed that b's or full types are distinct.
- Existence of a feasible allocation follows from the actual source graph; unsupported edges are excluded only by necessary equations. New colors never require that every feasible allocation be a true graph completion.
- Identifying full types across all possible local suppliers gives a necessary and sufficient deterministic merge relation for the specified relaxation. It avoids assuming that one arbitrary matching is canonical.
- The next round uses genuinely persistent colors at all actual surviving sites, so its colored derivative identities are applicable without circular use of new labels.
- The degree-profile recurrence uses surviving full inventory (remove omitted type once) and the unchanged old-color counts; no full survivor correspondence is assumed.
- The stronger local realization filter is exact for the full recovered pencil data and chosen card, not for the entire ordinary deck. Repeated occurrences remain allowed.
- Termination at a stable partition is finite, but success of any sufficient reconstruction certificate is not automatic. No new standalone count or general conjecture resolution. Keep on research pending independent review and consolidation.

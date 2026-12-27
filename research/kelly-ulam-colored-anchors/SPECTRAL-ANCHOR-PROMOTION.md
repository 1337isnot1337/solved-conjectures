# Promote spectral anchors using only the retained deletion cards

**27 December 2026 partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Uses [DECK-PERSISTENT-SPECTRAL-REFINEMENT.md](DECK-PERSISTENT-SPECTRAL-REFINEMENT.md) on a complete ordinary or vertex-colored deck, then removes a recognized set of anchors before further reconstruction. The new recognition rule need not recognize those anchors in cards deleting one of them. No claim of general resolution, independent review, formal verification or established priority.

## 1. Why all-card singleton refinement is stronger than necessary

Let G be a finite simple graph, m>=3, with complete deletion deck colored by currently persistent colors (possibly the single trivial color). The exact full type of a vertex is its old color and paired response b_i, diagonal a_i from the earlier multivariate extraction. The complete full type inventory is known and every card gives the type of its omitted vertex. Repeated types are allowed.

For each supplied card C form its supported compatibility lists as in [DECK-PERSISTENT-SPECTRAL-REFINEMENT.md](DECK-PERSISTENT-SPECTRAL-REFINEMENT.md). For a surviving local fingerprint class J, let L_C(J) be the set of full types that can supply at least one occurrence of J in some feasible allocation. One may use the basic capacity-flow relaxation or its stronger necessary filters. The lists are nonempty, and the actual full type of every member of J is in the list. The actual-card refinement version can instead use lists on individual sites; the argument is the same.

The global refinement would merge every pair of types appearing in any one list on any card. But if we want to make some sites persistent boundary anchors, we can discard the cards omitting those very sites. Ambiguities on these discarded cards need not prevent labeling the anchors on the retained ones.

## 2. A directed dependency graph for individual anchor types

Call a full type tau unique when its inventory multiplicity is one. For each unique tau define its obstruction set O(tau) as the full omitted types sigma of all supplied cards on which the following holds:

- the unique tau site survives (sigma is not tau);
- some local class J has tau in L_C(J) and also some different full type in L_C(J).

Use union over all card occurrences of the same omitted full type; this is important when that type occurs more than once.

This is a deck-intrinsic directed dependency relation tau -> sigma. It records a sufficient reason that the tau site may not be identifiable in a card omitting sigma, relative to the chosen compatibility relaxation. Absence of an obstruction has a definite consequence:

**Lemma.** If tau survives a card C and its omitted type is not in O(tau), then the actual tau site is uniquely identified on that card.

Proof: tau has surviving supply one. Every local demand type to which it has a supported edge must have list consisting of tau alone, by the no-obstruction assumption. In any such local type, every feasible allocation has to fill its entire positive demand from tau, since all possible positive supplying edges are in its supported list. Supply one implies the demand is one, and there can be exactly one such local type (the actual allocation ensures at least one). Its sole actual site is the required anchor. For individual-site lists the same proof gives the single actual site. QED.

Now let S be a nonempty set of unique full types, interpreted as their individual vertices, such that

```math
\tau\in S\ \Longrightarrow\ O(\tau)\subseteq S.
```

This is closure under the dependency relation, not under the global equivalence of the earlier all-card recoloring. Assume at least two vertices remain outside S.

Discard precisely the cards whose omitted type belongs to S. On every retained card, every tau in S survives and has no obstruction from the omitted type. The lemma gives its actual location in that card, using tau as a consistent permanent label. Thus the entire set S is jointly labeled on every retained card. Its induced labeled adjacency is present unchanged in any one retained card.

The minimal closed candidate containing a chosen unique type is obtained by reachability in the finite dependency graph; if that closure stays within the unique types and leaves at least two vertices outside, it is a valid anchor set. If some dependency reaches a repeated type or the closure is too large, this particular certificate fails; no universal existence of a nonempty proper closure is claimed.

### A simpler sufficient dependency test before solving flows

The exact response compatibility also gives an overestimate of O using only full fingerprints. If two distinct full types (of the same old color) both supply the same local paired fingerprint in a v-card, either

- their b vectors differ by a nonzero function-field multiple of b_v; or
- their b vectors coincide, in which case the same local response forces the same t, and the same local diagonal forces their a vectors equal, so they were not distinct types after all.

Thus for two genuinely distinct full types ambiguity requires a nonzero difference b_i-b_j on the line of b_v. One may define a larger dependency graph by including every omitted type with this projective direction, provided the potentially conflicting full types survive in the card. If a unique full-type set is closed under that larger graph, it is certainly closed under the true supported-allocation obstruction graph. This test needs no actual surviving correspondence and no matching computation. The actual supported lists generally give a sharper test.

## 3. A recognized set with repeated full types can also be promoted if rigid

There is a complementary version that does not require unique full types in S. Let S be the union of **all occurrences** of some selected full fingerprint types, again leaving at least two vertices outside. Select retained cards by their omitted type outside S. Thus the choice of card occurrences is recognizable even when types repeat.

For each retained card require that every local supported list L_C(J) be either entirely within the selected types or entirely outside them. Then the actual set of S vertices in that card is recognized by precisely those local classes with lists inside S. No individual identity within S is yet needed. This condition can hold even when the selected types cannot be consistently separated into individual full labels in the global all-card refinement.

The induced old-colored graph on this recognized S is present unchanged in every retained card. If it is **color-rigid** (has only the identity old-color-preserving automorphism), canonically label it as follows: choose one fixed canonical representative of its old-colored isomorphism type, and identify each retained copy with that representative. The identification is unique because the colored automorphism group is trivial. This is an exact existence/canonization argument and may use exponential graph-isomorphism work in a naive implementation; no efficiency claim is needed. The common labeled S then serves as the persistent anchor set.

When S is a whole originally given color class, recognition as a set is immediate, and this is the familiar rigid-color peeling principle of [Weinstein 1975, Lemma 5](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf). The new sufficient recognition step here is that S can be an arbitrary spectral-type-selected subset of an old color or a union across several old colors, recognizable only on the retained cards by supported response allocations. We do not claim a new rigid-class peeling theorem in that earlier special case.

If the induced graph on S is not rigid, there may be incompatible choices of its automorphism in different cards. No independent label selection is justified by set recognition alone; the present argument deliberately stops short of that case.

## 4. Reduction to a complete colored deck of the complement

Use either of the preceding sufficient certificates to obtain a labeled anchor set S on every retained card. Write Y=V(G)-S, r=|Y|>=2.

On each retained card (which deletes precisely one y in Y), restrict to its surviving vertices of Y. Color each surviving hidden vertex by the tuple consisting of:

1. its old color;
2. its entire binary adjacency mask to the labeled S.

This tuple is exactly the restriction of a persistent full Y color, because all the S vertices are present in the retained cards and their labels are aligned. The retained cards run over all y in Y, with their original multiplicities, so they now give precisely the complete new colored vertex-deletion deck of G[Y]. No missing lower-order card is synthesized; each is obtained by a legitimate restriction of a supplied card.

The induced labeled S graph is already known. If r>=3 and the colored graph on Y can be reconstructed by any applicable theorem or certificate, its new colors supply the full incidence to S and therefore reconstruct G.

The case r=2 also has an elementary direct conclusion without invoking any order-two reconstruction conjecture. The two retained cards each contain S and one of the two Y sites, so together they determine the multiset of the two old colors and full incidence masks. The total number of edges of G is already known from its complete original deck at order m>=3. Subtract the known number of edges on S and the two incidence-mask weights; the remaining number is precisely the zero-or-one edge between the two hidden sites. This reconstructs G up to the harmless interchange of those sites. For r=1 the lone retained card need not supply the missing incidence mask, so the certificate deliberately requires at least two remaining vertices; no reconstruction claim for that terminal case is made from these data alone.

This reduction can be applied recursively. Each promoted set shrinks the hidden vertex count. Retain its labeled internal graph, old colors and incidence to previously promoted anchors (encoded in those old colors). The remaining hidden vertex colors append their incidences to the new anchors. Reconstruction at any later successful step therefore restores all previously promoted blocks consistently. The non-promoting refinement rounds of the preceding note can be interleaved with these order-reducing steps.

## 5. What this changes for the ordinary conjecture

The initial graph may have a completely uncolored ordinary deck, with no pendant forests, designated boundary, or prior partial reconstruction. Compute its full scalar fingerprints and supported allocation lists by the earlier unweighted identities, refine the colors if possible, and use the dependency/set-recognition tests on the resulting complete colored deck. If a sufficient promotion is found, we obtain genuine persistent labeled anchors in a complete *smaller* hidden deck. This may create many independent observation rows even when the original adjacency walk space was deficient.

This procedure is a partial route from ordinary decks to the multivariate machinery, rather than an assumption that anchors exist. An ambiguity that occurs only when another proposed anchor is itself deleted is harmless once both are promoted; this is a strict logical relaxation of requiring each anchor to be uniquely recognized in every other original card. Global all-card refinement might fail to make individual singleton colors even though a proper dependency-closed anchor set still passes. We do not assert that such a set always exists, that every graph reaches a reconstructible residual, or that all compatible allocation ambiguities are genuine nonisomorphisms.

## 6. Attribution and audit

[Weinstein, Reconstructing Colored Graphs, Pacific J. Math. 57 (1975)](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf), Lemma 5, Theorems 8–10, is the explicit prior work on reductions over complements of rigid or low-automorphism color classes. Earlier anchor methods such as [Farhadian, A Simple Explanation for the Reconstruction of Graphs, arXiv:1704.01454](https://arxiv.org/abs/1704.01454) use identifiable induced subgraphs and their attachments. [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) gives the paired deleted-walk identities; [Fuhlbrück–Köbler–Verbitsky–Zhukovskii, arXiv:2409.03690v2](https://arxiv.org/pdf/2409.03690) studies full vertex walk/closed-walk invariants and their decisiveness, and [Verbitsky–Zhukovskii ESA 2023](https://drops.dagstuhl.de/storage/00lipics/lipics-vol274-esa2023/LIPIcs.ESA.2023.100/LIPIcs.ESA.2023.100.pdf) uses walk-count canonical labels of full input graphs. [Arvind–Köbler–Verbitsky, arXiv:2406.09351](https://arxiv.org/pdf/2406.09351), concerns reconstructional color refinement in a weaker card model. The novel-purpose step explored here is identifying anchors only on the retained cards through supported exact spectral correspondences (and the resulting directed omitted-type dependency closure), then invoking the classical colored reduction. Bounded direct primary-source searches today did not establish an earlier exact formulation, and novelty remains uncertain.

Self-audit:
- Selected anchor sets are defined by whole full fingerprint types. Unique types have genuine multiplicity one; repeated types are selected in full for the rigid-set version, so discarded cards are recognizable by omitted type.
- A supported local list is a necessary relaxation and always contains the true full supplier. The singleton-label lemma uses capacity one explicitly; it never assumes a chosen matching is the actual matching.
- Dependency closure concerns only retained cards. No labels are inferred on dropped cards or arbitrary surviving sites.
- The rigid-set version uses rigidity of the recognized old-colored induced S, not merely uniqueness of its vertex set. Nontrivial anchor automorphism ambiguity is not ignored.
- After restriction, every one of the remaining Y deletion occurrences is still supplied exactly once; anchor incidence masks persist. The reconstruction of G[Y] may use the ordinary-derived multivariate transfer without preexisting forest labels.
- The two-site terminal case uses the original known edge count and both retained cards; the one-site case is not silently included.
- Earlier known rigid-color and anchor reductions are credited; this is an additional conditional recognition mechanism, not a resolution of the universal reconstruction conjecture. Keep on research pending independent review and consolidation.

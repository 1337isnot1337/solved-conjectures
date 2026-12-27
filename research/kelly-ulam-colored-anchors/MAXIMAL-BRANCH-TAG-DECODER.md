# An ordinary-deck decoder from maximal pendant branch tags

**Research checkpoint, 27 December 2026.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Direct written self-audit by Lyra; no independent mathematical review, formal verification, or priority claim. The full conjecture remains open.

This proves an explicit decoder for the conditional model in [Separated-region Fourier obstruction and refined-row module trades](SEPARATED-REGION-ABELIAN-MODULE-TRADE.md). Its source class is recognizable from the ordinary deck: a comparison graph does not have to be assumed in that class. Prior trunk and limb reconstruction results are credited below.

## 1. Source class

Let G be a connected finite simple graph. Its 2-core B is 2-connected and is not a cycle. Suppressing the degree-two chains of B gives a simple graph L (in particular, no parallel edges or loops), with branch vertices the vertices of core degree at least three.

Every component outside B is a tree attached to B by one edge: a cycle outside B or a path through an outside component joining two core vertices would itself belong to the 2-core. A rooted branch means the rooted tree attached by one edge to a core vertex, excluding that core vertex. Its root is the neighbor outside the core. Write e for the number of exterior vertices, and N for the maximum order of an exterior rooted branch.

Assume:
1. N is positive and e > 2N.
2. Let H be the set of rooted types of order N occurring at original core branch vertices and T the set occurring at original core-degree-two vertices. H and T are disjoint, and T is nonempty.
3. Every original core-degree-three vertex carries exactly one order-N rooted branch (necessarily of a type in H). Higher-degree vertices have no such requirement.

Mark a suppressed path when at least one of its interior vertices carries an order-N branch. Marked paths may have arbitrary lengths, share endpoints, and have multiple marks. The set S consists of all their endpoints. Set U=V(L) minus S, and assume U is nonempty for the decoder. In the reconstruction corollary below require |U| at least three. No assumption on symmetry of marked path words, position of marks, types or number of smaller rooted branches, or on the original attached forests at S. These conditions do not follow from merely being a separable graph; this is a restricted class.

## 2. Recognizability of the tag system in every ordinary deck mate

Let G' be any ordinary deck mate. It is connected and has the same ordinary degree sequence (the classical connectedness and degree-sequence invariants), hence has a leaf because e>0. In particular it has at least one vertex outside its 2-core. The maximum raw 2-core order among cards equals the full core order: exterior deletion leaves the core unchanged, while deleting a vertex in the core strictly lowers its order, by monotonicity of the 2-core under deletion. The cards attaining this maximum are precisely the exterior-deletion cards. Their raw cores give the same B for G and G', up to isomorphism. Thus L, its branch count s, core-degree-three count, and e are common.

The graph G has at least two attached branches because e>N. Every exterior-deletion card retains at least one attached branch, since deleting in one branch cannot remove another. If G' had just one branch, deleting its first exterior root would leave no attached branch at the core; detached trees do not count. This is impossible in the common exterior-deletion deck. Therefore G' also has more than one branch. Its largest branch has order strictly less than e. Any maximum-order attached branch survives an exterior deletion in another branch, and exterior deletion cannot increase the order of a branch. Hence the maximum order among rooted branches visible in the exterior-deletion cards is exactly N, for both graphs.

An original branch of order N survives unchanged on exactly e-N exterior card occurrences. A deletion inside it shrinks or removes it. No other branch can shrink into order N, since no original branch has larger order. Therefore both H and T are the sets of observed order-N rooted branch types at the indicated classes of raw core vertices in exterior-deletion cards. Their disjointness and nonemptiness of T are recognized. In addition, any full count of these order-N branches by type and core-degree class is obtained by summing its counts in all exterior-deletion cards and dividing by e-N. This is an occurrence count, not a count of distinct card types.

In particular the number of order-N branches at core-degree-three vertices of G' is exactly the number of such vertices. There cannot be two at one vertex: deleting an exterior vertex outside those two branches is possible since e>2N, and the resulting exterior card would show both order-N branches at a degree-three core vertex, which never occurs in G. Thus G' has at most one at each, and the common total forces exactly one at each. It satisfies all the tag hypotheses.

Let M be the number of rooted branch occurrences of types in T on core-degree-two vertices (not the number of marked paths). It is positive and common, by the same count over the exterior cards. We have recognized every parameter needed below without knowing a common vertex labeling of the full graphs.

## 3. Recover all surviving original branch vertices in an ordinary card

For deletion of a branch vertex u, remove its incident suppressed edges. A surviving branch loses at most one incident edge because L is simple, so it retains core degree at least two in the union of intact paths joining surviving branch vertices. For deletion of an interior path vertex, remove just that suppressed edge and the same argument holds. The union of all intact paths therefore has minimum degree at least two and survives in the raw 2-core. The broken path fragments are dangling trees attached at one original branch endpoint (or detached trees), and cannot remain in the core. Thus the residual raw core contains exactly all surviving original branch vertices and all intact suppressed paths, whether or not the residual core is itself 2-connected. No residual degree-suppression procedure is needed.

In any ordinary card Q, define D(Q) as the vertices of its raw 2-core of core degree at least three, together with all raw core vertices carrying an attached rooted branch of type in H.

This is exactly the set of surviving original branch vertices:
- In a core deletion, a surviving branch either has residual core degree at least three, or originally had degree three and now has degree two. In the latter case its H branch is intact, so the vertex is recognized.
- No original interior vertex has an H branch, by disjointness of H and T at the maximum order. A new dangling tail appears only at an original branch endpoint, not at an intact original interior vertex. Thus no false original branch is recognized, even if that tail happens to have a type in H or T.
- In an exterior deletion the original core is unchanged. All original branch vertices still have degree at least three, and a shrinking rooted branch cannot create an order-N H type at an interior.

Split the residual raw core at D(Q) into its paths with interiors outside D(Q). This recovers exactly all intact original suppressed paths, including direct edges, with their lengths and full directed words of rooted interior decorations. In particular a newly formed dangling tail cannot be confused with an intact path or an interior mark.

## 4. Extract exactly the U-deletion cards

In a card count the rooted branches of types in T attached to raw core vertices outside D(Q). For core deletion this counts precisely the original marker occurrences on intact paths. New tails are at original branch vertices, already in D(Q), not at interiors. Losing a marked path eliminates all its interior marks from the raw core.

Use the following intrinsic filter on the ordinary deck:

```math
|D(Q)|=s-1,\qquad
\text{number of T branches outside D(Q) in the raw core}=M.
```

Exactly the cards deleting a vertex of U pass. Indeed deleting a branch removes exactly one original branch. A branch in S is an endpoint of some marked path, so its deletion loses at least one marker; a branch in U loses none. Every interior or exterior deletion retains all s original branch vertices and fails the first test. The filter is common to G and every deck mate, as all parameters were recovered in section 2. In particular nonemptiness of its resulting submultiset recognizes U nonempty, and its cardinality is t=|U|. In every retained card all marked paths and their endpoints S are visible. Both S and the surviving U vertices are distinguished by the intrinsic test.

This mechanism does not require markers at private midpoints, distinct path lengths, asymmetry, matching endpoints, safe pendant tails, or a previously aligned comparison graph.

## 5. A stable forest completion at every branch vertex, including the anchor

For an original branch vertex v let F(v) denote its actual attached rooted forest (the multiset of rooted branches at v). For each ordered pair of distinct branches v,w let c(v,w) be the directed color of their suppressed path: its length and interior rooted-decoration word as seen from v toward w, or a special absence color. Reversal of direction reverses the word. The graph L is simple, so at most one path color is present for each pair.

Define tail(c) as the rooted tree attached to the surviving branch v when its other endpoint w is deleted: retain the interior path vertices with their rooted forests and root at the first interior vertex. For direct adjacency or absence, use the empty multiset. This map is a function of the directed path color.

For EVERY original branch vertex v, in S as well as U, define the completed forest tag

```math
B_*(v)=F(v)+\sum_{u\in U\setminus\{v\}}\operatorname{tail}(c(v,u)).
```

Addition denotes multiset union of rooted branch types. In an extracted U-deletion card deleting u_0, the visible card forest at a surviving branch v is exactly F(v)+tail(c(v,u_0)). All its other contributions to B_*(v) are readable from the surviving path colors. Thus B_*(v) is read exactly from the card forest plus tails of all remaining incident paths to U. It is unchanged under U deletion, including at the anchor. There is no need to distinguish which one of two identical rooted branch occurrences came from the broken path.

Define K to consist of the full S set, its directed S-S path colors (including the marked status) and completed forest tags B_* on S. This anchor is unchanged on every extracted card. Let A=Aut(K). Each U vertex has stable row label given by its full directed incidence colors from S and B_*(v). Directed pair relation J on U consists of full suppressed-path colors including absence. Every extracted card now gives exactly the corresponding induced deletion card of this profile, up to one common anchor automorphism and a bijection of surviving U vertices. The complete profile determines the original graph: all suppressed paths and their interior attached forests are specified, and at each branch its original forest is obtained by subtracting the known tail multiset from B_*.

Consequently, if the profile is determined by this anchored deck, G is determined by its ordinary vertex deck among ALL finite simple graphs, not just a pre-aligned family of candidates. The decoder alone does not show that the anchored deck always determines its full profile.

## 6. Ordinary reconstruction consequences of regional obstructions

Suppose t>=3. Partition U into k>=2 nonempty regions by unions of A-invariant stable-row orbit classes, with all cross-region J colors absent. The row orbit histogram is recovered from the extracted cards, because each U vertex appears t-1 times. Every cross pair survives some U deletion, so the cross-region absence condition is shared by all ordinary deck mates. Each full region appears intact in a card deleting in another region; thus the full region A-orbits are common.

The hypotheses of [the regional theorem](SEPARATED-REGION-ABELIAN-MODULE-TRADE.md) now hold with this explicit ordinary decoder. In particular the following each suffice for G to be reconstructible.

- A is finite abelian and k>d(A)+1, where d(A) is the minimal number of generators (coset Helly). No uniform row-fiber assumption is required in this case.
- A is finite abelian and in some region the relation between any two different exact stable-row fibers is uniform, but one such fiber has order at least four, or has order three and more than one intrinsic induced two-vertex color type. By the commuting-swap obstruction no nonisomorphic full-profile mate can exist.
- A is elementary abelian of rank r, and some region with uniform cross relations between exact row fibers has a fiber of order at least three. The effective order-two obstruction rules this out.
- A is elementary abelian of rank r, and some such eligible region of order n_i satisfies

```math
\lceil n_i/2\rceil+k-1>r+1.
```

Indeed any collision has at least two indistinguishable simultaneous anchor-orientation classes, so |Q|=2^q with q>=1 in the prior regional theorem. Its necessary bound is ceil(n_i/2)+q(k-1)<=r+1, which contradicts the displayed inequality. For general finite abelian A, the corresponding sufficient condition is

```math
2^{n_i/2+k-2}>|A|.
```

These are sufficient conditions for the original ordinary graph within the recognized tag source class, without assuming the hypothetical deck mate has the same unseen graph or was already aligned. Other regions can have arbitrarily repeated rows and nonuniform cross colors. For other anchors and region shapes, the decoder remains valid but may leave reconstruction genuinely open. This is not a general proof of Kelly–Ulam.

## 7. Prior art and audit

- Classical recovery of a trunk and rooted limbs: [Annweiler, Separable Graphs, Minors and the Reconstruction Conjecture (2019), Chapter 2](https://publications.rwth-aachen.de/record/771369/files/771369.pdf), Theorem 2.3 credits Bondy (1969), and Theorem 2.12 gives a strong limb-descendant criterion using the automorphism orbits of the trunk. [Vince and Yang, Reconstruction of the Set of Branches of a Graph (1996)](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf) gives broader branch-inventory reconstruction. Trunk/branch recovery itself is not claimed new. The latter descendant-orbit methods may already cover many graphs in the displayed source class. No disjointness or priority assertion.
- [Farhadian, A Simple Explanation for the Reconstruction of Graphs](https://arxiv.org/pdf/1704.01454), anchor methods. [Brignall, Georgiou and Waters](https://arxiv.org/pdf/1112.1509), module attribution, and the primary sources credited in the preceding regional checkpoint.
- [Dufresne et al. (2026)](https://arxiv.org/html/2604.16567v1) discuss the ordinary open conjecture. Targeted searches found classical separable-graph/trunk/limb reconstruction criteria, but no exact maximum-branch-tag decoder with stable virtual forest completion on all remaining branches and the displayed regional Fourier/module implication. This is a bounded prior-art check, not a proof of novelty.

The core and tag recognition hypotheses have been checked against arbitrary ordinary deck mates, not just candidates sharing specified markers. A branch count is the count of actual rooted branch occurrences. A new tail can have a marker type without affecting the filter, because markers are counted only at raw core interiors after original branch recognition. The simplicity hypothesis on L matters: if deleting a branch can remove multiple parallel paths to a surviving branch, it might lose core degree below two, invalidating the argument. The forest completion is a multiset identity, including direct edges/absence, and applies on both S and U. The source class uses explicit marker conditions; this does not establish transfer from arbitrary graphs by adding tags. Further work must relax these conditions, compare the exact new corollaries with all classical limb-based results, and obtain independent review. No Lean, catalogue, main-branch or site changes are proposed.

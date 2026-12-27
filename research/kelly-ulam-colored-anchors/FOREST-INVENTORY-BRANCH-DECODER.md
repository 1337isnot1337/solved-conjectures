# Forest-inventory decoder with monotone branch recognition

**Research checkpoint, 27 December 2026.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Written self-audit only, by Lyra. No independent mathematical review, formal verification, or priority claim. The general conjecture remains open.

This broadens [the maximal-branch-tag decoder](MAXIMAL-BRANCH-TAG-DECODER.md) in three ways: arbitrary attached forest multiplicities and sizes, overlapping rooted branch types at branch and interior vertices, and a loopless suppressed multigraph with a controlled loss of degree. It retains the stable anchor completion and the [regional obstructions](SEPARATED-REGION-ABELIAN-MODULE-TRADE.md).

## 1. Recover the complete marginal forest inventory

Let G be a connected finite simple graph with nonempty 2-core B. Let e be the number of vertices outside B. Assume e is at least three and at least two different vertices of B have nonempty attached forests. An attached rooted forest F(v) is the multiset of all branches at v, each branch rooted at its first vertex outside B and not including v. Write w(F) for the total number of exterior vertices in F. Disconnected components of a card that do not meet B are not included in this forest.

**Lemma.** B, e, and, for every vertex orbit O of Aut(B), the multiplicities of every entire forest type F among vertices of O are determined by the ordinary deck. The source hypotheses concerning e and the number of attachment sites hold for every deck mate.

**Proof.** The degree sequence is reconstructible, as is connectedness. Every deck mate has a leaf, hence has exterior vertices; it has the same nonempty 2-core B because the largest raw 2-core in the cards is precisely the original core. Deleting an exterior vertex preserves B. Deleting a core vertex strictly lowers the core order by monotonicity. Thus precisely the e exterior deletions are recognized by maximum core order; the full order and e are common. Transport the bare core of each such card to one representative B. The vertex orbit of a card vertex is independent of the choice of transport isomorphism.

At least one exterior card of G retains two nonempty attachment sites. If there are three or more sites, deletion affects at most one. If there are exactly two sites, one contains at least two exterior vertices since e is at least three. Delete a leaf at that site, retaining both sites. An exterior card of a graph with just one attachment site cannot have two. Consequently every mate has at least two sites, and every full attached forest has weight at most e-1.

Define h(O,F) as the number of original vertices in O with forest F. Include the empty forest. Let C(O,F) be the sum, over the e recognized exterior card occurrences, of the number of vertices in O with visible forest F. For forest types P and F define m(P,F) as the number of vertices of P whose deletion leaves F still attached at the original core root. Discard any detached components. This integer depends solely on the rooted forest type P, and is zero unless w(F) is strictly smaller than w(P). A vertex at a site with forest P has e-w(P) exterior deletions outside its forest, all of which preserve P. Each deletion inside its forest has exactly the transition just described. Therefore

```math
C(O,F)=(e-w(F))h(O,F)+\sum_{w(P)>w(F)}m(P,F)h(O,P).
```


There are finitely many forest types of weight at most e-1. Compute h in descending weight order, dividing each residual by the positive integer e-w(F). This is unique for every O. It recovers marginal inventories of joint forest multisets at each root, not just individual limb counts. It does not assign those forests to literal vertices within an orbit. This proves the lemma.

As a special case, for a chosen class of maximum-order N branch tags, the histogram h_j of core sites with j such tags satisfies C_j=(e-jN)h_j+(j+1)Nh_{j+1}. The entire-forest recursion avoids the zero diagonal at a site containing the whole exterior, and does not require e>2N or exactly one tag per site.

## 2. A multigraph source class recognizable from the deck

Now assume B is 2-connected and not a cycle. Suppress its degree-two paths to a loopless multigraph L, with branch set V(L). Each suppressed edge is a distinct path in B, and direct edges are allowed. All vertices of L have degree at least three, counting multiplicity. For distinct v,w let m_L(v,w) be their edge multiplicity. Assume

```math
m_L(v,w)\leq d_L(v)-2\quad(v\ne w).
```


In particular this holds for every simple suppressed graph. Call a branch v vulnerable if some deletion of a single core vertex other than v reduces its degree in the intact-path graph to two. Equivalently, d_L(v)=3 or there is a neighbor w with m_L(v,w)=d_L(v)-2. The equivalence follows because deleting an interior vertex loses one suppressed edge and deleting a branch w loses exactly m_L(v,w) edges at v. Degree-three vertices always have a neighbor whose deletion loses exactly one edge under the displayed assumption. Vulnerability is an invariant of the bare core, so the lemma gives the full inventory of forest types at vulnerable branches and at original degree-two interiors.

For rooted forests F,P, write F <= P when every rooted branch type occurs with at least its multiplicity in F in P. Let H be the upward closure under this multiset order of the forest types occurring at vulnerable branches. Assume no forest at an original core-degree-two interior lies in H. Equivalently, no vulnerable-branch forest is a submultiset of any original interior forest. If there are no vulnerable branches, H is empty. All these conditions are recognized from the common bare core and the marginal inventories, and hence hold for every deck mate.

Choose any set T of original interior forest types by a rule depending only on the common inventory. This may include the empty forest. Mark each suppressed path with at least one interior vertex whose complete forest belongs to T. Assume there is at least one marked path. Write M for the number of such marker vertices, s for the number of original branch vertices, S for the union of endpoints of marked paths, and U=V(L) minus S. The value M is known from the lemma; the actual adjacency of these marked paths need not be known in the full graph. There is no restriction on maximum order, tag overlaps, the number of branches in an attached forest, or on unmarked forest types.

## 3. The core-deletion filter

Apply the following procedure ONLY to the cards with raw core order strictly smaller than |B|. These are exactly the core-deletion cards. In such a card every surviving branch has degree at least two in the union of intact paths. Indeed a branch deletion loses at most d_L(v)-2 edges at any other branch v, and an interior deletion loses at most one edge at either endpoint. Hence the union of intact paths has minimum degree two. All of it is contained in the residual raw 2-core. Any remaining fragment of a broken path is a tree with at most one core attachment; its attached exterior forests do not create cycles. Every original exterior forest remains outside the core. Thus the residual raw core is exactly the intact-path union, and includes every surviving original branch.

Let D be the set of residual raw core vertices of degree at least three, together with those whose visible attached forest belongs to H. A surviving original branch of residual degree two must be vulnerable. Its original attached forest survives and its new visible forest is a multiset extension of that forest by zero or more broken-path tails. Since H is upward closed, it belongs to D. All other surviving branches belong to D by their degree. Every intact original interior has degree two and precisely its original forest: new tails attach only at surviving branch endpoints. Its forest is not in H, so it is not in D. Therefore D is exactly the original surviving branch set, even if some new tails have arbitrary marker types.

Split the remaining raw core at D into the intact paths with endpoints in D, permitting parallel paths. Each path's length and entire interior forest word are visible, up to reversal when orientation is reversed. Count the vertices outside D in the residual core whose forest belongs to T, counting each vertex once. The following component of the ordinary deck is intrinsic:

```math
|D|=s-1,\qquad
\#\{v\in V(\text{residual core})\setminus D:F(v)\in T\}=M.
```


The first condition holds exactly for branch deletions among the core-deletion cards. The second then holds exactly when no marked path was broken, since original markers on intact paths are unchanged and all lost-path interiors leave the raw core. Thus precisely the U-deletion cards pass. Their count is |U|, which we assume is at least three for the regional applications. All marked paths and their entire endpoint set S survive; S is read from each selected card. This avoids requiring H to stay absent at interiors under exterior pruning, because those cards are never used in this filter.

## 4. Stable completed profile with parallel paths

For distinct original branches v,w, let c(v,w) be the multiset of all directed path words from v to w. Each word records its length and the attached forest at every interior in order. Reversing v,w reverses every word. The empty multiset encodes absence. For each word with a nonempty interior, tail(word) is the one rooted tree at v that remains when w is deleted. It includes all interior forests. For a direct edge the tail is empty. Extend tail additively to a path-word multiset.

Define the completed forest at every branch, including S, by

```math
B_*(v)=F(v)+\sum_{u\in U\setminus\{v\}}\operatorname{tail}(c(v,u)).
```


If the card deletes u_0 in U, its forest at a surviving branch v is F(v)+tail(c(v,u_0)). All other summands in the completion are visible in the surviving intact paths. The completed forest is therefore unchanged in each selected deletion. This is a multiset identity, so identical new and old branches cause no ambiguity.

The full anchor K consists of S, all directed S-S path-word multisets, and all completed forests on S. With A=Aut(K), each U vertex has stable row given by its completed forest and its directed incidences to S. The pair relation on U consists of the full directed path-word multisets. This is an anchored deletion profile with arbitrary finite colors respecting reversal, as required by the regional theorem. The full profile reconstructs G by expanding paths and subtracting from each B_*(v) the tail multiset in its defining formula. No individual parallel-edge identifier is needed.

Every ordinary deck mate satisfies the same recognition hypotheses and yields the same extracted anchored deck. Thus any sufficient reconstruction criterion in [the earlier regional theorem](SEPARATED-REGION-ABELIAN-MODULE-TRADE.md) applies as an ordinary-graph reconstruction criterion in this broadened source class. In particular, for k>=2 regions determined by A-invariant row classes with no between-region paths, a collision is impossible if A is finite abelian and k>d(A)+1. It is also impossible if an eligible region has uniform pair colors between distinct exact row fibers and a fiber of order at least four (at least three for elementary abelian A), or if the corresponding regional size bound contradicts the order of A. These conditions concern the whole profile, not only the largest tag.

## 5. Strict enlargement of the tag hypotheses

An illustrative graph uses L obtained by joining two adjacent vertices a,b to the six endpoints of three disjoint edges. Subdivide only ab, and attach a single leaf at its interior. At the endpoints of two disjoint edges attach two leaves each, and at the endpoints of the third edge attach three leaves each. There are no other exterior vertices. The core is 2-connected, all six U vertices are vulnerable, and all their forests contain at least two copies of the singleton rooted tree. The only interior has one copy, so the multiset separation holds. Mark that interior's type. The anchor S={a,b} has order-two automorphism group, acting by swapping a,b. Its completed forests are empty. Two U row classes, of orders four and two, have no between-class paths; within the order-four class there is one exact row fiber of order four. The regional criterion therefore applies. The old maximal-tag condition fails as every exterior rooted branch has order one, of the same type at both branch and interior vertices. Annweiler's Theorem 2.12 does not apply directly because there are no limbs of order at least three including the attachment root.

The marginal forest inventories by bare-core orbit alone would not determine this example: put the two three-leaf forests on endpoints of different disjoint edges instead, leaving the same inventories but changing the number of suppressed edges joining two three-leaf sites. The decoder does not assume that competitor has the same hidden placement; it reads the regional no-cross-path condition from the selected deck. This illustration separates the two explicit decoder hypotheses, not all prior graph-reconstruction theorems. No claim that this individual example was previously open.

## 6. Audit and prior art

- [Bondy, On Ulam's conjecture for separable graphs (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf), Section 3, Theorem 2 and Corollaries 2.1–2.3: classical limb-inventory and separable graph reconstruction; the all-single-leaf situation leaves a trunk-automorphism problem. 
- [Annweiler, Separable Graphs, Minors and the Reconstruction Conjecture (2019)](https://publications.rwth-aachen.de/record/771369/files/771369.pdf), Chapter 2, Theorem 2.3 and Theorem 2.12 with its orbit-refined limb-descendant criterion; Problems 2.14 and 2.16 describe remaining trunk-orbit questions. The present inventory uses the entire forest sharing a root and gives an explicit triangular calculation of the common marginals. This step may follow from other established counting methods; no standalone novelty claim is made.
- [Vince and Yang, Reconstruction of the Set of Branches of a Graph (1996)](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf), broader pruned-center branch inventory. See the earlier decoder and regional checkpoint for anchor and Fourier references.
- Direct searches for trunk/limb reconstruction, pendant leaf attachment, and subsequent reconstruction papers on 27 December 2026 did not locate an exact monotone forest decoder with stable parallel-path completion and the regional obstruction. This is a bounded comparison, not an exhaustive novelty determination. A current primary-source reference for the open conjecture is [Reconstruction from connected triples (2026)](https://www.sciencedirect.com/science/article/abs/pii/S0012365X26000828).

Self-audit: all full forest types have weight <e by detectable multiple attachment sites; detached components are excluded from the transition; a common bare-core orbit is independent of the chosen isomorphism; exterior cards are used for the inventory and excluded from the core filter; multiset upward closure handles new tails of any type; retained path union survives only under the explicit multiplicity-degree bound; all marker tests count intact interiors and not branch tails. The pair color is the multiset of directed words, compatible with reversal and the existing regional argument. No independence, asymmetry, maximal-tag disjointness, or exact tag multiplicity is assumed. Restrictions on attachment sites, monotone separation, and multiplicity remain. No solution to the whole conjecture, no independent audit, no catalogue or main-branch claim.

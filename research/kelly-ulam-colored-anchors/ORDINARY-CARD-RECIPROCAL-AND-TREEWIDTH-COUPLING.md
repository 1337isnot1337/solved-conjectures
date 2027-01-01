# Reciprocal spectral filters and exact local coupling on interaction tree decompositions

1 January 2027. Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), continuation of the [two-deletion coupled polytope](ORDINARY-CARD-TWO-DELETION-COUPLED-POLYTOPE.md). We derive a reciprocal independently computable full-fingerprint test on each candidate correspondence cell, then replace the compactness condition for exact binary neighbor projections by a structural decomposition of the remaining local isomorphism constraints. This is a general family of finite certificates, not an unrestricted uniqueness theorem.

## 1. A reciprocal two-root transfer test

Keep the notation of the preceding note. The chosen actual card A0 omits v, and a candidate vertex j of A0 corresponds to omitted occurrence i of another actual card A_i. A candidate w in A_i represents v. In the double-card comparison C=A0−j, D=A_i−w, let a be the known j-neighbor vector in C, and c the known w-neighbor vector in D. Put R_i=(zI−A_i)^(-1), y_i=R_i 1, and let f_i be the full response numerator at the omitted occurrence i. The previous test computes T_ji=(f_i−P y_j)/f_v, where y=R0 1. For a true local correspondence k∈C ↔ l∈D, it predicts the full transfer to v at k by

    T_k = [(zI−D)^(-1)c]_l + (R0_kj/R0_jj) T_ji.

The missing-root transfer to j measured *inside A_i* is denoted L. If the full missing-j neighbor vector on A_i is a_new, then L=R_i a_new. In particular

    L_w = R_full[v,j]/R_full[j,j]
        = T_ji p0/p_i.

Deleting w from A_i, the same principal-resolvent deletion formula shows that

    [(zI−D)^(-1)(a_new)_{-w}]_l
         = L_l − (R_i[l,w]/R_i[w,w]) L_w.

In a true isomorphism of the double cards, (a_new)_{-w} corresponds to a in C. Thus the **reciprocal** prediction is

    L_l = [(zI−C)^(-1)a]_k
             + (R_i[l,w]/R_i[w,w]) T_ji p0/p_i.        (1)

Both sides are rational functions; the right side is computable for each individual candidate tuple (j,i,w,k,l) without any unknown matching or b. No diagonal resolvent is identically zero, since its leading term at infinity is 1/z. The implied full rooted numerator and deleted polynomial of k are now required to agree from *both* bordered-card descriptions:

    P y_k + f_v T_k = P y_i(l) + f_i L_l,
    p R0_kk + p0 T_k^2 = p R_i[l,l] + p_i L_l^2.       (2)

These follow by applying the Schur identities to the two roots separately. Each surviving signature from (2) must also belong to the full paired inventory and pass the original necessary tests. A cell failing either equality is impossible in any actual reconstruction. This adds a genuine reverse test using the fixed known vector a, not a choice of the missing-j neighbors in the second card.

For any two correspondence cells (k,l) and (k',l') in one branch, their predictions also give the necessary off-diagonal full-resolvent equality

    R0[k,k'] + (p0/p) T_k T_k'
          = R_i[l,l'] + (p_i/p) L_l L_l'.              (3)

It follows from the surviving block formula for the full inverse, not from mere uncolored adjacency compatibility. This can be an additional pair support filter in the decomposition below; all genuine isomorphisms of a genuine completion satisfy it. Optional filters can only remove branches or cells that cannot occur in a true completion.

## 2. Support components as endogenous local classes

For each retained triple (j,i,w), draw the bipartite graph of permitted cells (k,l), using the existing forward tests, reciprocal tests (1)–(2), and any verified additional necessary tests. A true correspondence is a perfect matching in this graph. Its components have left sets C_s and right sets D_s. If a vertex has no permitted cell, or a component has unequal cardinalities, discard the branch: no doubly stochastic intertwiner, let alone a perfect matching, can exist with that support. For a positive branch in the previous LP its normalized matrix N has row/column sums one and stays inside these components.

For each component list the finite set Pi_s of bijections C_s→D_s that use permitted cells and preserve all adjacency and nonadjacency *inside* C_s. One may impose (3) for the cell pairs internal to that class. Pi_s can be empty, in which case the branch is impossible for a true completion. These classes come from the actual ordinary deck, not from externally supplied labels.

For different s,t, two class bijections pi∈Pi_s and sigma∈Pi_t are compatible if every edge and nonedge of the C_s×C_t block is preserved in the D_s×D_t block. If (3) is imposed, also require it for their cross pairs. Define the undirected **interaction graph** J with these class indices as vertices; place an edge precisely when the compatibility relation for the pair is not universal. If a relation is empty, discard the branch. When using only adjacency compatibility, complete-to-complete or empty-to-empty cross blocks give no interaction edge, and matching singleton-dependent blocks often give no edge too. With the stronger resolvent test the graph can acquire additional edges; exactness below uses the interaction graph actually formed after all pair tests.

A choice of one bijection per class is a global permitted isomorphism C→D exactly if it satisfies all compatibility relations (where imposed, also the pair-resolvent tests). Internal edges are handled by the individual lists and every cross pair by its pair relation. Thus the obstruction separates into class variables with finite domains and explicitly known binary constraints.

## 3. An exact local LP lift on a tree decomposition

Consider any tree decomposition of J: a tree with bags of class indices, containing every class, some bag containing both endpoints of every J-edge, and the bags containing a fixed class forming a connected subtree. Isolated components can be joined by empty separators. At width t the largest bag has at most t+1 classes. For the branch weight u from the previous polytope, introduce nonnegative variables mu_{E,g}, one for each bag E and assignment g of one member of Pi_s to every s∈E satisfying all within-bag compatibility relations. Require

    sum_g mu_{E,g}=u

and for adjacent bags E,F require the marginals on their intersection to agree, for each assignment of the intersection. To tie this lift to its earlier matrix M, for any class s choose one bag containing it; for each permitted cell (k,l) in that component, impose

    M_kl = sum_{g in chosen bag: g(s)(k)=l} mu_{E,g}.   (4)

The sums are independent of the chosen bag whenever its intersection marginals are consistent: along the connected subtree of s, each separator contains s. These are all linear constraints. They can be added separately for retained branches with useful decompositions, without changing the previous full-type marginals across cards. Any true local isomorphism supplies a point mass on its bag assignments, so no actual deck mate is excluded.

**Local exactness lemma.** If u>0, the normalized M/u is a convex combination of actual global permitted isomorphism matrices C→D, using the chosen pair tests, for every feasible bag lift.

Proof. Divide all bag masses by u. Root the bag tree. Draw an assignment of the root bag from its normalized marginal. Inductively draw a child bag conditionally on the already chosen assignment on its separator, using the child's normalized probabilities divided by their separator mass. A separator with mass zero is never reached by a positive draw, because the two adjacent bag marginals agree. Inductively the distribution on every drawn bag is its prescribed marginal. The running-intersection condition means that all choices for any one class agree, even between nonadjacent bags. Every pair constraint of J is satisfied because it appears in a bag. Consequently every global assignment of positive probability gives a single actual isomorphism satisfying every test. Its matrix expectation agrees with M/u by (4). All domains are finite, hence this is a finite convex combination. No assumption about compactness of the uncolored C or D is used.

For a forest interaction graph one can take the class and adjacent-class pair marginals directly (edge bags, linked through singleton bags). An arbitrary width-t decomposition has at most (q!)^(t+1) domain assignments per bag if the class sizes are at most q. Thus for bounded q and t and a supplied decomposition of polynomially many bags this is a polynomial-size lift per branch, and the number of branches is polynomial. The width here belongs to the graph of *remaining non-universal alignment constraints*, not to the original graph, which can be dense and arbitrarily large. Large classes are also allowed with explicit lists, but the construction then need not be polynomial. Taking one bag containing all classes is formally exact but is no complexity advance and is not claimed as a reconstruction theorem.

## 4. Exact binary ordinary-deck projections without compactness

Use the coupled polytope with its shared linear spectral recurrence and full-type marginals, and apply the bag lift to each branch that is not certified by another exactness condition. The preceding theorem implies that at a binary projected b every positive normalized branch N satisfies N c=b_{-j}; in fact positive cell support respects both binary colors.

In a branch with the bag lift, the local exactness lemma represents N as a convex combination of actual isomorphisms. Because b_{-j} is binary, each isomorphism of positive probability must map c to b_{-j}, by coordinatewise extremality as in the prior compactness argument. Hence it extends to an isomorphism G_b−j≅A_i fixing the assigned root. This conclusion does not need C or D to be compact or amenable. The prior amenable-card and compact-double-card cases may still be used on other branches, avoiding needless lifts. If every positive branch satisfies at least one such exactness condition, the ordinary deck multiplicities follow from x's row/occurrence-column sums as before. Thus the binary projections are exactly ordinary-deck completions in this structural setting, including families of arbitrary graph order and unbounded number of alignment classes.

Unconditional sufficient reconstruction certificates remain: if the augmented LP fixes each coordinate or each twin-class neighbor count of b, all ordinary mates are isomorphic. If it does not, neither a fractional projection nor a binary projection in an uncertified branch is a counterexample. Universal uniqueness is still open.

## 5. Further necessary support refinement

For a positive branch at any feasible point, a normalized doubly stochastic intertwiner N has support in the permitted components. Hence it maps D-side class indicators to the corresponding C-side indicators, and its transpose maps back. For a vector d on D and c' on C with N d=c', N^T c'=d, symmetry and intertwining give the same pair of identities for D^r d and C^r c' for every r>=0. Also their norms agree because <Nd,c'>=<d,N^T c'>. The scalar variance identity over each row then forces equality of the two values at every positive support cell. At a binary global projection this applies in particular to the neighbor vectors c and b_{-j}. This is the familiar equitable / colored walk refinement mechanism and not an independent new color-refinement theorem. It gives safe additional support certificates: if known matched vector signatures distinguish all local vertices, N has to be a permutation. If not, class-level lift is a way to account for the remaining coupled permutations rather than wrongly declaring unequal labels persistent across arbitrary cards.

## 6. Audit and attribution

The principal-deletion and rank-one inverse identities are the same elementary algebra as in the prior spectral note; here they yield the reciprocal local filter and full-pair resolvent consistency. No estimate at a pole is used. The interaction graph is defined after matching tests, not inferred solely from adjacency density. Empty or unbalanced branches are discarded only by necessary conditions. Every local isomorphism imposes a consistent lift. The exactness proof glues finite bag distributions across a running-intersection tree; it does not claim pairwise consistency is sufficient for arbitrary cyclic graphs. At binary b the permutation decomposition respects colors due to the previously proved convex extremality; full ordinary deck multiplicities still use occurrence variables.

The bag gluing argument is a direct use of the standard junction-tree marginal consistency theorem (see Wainwright–Jordan, [Graphical Models, Exponential Families, and Variational Inference, 2008, Proposition 2.1](https://people.eecs.berkeley.edu/~jordan/sail/readings/wainwright-jordan-fnt.pdf)); we include its proof rather than claim novelty for it. [Graph isomorphism restricted by lists, TCS 2021](https://www.sciencedirect.com/science/article/pii/S0304397521000475) studies the general list-constrained isomorphism problem, including hardness in some bounded class cases; bounded class size alone here is not sufficient for a polynomial lift. The primary Arvind–Köbler–Rattan–Verbitsky and Arvind–Köbler–Verbitsky fractional/color refinement papers were cited and scoped in the previous note. Fresh bounded searches for list isomorphism, tree-decomposition marginal consistency, and two-card reconstruction did not verify this exact deck-induced reciprocal spectral coupling; prior priority is not certified. The flexibility of the decomposition is a structural means to make the full-card LP exact at binary projections, not a claim to solve general list isomorphism.

Self-audited partial research, no independent mathematical review or formal verification; general Kelly–Ulam open. Keep on research.

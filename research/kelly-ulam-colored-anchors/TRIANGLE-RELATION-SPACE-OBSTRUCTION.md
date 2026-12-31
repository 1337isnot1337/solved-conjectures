# Triangle sign tensors and the full-response linear relation space

31 December 2026. Partial research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This replaces the full quotient walk-rank assumption in the earlier chordal signed-support result with conditions on the response-function linear relation space. It works in the equitable case and in the cycle-first branch of the [non-equitable signed block analysis](SHORTEST-PINNED-PATH-LAYER-SEPARATION.md). General Kelly–Ulam remains open. Ordinary weighted counts are credited to [Rutz's earlier pinned Section 2](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex).

## 1. Symmetric triangle tensor

Suppose the ordinary equal-deck comparison has common singleton/pair response classes, a class-balanced adjacency discrepancy, and a common quotient/mixed decomposition A=[[C,M],[M^T,F]], B=[[C,M],[M^T,F']]. This applies directly when the equitable partition has been recognized, or after literal pair transposition by [mixed-block recognition](NON-EQUITABLE-MIXED-BLOCK-RECOGNITION.md) or the earlier rank-two reduction. Let H be the common signed-block off-diagonal support on m paired classes. Assume that the least changed simple cycle length is 3 and is cycle-first, meaning 3<h+2 where h is the least bad pinned walk length (infinite when there are no pins).

By the earlier [edge-local cycle theorem and first-obstruction argument](SHORTEST-PINNED-PATH-LAYER-SEPARATION.md), all mixed block contributions to a weighted ordinary triangle trace cancel by length, and for every paired edge ij in H,

    sum_k delta_ijk x_k=0,

where delta_ijk is the signed F' triangle product minus the F triangle product. Define delta=0 if i,j,k are not distinct or if they do not form an H triangle. The coefficient array delta is fully symmetric in its three indices, and the displayed equations hold at every ordered pair of indices (trivially when no edge). All values are constant, not rational functions of x.

Let

    Np = {v in R^m : sum_i v_i x_i(t) identically zero}

be the constant linear relation space of the full responses restricted to the paired classes. Let its dimension be b. The equations say that every one-index slice of delta is in Np. By symmetry this holds in all three tensor modes. If P is orthogonal projection onto Np, applying it in any of the tensor factors fixes the array, hence their product fixes it as well. It follows that delta belongs to the symmetric part of Np tensor Np tensor Np.

Choose a matrix W with b independent columns forming a basis of Np, and write w_i for its i-th coordinate row vector in R^b. These row vectors span R^b. The factorization just proved means there is a symmetric trilinear form phi on R^b with

    delta_ijk = phi(w_i,w_j,w_k).

Since the tensor vanishes at repeated indices,

    phi(w_i,w_i,v)=0    for every i and every v in R^b,      (1)

using the fact the coordinate rows span R^b. This small trilinear constraint has strong consequences independent of graph order.

## 2. Three general exclusion criteria

### 2.1 At most two response relations

If b<=2, choose b independent coordinate rows as a basis of R^b. Every triple of their basis directions repeats one (because at most two directions exist). Equation (1) and trilinearity show every coefficient of phi in that basis is zero. Hence delta=0, contradiction to the assumed changed triangle.

The condition b<=2 holds, in particular, when the full walk span has rank >=r−2 where r is the total number of distinct response classes, because in the full class-coordinate space there are exactly r minus that rank independent constant relations among the class response functions. Restricting to paired nodes cannot increase the relation dimension.

This covers arbitrary order without any full quotient walk-rank condition.

### 2.2 Basis support or square-span criterion

For any b, choose a coordinate-row basis w_i indexed by a subset B0 of b paired classes. If the underlying support H induced on B0 is triangle-free, then all phi basis triples with repeats vanish by (1), and the distinct triples vanish because they are not triangles of H. Thus phi is identically zero. Accordingly a *single* such coordinate basis excludes all changed triangles, even when the relation dimension is large. Equivalently any actual nonzero triangle discrepancy requires every coordinate basis of Np to contain all three vertices of a changed triangle.

Alternatively, if the symmetric rank-one matrices w_i w_i^T span the space of real symmetric b-by-b matrices, then (1), by linearity of the first two arguments as symmetric tensors, forces phi(u,v,w)=0 for all u,v,w. This is a linear-algebra criterion that depends only on the full response functions, not on H being sparse.

### 2.3 Three response relations: necessary disjoint supports and complete tripartite obstruction

Suppose b=3 and phi not zero. In a coordinate-row basis e_1,e_2,e_3, all repeated coefficients vanish; thus phi is a nonzero multiple of the symmetric xyz form, with only the six distinct-index basis coefficients nonzero. For a row w_i=(a,b0,c), equation (1) evaluated on each basis direction gives b0 c=a c=a b0=0. Every row is therefore zero or lies on exactly one of three independent coordinate axes. As a result the basis of Np given by these axes has three nonzero relation vectors of pairwise disjoint coordinate supports X,Y,Z.

For every i in X, j in Y, k in Z, phi(w_i,w_j,w_k) is nonzero. Hence *all* such triples are changed triangles, so H contains the complete tripartite graph on X,Y,Z as a subgraph (not necessarily induced). Each relation support has at least three vertices: a one-term relation is impossible because x_i is nonzero, and a two-term relation would have opposite coefficients by the common leading Laurent coefficient t^-1, then force equal response functions, excluded between classes. Thus H must contain K_(3,3,3).

In the equitable pair case every nonzero off-diagonal F entry has magnitude 1 (matching blocks only), so every changed triangle difference has magnitude exactly 2. Fixing j,k in two supports shows all nonzero row coefficients on the third axis have equal absolute value, and repeat for all axes. Each disjoint response relation now has equal-magnitude signed coefficients. Its leading Laurent coefficient requires equal numbers of plus and minus signs, so the support is even, and the two-vertex impossibility gives at least four vertices. Thus **the equitable case with b=3 requires K_(4,4,4)** in H if any changed triangle exists.

These are necessary structural obstructions, not assertions that such complete tripartite supports do realize equal ordinary decks.

## 3. Resulting reconstruction classes

If the binary cycle space of H is generated by its triangles (e.g. every chordal H has this property by recursively splitting along chords), a nontrivial cycle ratio implies a changed triangle. For an equitable singleton/pair response partition, already recognized on the ordinary deck, there are no mixed pins, so any minimum changed cycle is cycle-first. Under any criterion of §2, all triangles, hence all cycles, have ratio +1. Spanning-tree sign propagation gives a product of literal pair transpositions identifying the two graphs.

In particular every equitable response graph recognized on the ordinary deck with paired relation dimension <=2 and triangle-generated matching support is reconstructible, with no full quotient walk-rank assumption, graph-order limit, or bound on the discrepancy rank. For b=3 the forbidden K_(4,4,4) criterion suffices in the equitable case. For nonzero M after class-balanced recognition, the same triangle exclusions handle the cycle-first branch for such H, using the K_(3,3,3) variant when b=3. The complementary pinned-first branch is ruled out whenever the earlier [ordered layer moment criterion](SHORTEST-PINNED-PATH-LAYER-SEPARATION.md) holds (including pairwise disjoint mixed supports, or the stated pin moment inequality).

In the mixed case, cycle-first means h+2>3; if a bad first-branch triangle and a shortest pin excursion tie at length three, use the pinned-first proof, not this pure-cycle argument. The branch distinction is essential.

## 4. Audit and source scope

The relation space is over constant real coefficients and all equalities are identities of rational functions, not a pointwise null space at a chosen t. A zero tensor entry at a repeated index follows from the minimum changed simple-cycle expansion, not an assumption that the signed original graph has zero diagonal. There is no need to assert coordinate rows w_i distinct, since they only need span the relation space. The b=3 calculation uses a basis of coordinate rows, independent disjoint support axes derived from the repeated-index constraints, and only then the constant-magnitude sign difference supplied by genuine equitable matching blocks. For fractional signed entries in non-equitable comparisons we use only K_(3,3,3). Triangle generation refers to the binary cycle space; sign ratio along symmetric difference multiplies because each shared edge sign squares to one.

Source credit to Rutz's directly checked earlier weighted lemma and the classical signed switching cycle criterion (primary references in preceding files). The tensor step follows from the new edge-local moment identity; this is an independently derived partial argument, not a claim that no earlier related multilinear obstruction exists. The bounded source and prior-resolution records are in preceding proofs and #156. No independent mathematical review, formal verification or priority certification. General Kelly–Ulam, general signed cycles and difficult pins remain open. Keep on research.
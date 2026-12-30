# Integral trace-gap identity at high-invisibility mixed F4 omissions

30 December 2026. Structural partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For both F4 reflection cores 6e/5f and all remaining pure-leaf sizes, a mixed omission seeing exactly two invisible roots must satisfy an integral product identity linking the leaf midpoint gap, the visible quadratic trace and the signed Gram matrix on the opposite shore. This excludes every such high-invisibility omission in the unequal-leaf 6e branch when the total mixed-type cardinality is odd. In double-four 5f with nonzero midpoint coupling it forces distinct leaf diagonal eigenvalues and leaves only a small list of leaf graph patterns. This is not general reconstruction; self-audited only.

## 1. Integer midpoint coordinates

Keep the [leaf four-site bound](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md) and [double-four mixed-cycle bound](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md). The common invisible space is the orthogonal sum of disjoint-support L=span(f,g), R=span(l,k). Write

    m=||f||², n=||g||²,
    L0=||l||², K0=||k||², h=l^T k.

The first two are positive even leaf sizes, in the unresolved branches (2,4),(4,2),(4,4). The latter two are also even because both signed vectors annihilate ones. The midpoint F preserves the shores and D=f odot l+g odot k. In the indicated (not normalized) bases write

    F f=a f+b g,  F g=d f+c g,
    F l=alpha l+beta k,  F k=gamma l+delta k.

All eight coefficients are integers. For the leaf block, F equals A on the leaf-by-leaf submatrix, and f,g are disjoint pure signed vectors; evaluating the two actions at a site of a pure leaf with entry ±1 proves integrality. For R, F equals A on R-by-R as well. Evaluations on nonempty pure k show beta,delta integral; a mixed l±k evaluation then shows alpha,gamma integral. Symmetry gives bn=dm and the usual Gram symmetry of the R block. Set M=[[alpha,gamma],[beta,delta]], so tr(F_R)=alpha+delta.

The action of A=F-D/2 on the two shores has exact cross terms

    (Af)_R=-m l/2, (Ag)_R=-n k/2,
    (Au)_L= -(f (l^T u)+g (k^T u))/2 for u in R.

These remain valid when l,k are nonorthogonal.

## 2. Two visible roots impose the trace-gap identity

At a mixed row of type l+sigma k, sigma=±1, rescale the projected omitted vector u=P_K e_v by its harmless row sign so

    l^T u=1, k^T u=sigma.

Call the omission high if two simple invisible roots are unseen, i.e. b(v)=2 in the preceding cycle proofs. Each invisible eigenspace injects into each of the two shores by the invertible cross block. A doubled root would be visible at every active omission; at least two roots are visible because u in R cannot itself be an eigenvector. Consequently at a high omission all four invisible roots are simple, and the cyclic subspace of u has dimension exactly two. Let its two distinct roots have monic quadratic polynomial Z²-tau Z+nu. Then

    A²u-tau Au+nu u=0.

By symmetry of F, the R evaluations of F_R u are alpha+sigma beta and gamma+sigma delta, respectively, even in the nonorthogonal basis. Comparing the f and g coefficients in the L projection of the displayed quadratic relation yields

    tau = a+sigma d+alpha+sigma beta
        = c+sigma b+delta+sigma gamma.

Define the integer leaf gap

    Delta_sigma=a-c+sigma(d-b).

The equality immediately says

    alpha-delta+sigma(beta-gamma)=-Delta_sigma.

For the R projection of A²u, the return from its L component -(f+sigma g)/2 to R is (m l+sigma n k)/4. Thus

    (F_R²-tau F_R+nu I)u = -(m l+sigma n k)/4.

Cayley–Hamilton on the two-dimensional R block replaces F_R² by (alpha+delta)F_R-det(M)I. Take inner product with l-sigma k, which is perpendicular to u. Its inner product with F_R u is -Delta_sigma by the preceding L equation, so the result is precisely

    Delta_sigma (tau-alpha-delta)
      = [n K0-m L0+sigma(m-n) h]/4.       (1)

Both factors on the left are integers. The product is therefore an integer, not merely a real quadratic constraint.

There is an exact arithmetic formula for the quadratic constant as well. Let G be the Gram matrix [[L0,h],[h,K0]], e=(1,sigma)^T and E=M^T. In dual evaluations, the R quadratic equation reads

    (E²-tau E+nu I)e = -G (m, sigma n)^T/4.

Thus nu is found by either coordinate; in particular

    nu = -(m L0+sigma n h)/4 -(E²e)_1+tau(Ee)_1.

The second coordinate follows from the trace-gap relation and the first. The polynomial is a monic rational factor of the integer characteristic polynomial of A: its coefficients are rational by these exact equations, and its roots are eigenvalues of A. Gauss's lemma gives integer coefficients. Necessarily tau²-4nu>0 and the complementary two invisible roots are simple and distinct from these. These are useful exact filters, not an assertion that all coefficient tuples passing them are realizable by graphs.

## 3. Parity obstruction for unequal leaves

Suppose (m,n)=(4,2) or (2,4). The numerator on the right side of (1), divided by four, is respectively

    (K0-2 L0+sigma h)/2
    (2 K0-L0-sigma h)/2.

Because L0,K0 are even, either expression is nonintegral if h is odd. In 6e, h is the difference of the two mixed-type cardinalities: a mixed plus site contributes +1 to l^T k, a mixed minus site -1, and pure types zero, independent of the switching signs. Hence h is odd exactly when the total mixed-type cardinality is odd. No mixed type can then be high in an unequal-leaf 6e branch. Both must have b(v)<=1, and the [unequal-leaf quarter-turn theorem](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md) applies to every mixed omission, not just one.

This parity obstruction does not claim the same in 5f: there l is supported on the two mixed types only and is balanced, so its support size and h are even. Nor does it exclude a high omission in the equal-size four-by-four case.

## 4. Narrowed coupled double-four patterns

For m=n=4, symmetry makes b=d; denote this common coupling by j. Then (1) becomes

    (a-c)(tau-alpha-delta)=K0-L0.          (2)

For 5f the size P of the nonempty pure k type equals K0-L0, a positive even integer. Therefore at a high mixed omission a!=c and

    tau-alpha-delta=P/(a-c).

In a double-four coupled 5f branch j is ±1 by the mixed-cycle bound; precisely one mixed row type is high. Indeed both low would force zero coupling by the fixed full-degree contrast comparison, and both high would force equal Gram norms, impossible in 5f. At the other (low) mixed type there are exactly two actual four-cycles on the leaves and the induced leaf-union adjacency commutes with their permutation C.

If the cycles are pure, each leaf induces a circulant four-site graph and its original signed line has consecutive pairs of equal signs around the cycle. Its eigenvalue is 0 or -1: the two adjacent-neighbor contributions cancel, and the possible opposite edge contributes -1. Since a!=c, the only ordered possibilities are (0,-1) or (-1,0). In particular the leaf diagonal gap is ±1, and the visible trace gap in (2) has absolute value P.

If the cycles alternate between leaves, they exchange the two four-site induced graphs, which are therefore isomorphic. The graph induced on each leaf has its original balanced signed vector and the rotated signed vector from the other leaf as perpendicular eigenvectors (eigenvalues a,c in either order). It is regular: in the orthogonal basis of the two given sign vectors, ones, and the remaining balanced sign vector, the first two lines are invariant; symmetry leaves only a possible off-diagonal coupling between ones and the remaining balanced line. The diagonal adjacency is identically zero, while the latter coupling would make its diagonal entries different at the two signs. Hence it vanishes and ones is an eigenvector. The simple regular four-site graphs are the empty graph, a matching, a four-cycle and K4. Their balanced eigenvalue multisets are respectively (0,0,0), (1,-1,-1), (0,0,-2), (-1,-1,-1). Since a!=c, the only ordered pairs are

    (1,-1), (-1,1), (0,-2), (-2,0).

Thus the gap is ±2 and the trace gap has absolute value P/2. This leaves only a matching or four-cycle as the common induced leaf graph in the alternating case.

For 6e double-four, the right side of (2) is the difference of the two pure-type sizes. If they differ, any high mixed omission likewise forces a!=c. If they agree, (2) forces either a=c or tau=alpha+delta. These are necessary conditions independent of the sizes of the mixed supports or any unchanged exterior.

## 5. Audit and scope

The high hypothesis concerns two visible *invisible-space* roots, not merely a small rank empirically observed on one card. The quadratic holds exactly for the projected omitted direction because its spectral support contains two distinct roots. The coefficient matrices are unnormalized and their dual evaluation actions use the transpose by F symmetry, so no assumption of l,k orthogonality or equal leaf norms enters (1). The R return term retains the factors m,n from the actual signed norms. The integrality obstruction uses Gram parity only, not a guessed sign distribution. The coupled 5f specialization combines the already established low-mixed cycle theorem and the separate exact high polynomial; the enumerated four-vertex graphs classify the induced leaf structures, not graph orders or numerically checked cases. No sufficiency or complete solution claimed.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a) and prior [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited; retained proof unavailable. Renewed primary-source review included [Sciriha et al.](https://www.mdpi.com/2073-8994/13/9/1663) and [Sciriha common eigenvalue decks](https://doi.org/10.1016/j.laa.2008.06.033); no exact earlier mixed trace-gap result located in bounded search. [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed distinct-response proposal still has inaccessible full proof, no validity or priority conclusion. Both nonscalar reflection cores and the unrestricted conjecture remain open. Retain on research pending independent review.

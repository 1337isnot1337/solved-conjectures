# Reconstruction in the scalar-pencil branch of the maximal F4 signed core

28 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). If an ordinary-deck-aligned pair at full walk corank four has rank-four difference with Stanić's full eight-type F4 core and its full resolvent difference is a common scalar times the adjacency difference, then the two simple graphs are isomorphic. Arbitrary signed blowup sizes and arbitrary unchanged exterior are allowed, including repeated walk responses. The nonscalar F4 pencil and general Kelly–Ulam remain open. Self-audited only; no independent review, formal verification or priority claim.

**Erratum to the preceding F4/F5 pencil checkpoint:** the scalar-pencil identity gives anticommutation of D with the centered midpoint and a scalar sum of their squares. It does not in general make D^2 scalar. The prior scalar Gram deductions have been removed in the corrected [pencil file](RANK-FOUR-F4-F5-PENCILS.md). This proof instead derives the needed relation in the sparse case directly from midpoint invariance and integrality. The nonscalar pencil results and the F5 scalar exclusion by actual card cycles are unaffected.

## 1. Coordinates and repeated responses

Use the exact F4 row evaluations from the preceding pencil proof. The four independent signed columns f,h,k,g of K have eight nonempty types

    g, k, h-k, h, h+g, h+k, f, f+k.

Here a row named h-k is the coordinate tuple (0,1,-1,0) multiplied by the actual member's sign. Exterior rows are zero. Then

    D=f odot h - f odot g + k odot g,   T=E'-E=D/p,

where odot is uv^T+vu^T and p is a monic quadratic. Put X=supp f, Z=supp g, disjoint, each with even size at least two by orthogonality to ones. Denote a=||f||², d=||g||², e=f^T k and j=g^T h. Thus a,d are the respective two support sizes; e is the size of f+k, j the size of h+g, both positive. Also f perpendicular h,g and g perpendicular k. The pure f and pure g class sizes are a-e,d-j, both positive. We do not assume h perpendicular k in this scalar case.

Any K vector with a nonzero h or k coefficient meets at least three nonempty types. If exactly one is nonzero it meets the corresponding pure class and both h±k classes. If both are nonzero it meets the two pure classes and at least one h±k class. If both coefficients vanish it is in span(f,g), whose disjoint supports each meet two types. Thus a two-coordinate difference e_i-e_j can belong to K only within X if a=2 or within Z if d=2. In either such case the two sites have opposite signs since their column is orthogonal to ones. Equality of full walk response functions is equivalent to this two-coordinate difference belonging to K. This gives the complete possible repetition locations.

## 2. Midpoint invariance and the sparse constraint

Write F=(A+A')/2 and L=span(f,g). At every vertex v of either h+k or h-k type, f_v=g_v=0 and h_v,k_v are both nonzero. The row of D to X is h_v f, and to Z is k_v g, since these supports are disjoint and the other terms vanish there. Every entry is ±1 on the named support, so the corresponding entries of F are all 1/2. Because f,g have zero sums, (Ff)_v=(Fg)_v=0 at every such vertex.

Both Ff,Fg lie in K because F preserves K. A K vector vanishing on the two nonempty h±k types has coefficients on h,k zero, by the two independent evaluations. Therefore F preserves L, and by symmetry also its perpendicular complement.

Set h_0=h-(j/d)g, k_0=k-(e/a)f. These vectors are perpendicular to L. Expanding D gives the exact decomposition

    D=f odot h_0+k_0 odot g + c_0 f odot g,
    c_0=e/a+j/d-1.

The scalar-pencil inverse identity ([ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md), section 2) yields

    (F-t0 I)D + D(F-t0 I)=0

on K for some real t0. Since F preserves L and its orthogonal complement, its L-L block anticommutes in the same manner with the L-L block of D, which is c_0 f odot g. If c_0!=0, use the orthonormal basis f/sqrt(a),g/sqrt(d) of L. This block is a nonzero scalar times the matrix exchanging its two axes. A symmetric two-by-two matrix [[s,r],[r,t]] anticommutes with this exchange precisely when r=0 and s+t=0. Thus if c_0!=0, Ff is a scalar multiple of f and Fg a scalar multiple of g.

Now if a=2, then X consists of one pure f and one f+k site, with opposite signs, so e=1. We have

    D f=2h-g.

At any pure g vertex, Df is -g_v=±1 while f_v=0. If c_0!=0, the preceding conclusion Ff in span(f) would imply

    (Af)_v=(Ff-Df/2)_v=g_v/2,

impossible since A has integer entries and f is an integer column. Thus **if a=2, c_0=0**, which forces j/d=1/2 and the pure g size d-j=d/2. By symmetry, if d=2 then c_0=0 and the pure f size is a/2. This is a sparse-case relation derived without a scalar-D^2 assumption.

## 3. Card cycle constraints rule out both large supports

The scalar-pencil lemma gives two invisible full eigenvalues, each of multiplicity two, and simple invisible card eigenspaces at every active deletion. The [double-conjugator saturation lemma](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, depends only on this scalar-pencil setup at full rank in dimension four, not its original grid application. For every actual matched card permutation U,

    rank(U-U^T)<=4;
    if equality holds, K_v={w in K:w_v=0}
    is contained in range(U-U^T) on survivor coordinates.

Every row type other than v's own has evaluation direction not proportional to that at v. Therefore the union of supports of K_v includes all sites in the seven other types. If their total exceeds eight, rank skew four is impossible: at most two nonreal eigenvalue pairs of a permutation have total non-involutory support at most eight.

The paired local fingerprints and their full-line equation are as in [RANK-FOUR-NINE-TYPE-CORE.md](RANK-FOUR-NINE-TYPE-CORE.md), section 3. At a scalar-pencil deletion v, the changed paired support is exactly the nonzero sites of D_v. Compress an actual isomorphism permutation's cycles through unchanged paired points. If all slopes on the changed support are distinct, no compressed one- or two-cycle can occur: one would identify a changed point with itself, two would give two intersections of distinct full lines. Consequently every changed site is in an actual non-involutory cycle. This uses distinctness **only among changed sites**, not among compressed-away unchanged vertices. A rank-two skew permutation has at most four non-involutory sites.

Assume now a,d>=4. Omit a site v in h+k. Its D row is a signed copy of f+g, so the changed support X union Z has at least eight vertices, with all slopes distinct by section 1. Every changed site belongs to the non-involutory cycles. Thus rank skew must be four, and the total support exactly eight. But K_v contains in its union of supports every site in X,Z and in the pure h, pure k and h-k types, giving at least eleven. Saturation into eight sites is impossible. This excludes a,d>=4.

## 4. The mixed sparse/nonsparse case is impossible

Suppose a=2 and d>=4. By section 2, j=d/2 and the pure g type has size d/2>=2. The pure f and f+k types are singletons. Omit the pure f vertex v. Its D-row is a signed copy of h-g. The changed support comprises exactly the pure h type, the two h±k types, and the pure g type: h and g cancel on h+g. The size of this changed set Y is at least 1+1+1+2=5 and, because D annihilates ones and its nonzero entries have absolute value one, is even, hence at least six.

The only possible repeated full responses are in X; neither of those two sites is changed here. Thus the slopes on Y are distinct and every changed site is in a non-involutory actual card cycle. But the seven types other than pure f have total size at least

    1 (f+k) + d (Z) + 1 (pure h) + 1 (pure k)
      + 1 (h+k) + 1 (h-k) >=9.

By double-conjugator saturation rank skew cannot be four. Rank at most two gives at most four non-involutory sites, contradicting |Y|>=6. The case d=2,a>=4 is symmetric under exchanging f,g and h,k (the h-k row's sign can be absorbed into that type's signs). This excludes the mixed sparse/nonsparse case with no assumption on h,k Gram pairing.

## 5. Both sparse supports give a literal isomorphism

Only a=d=2 remains. Both X and Z are signed opposite pairs, disjoint. Their transpositions together are exactly the orthogonal involution Q which negates L=span(f,g) and fixes L^perp pointwise in the full coordinate space. Indeed reflection through the orthogonal complement of a signed two-site difference exchanges those two coordinates. This is a literal permutation fixing all other graph vertices.

Section 2 established F preserves L, hence Q F Q=F. Also e=j=1, a=d=2, so c_0=e/a+j/d-1=0. By the exact D decomposition there, D is entirely cross-block between L and L^perp. Consequently Q D Q=-D. Hence

    Q A Q=Q(F-D/2)Q=F+D/2=A'.

This proves graph isomorphism, including arbitrary exterior adjacency and any class sizes that may remain in the other types. Every possible support-size regime for the scalar F4 core has been covered.

## 6. Attribution and audit

The F4 signed projective classification and core come from [Stanić's accepted manuscript](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3 and Figure 1. The [ProofAtlas research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already credits the spectral-frame and permutation-spectral approaches; its retained full proof is inaccessible and the exact ordinary reconstruction conjecture remains open there. The current bounded direct primary-source review did not locate this exact F4 scalar branch result or an accepted general resolution. Priority is uncertain. No independent review/formal verification; keep on research.

Audit: the scalar-pencil inverse identity gives anticommutation, not scalar D^2; this correction has been incorporated explicitly. Midpoint cross entries equal 1/2 only where D entries are nonzero, and on the two h±k types this covers both entire f and g supports, so the invariance argument uses actual binary adjacencies. The L-L block anticommutes because F preserves both L and L^perp, not because D does. Integrality is of the individual adjacency times the signed integer f or g column. The row support argument treats all repeated-response possibilities; changed slopes need distinctness only within the changed support. The saturation uses K_v and the actual isomorphism permutation (not an arbitrary fingerprint matching). At the final sparse case the involution is a genuine coordinate permutation and both the midpoint and discrepancy identities hold on the full space, so graph isomorphism follows. This closes only scalar F4 at full-rank walk corank four; other branches remain open.

# Residual color lines and the exact switching obstruction

**27 December 2026, partial checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Uses the multivariate clean hidden-card data of [COLOR-PENCIL-TRANSFER.md](COLOR-PENCIL-TRANSFER.md), not an independently reviewed result or a general solution.

Important prior-art reconciliation: [Joseph M. Weinstein, Reconstructing Colored Graphs, Pacific J. Math. 57 (1975), 307–317](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf), Lemma 5 and Theorems 8–10, already gives reconstruction reductions using rigid color classes, classes with at most two automorphisms, and color classes of size at most three. In particular the abstract explicitly states the at-most-three-nodes-per-color result. We do **not** target or count the already established small-color-class reconstruction theorem. The following residual-space criterion has no bound on the actual sizes of the persistent color classes and gives a different exact description of the remaining multivariate transfer ambiguity.

## 1. A stronger elementary rank certificate

Retain the hidden adjacency A, diagonal class projections P_c, augmented binary observation V including every color indicator 1_c, and full paired response B(x)=V(D(x)-A)^{-1} from the preceding note. C is the matrix of coefficient rows of p(x)B(x), and C A=T is the known coefficient equation. Denote L=range C^T and K=ker C=L-perp.

In addition to the class-induced walk spaces from section 5 of the preceding note, L contains every individually color-restricted neighbor count

```math
P_c A 1_d .
```

Indeed let y_c=x_c^{-1} and write E=(I-D^{-1}A)^{-1}D^{-1} as a formal series in the y variables. Its degree-two part is D^{-1} A D^{-1}. The coefficient of y_d y_c in the row 1_d^T E is (P_c A 1_d)^T, including the case c=d. The earlier row selection fixes the start color, so no other endpoint color contributes to this particular degree-two coefficient. Every coefficient row of every row of B in this formal expansion lies in L: a vector in K annihilates the polynomial pB, hence B identically, hence all its formal coefficients. The class indicators themselves similarly occur in degree one.

This yields a direct lower bound by summing, over classes c, the dimensions of the spans of 1_c and the restricted neighbor counts P_c A 1_d. It may give full rank even if the class-induced graphs are not controllable, and can be combined with the earlier bounds. The use of neighbor counts and class spans is classical in color refinement and adjacency–degree moment methods; the key point here is their extraction inside the known coordinate-aligned pencil response.

## 2. Reduce the unknown part to its true invisible operator

Assume the known K is invariant under each P_c. This is an exact linear algebra test on the recovered C and color labels, not an automatic property of an arbitrary pencil. Then K decomposes as the orthogonal direct sum of its within-color subspaces K_c=P_c K. Since the P_c are symmetric, L is also invariant under each P_c.

Moreover K is A-invariant in **every** compatible realization. Indeed for h in K we have B(x)h identically zero, Vh=0 by the common-diagonal leading coefficient, and D(x)h belongs to K. From B A=B D-V it follows that B(x)Ah=0 identically. Thus Ah belongs to K. As A is symmetric, L is A-invariant too.

The actual restriction A_L to L is known from C A=T: for a row of C its image on right multiplication by A is the corresponding known row of T, and symmetry gives the action on the transpose; take a basis and use linearity. The projections restricted to L are known as well. In any orthonormal bases of L and K,

```math
p(x)=\det(D_L(x)-A_L)\det(D_K(x)-A_K).
```

The first factor is known, monic when all x_c=z, and nonzero. Therefore the remaining determinant p_K is known. This reduction is valid even when dim K is large, provided its color invariance is proved.

## 3. One invisible line per nonzero color: the only uncertainty is switching

Assume further dim K_c<=1 for each color, with no bound on the total number of such colors or the size of their ambient classes. For each nonzero K_c fix a unit vector u_c spanning it, with arbitrary but fixed orientation. It has zero coordinate sum because 1_c is an observation. The u_c are mutually orthogonal on disjoint supports. In this basis the unknown restriction is a real symmetric matrix S, and D_K(x) is the diagonal with one independent variable x_c for each residual color.

Consequently

```math
p_K(x)=\det(\operatorname{diag}(x_c)-S)
```

determines every corresponding principal minor of S, by taking the coefficient of the product of complementary variables with sign (-1)^{|J|} for the minor on J.

The classical principal-minor theorem of [Engel–Schneider 1980, Theorem 3.5](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs062.pdf) implies that any other real symmetric S' with these minors differs by a diagonal sign similarity. For clarity, the special symmetric case can be seen as follows. One- and two-dimensional minors give the diagonal values and absolute off-diagonal values. On the support graph of nonzero off-diagonals, every chordless simple cycle has its signed product determined by its principal minor: all other determinant permutations consist only of fixed points and transpositions, with known contributions; the two directed full cycles give twice the common cycle product with known sign. Cycles with chords split into smaller cycles, so equality of products on chordless cycles forces equality of sign products on all cycles. Choosing vertex signs along a spanning tree in each component then gives every edge sign ratio consistently. Isolated vertices cause no difficulty. This is a use of an earlier matrix theorem, not an original principal-minor result.

Thus the compatible restrictions have the form S'=Q S Q, Q diagonal entries q_c in {+1,-1}. Lift this to the full coordinate space by the orthogonal map

```math
U_Q=I-2\sum_{c:q_c=-1}u_c u_c^T.
```

It is identity on L, acts as Q on K, and preserves every original boundary incidence row as well as D. Any candidate A' with the same pencil data is U_Q A U_Q. In particular, if every nonzero K_c has a two-coordinate support, its unit vector is (e_i-e_j)/sqrt(2) up to sign, so each reflection is exactly a vertex transposition in that same persistent color. Then every compatible A' is color-preservingly isomorphic to A, yields the same boundary incidence under that isomorphism, and reconstructs the ordinary decorated graph. This argument also applies if there are many large color classes and many invisible lines, and does not require the earlier diagonal-rigidity criterion.

## 4. Binary feasibility and locked edges

More generally let s_c be the number of nonzero coordinates of u_c. A sign change on a nonzero S_cd with c!=d changes the corresponding off-diagonal color block by

```math
A'[c,d]-A[c,d]=-2S_{cd}u_c u_d^T .
```

All other parts of that block are fixed by the visible restriction. To flip this sign while remaining binary, every changed entry on the support rectangle must be +1 or -1. In particular the necessary condition is

```math
2|S_{cd}|\,|(u_c)_i|\,|(u_d)_j|=1
```

at every pair of nonzero support coordinates. Hence the absolute magnitudes of each unit vector must be uniform on its support, s_c and s_d must be even with equal numbers of each sign (their sums vanish), and |S_cd|=sqrt(s_c s_d)/2. This condition alone is not sufficient: the current binary block must have exactly the correct checkerboard of entries to be flipped. Equivalently the fixed visible part of this rectangle must have every entry 1/2, so adding either of the two rank-one terms is binary. This is an exact known-block test relative to any actual candidate. It concerns only S_cd nonzero; diagonal S_cc never changes.

Call an edge cd in the support graph **locked** if its sign cannot be flipped while leaving that block binary. Call the remaining nonzero off-diagonal edges free. Testing one candidate A with known L and residual S is enough: the alternative block either exists or does not independently for each unordered pair of colors. This is not a test based only on the magnitude necessary condition.

All binary candidates within the switching family are exactly those Q with q_c=q_d on every locked edge. The free-edge rectangles determine no further sign restrictions because they are disjoint between distinct class pairs; internal color blocks, diagonal entries, and original incidence to X are unchanged. The number of distinct labeled adjacency matrices in the family is

```math
2^{\kappa(T_{\rm locked})-\kappa(T)},
```

where T is the full nonzero off-diagonal support graph on residual colors and T_locked its spanning locked-edge subgraph (include isolated residual colors in both). Indeed the signs are constant on each locked component, and overall reversal on each component of T makes no change to any edge sign; these are exactly the redundancies.

A useful additional reconstruction criterion follows. In each component of T, suppose all residual colors with support size>2 lie in a single locked component, allowing zero or one such color without further restriction. For any binary candidate, reverse every gauge sign in a component of T if necessary to have all its size>2 residual colors unflipped. This leaves the same S'. Then U_Q is a product only of same-color coordinate transpositions, so every remaining binary candidate is isomorphic. This criterion permits larger supports and unbounded class sizes. If a component contains multiple locked components containing larger supports, we have only the stated finite ambiguity, not a general isomorphism claim.

### Exactness for the pencil measurements, not for the ordinary deck

Conversely, every binary candidate from this constrained switching family preserves all the paired pencil measurements from the preceding note. Indeed it has E'=U_Q E U_Q, identical p, and identical B since V annihilates K and the resolvent preserves L,K. For each full coordinate e_i its projection to K is contained in just the line for its own color, or is zero. Thus the diagonal E'_{ii}=E_{ii}, since sign switching leaves each diagonal of the residual resolvent unchanged. Consequently p_v=p E_vv is identical, and F_v=F-b_v b_v^T/E_vv is also identical under each corresponding deleted label. This proves exactness for the recovered p, B and paired p_v,F_v data, within the fixed color and coordinate model. It does **not** imply equality of the ordinary vertex-deleted graphs, which carry more information. There is no counterexample to the reconstruction conjecture asserted here.

## 5. An unbounded example outside the earlier rank criteria

For r>=4 cyclically ordered persistent colors, take four hidden vertices p_c,q_c,a_c,b_c in each color c. Use the following hidden edges and no other edges:

- Between consecutive colors c,c+1, put a perfect matching between {p_c,q_c} and {p_{c+1},q_{c+1}}, independently parallel or crossed.
- For distinct colors c,d, join a_c to a_d and to b_d, but never b_c to b_d.
- Join both p_c,q_c to a_{c+1}.

There are no within-color edges. Each class has size four, and the hidden graph is connected. Let V consist of observations constant on these classes, including all class indicators. The span of all pair differences p_c-q_c is D-invariant, A-invariant (the perfect matchings send differences to signed differences in neighboring colors; the common edges to a_{c+1} cancel), and annihilated by V. It is therefore contained in K.

For each color c, choose one nonconsecutive distinct color f. In its four coordinates, the three rows 1_c, P_c A 1_{c-1}, P_c A 1_f take the three distinct profiles on the pair, a, b:

```math
(1,1,0),\qquad(1,4,2),\qquad(1,1,1).
```

These are linearly independent. The preceding rank certificate gives all vectors constant on p_c,q_c and arbitrary on a_c,b_c, for every c. Their span has dimension 3r and is orthogonal to the pair-difference space of dimension r. Hence K is exactly that space. It satisfies the residual color-line theorem despite arbitrarily large total corank. The earlier diagonal-rigidity criterion fails: the residual basis rows are supported in individual residual coordinates, so their outer products span only the diagonal matrices in Sym(r).

This can be realized in the clean ordinary-card model with a boundary clique of r anchors carrying distinct nonempty forest types, and distinct incidence patterns constant on each color of size at least two among the anchors. Each hidden bare-core vertex then has total degree at least three and every hidden deletion is clean. This example illustrates strict improvement over the earlier linear-uniqueness criteria; it does not assert novelty of the family itself. The theorem does not impose a four-vertex bound on color classes.

## 6. Scope, prior art and audit

The prior partial-card paper of Weinstein cited at the start already handles many rigid or small color partitions; in particular it rules out treating size-two or size-three color classes as a new standalone discovery. [Kotek, arXiv:0905.1915v4](https://arxiv.org/pdf/0905.1915) discusses reconstruction of graph polynomials and colored invariants; [Lu, arXiv:2611.01838v1](https://arxiv.org/html/2611.01838v1) develops adjacency–degree operator lattices, including switching at index two. [Engel–Schneider 1980](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs062.pdf) is the principal-minor ingredient. The new-purpose step is combining recovered coordinate-aligned clean-card pencil data with its color-invariant invisible space, and distinguishing permutations from nonpermutation orthogonal switches and exact binary feasibility. The earlier sources and targeted searches do not establish priority of this combination; no exhaustive novelty determination is made.

Audit: the coefficient kernel is tested for every color projection; it is not assumed invariant merely because real rank is deficient. Its A-invariance derives from the known full B row identity. The factorization divides by a nonzero known polynomial, never by an eigenvalue at a singular evaluation. One residual line per color gives independent diagonal variables even when actual color classes have large size. Principal minors fix absolute values and all chordless cycle signs with classical sign switching, not absolute full matrix orientation. Binary feasibility is checked on each entire rectangle with its sign; off-diagonal block choices cannot alter any within-class diagonal. The count quotients only the sign redundancies of the support graph and is not asserted to count graph isomorphism classes. The exact converse preserves paired transfer measurements, not necessarily ordinary cards. No independent review or formalization; general Kelly–Ulam remains open. Keep on research.

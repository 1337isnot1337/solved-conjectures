# Nine signed row types force an active core of at most thirteen sites

28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This uses the established rank-four signed graph classification of Stanić and the deck-specific spectral lemma in [ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md). This reduces the maximal row-type branch of full-rank walk-corank-four ambiguity to four possible active support sizes, with arbitrary graph order and arbitrary unchanged exterior. It is not a solution of corank four or of the full conjecture. Written self-audit only; no independent review, formal verification or priority claim.

## 1. Statement and known signed-matrix classification

Let G,H be finite simple graphs with equal ordinary vertex-deleted decks, and align the deleted card occurrences as usual. Assume their common walk-invisible space K has dimension four, D=A_H-A_G has rank four, and its nonzero rows have nine distinct projective directions (rows proportional by nonzero scalars count as one type).

Then all full ordinary walk rows are distinct. After permuting row types and choosing a sign within each type, the types may be arranged in a complete 3-by-3 grid of nine nonempty classes X_ij. Let n_ij=|X_ij|. The only possible size arrays, up to row/column permutations and transposition, are:

- all nine entries 1 (active support size 9);
- one entry 3, the other eight 1 (size 11);
- one whole row or column of 2, all other entries 1 (size 12);
- four entries 2 in the exclusive-or of one selected row and one selected column (their intersection stays 1), all other entries 1 (size 13).

Every changed row has either four or six nonzero entries. Each matched deletion of an active vertex has exactly one compressed cycle on its changed sites; the six-site cycle has no unchanged-site migrants. These are necessary conditions only. No bound is asserted on the number of unchanged exterior vertices or on actual graph order.

We use the primary [Stanić manuscript, Characterization of signed graphs with rank at most four using star complements, Theorem 4.1, Corollary 4.2, Theorem 4.3 and Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272), accepted 31 July 2026, DOI [10.26493/1855-3974.3666.43a](https://doi.org/10.26493/1855-3974.3666.43a). The theorem classifies signed adjacency matrices of rank four, up to switching isomorphism, addition of twin vertices and isolated zeros, as either a rank-four induced subgraph of one of six connected maximal extensions F1,...,F6 or two nontrivial rank-two components. The maximal extension orders are 4,4,5,8,8,9 as shown in Figure 1. The disconnected case has only four projective row directions since each rank-two component is a signed rectangle. Thus nine directions means the full F6 core. We identify it algebraically without transcribing signs from the drawing.

Take

```math
\Omega=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix},
\qquad C=\Omega\otimes\Omega .
```

This is symmetric, zero-diagonal, ternary, rank four (Omega has rank two). It indexes a signed graph on a 3-by-3 grid: two distinct cells have nonzero entry exactly when their row indices and column indices both differ. This graph is connected (two cells sharing a row or column have a common neighbor with distinct indices). Its nine rows have distinct zero patterns: the zeros of row ij are precisely the union of row i and column j. Hence all nine projective directions are distinct. By the cited classification this signed graph is switching isomorphic to F6, since the other reduced cores have at most eight vertices and the disconnected case has at most four directions. It follows that our nine-type D has an exact representation

```math
D=P C P^T,\quad P_{u,ij}=\begin{cases}\sigma_u,&u\in X_{ij},\\0,&\text{otherwise},\end{cases}
\qquad \sigma_u\in\{+1,-1\}.
```

Here P is an n-by-9 signed indicator matrix, not a permutation. Isolated zero rows of D have zero rows of P. The representation absorbs the signed switching into the factors sigma, not into either original graph. Nonzero proportional ternary rows can only differ by a sign. The cited twin blowup and its switching isomorphism therefore give exactly this representation, even with arbitrarily many original vertices.

## 2. The quadratic constraint has one dimension, and all responses are distinct

Since rank(D)=dim K=4 and range(D) is contained in K, we have range(D)=K. Put L=1_3^perp in R^3. Since Omega has kernel span(1_3), range(C)=L tensor L. Because P has full column rank, K=P(L tensor L). Thus every vector in K is obtained by giving a real bilinear array on the nine grid cells and multiplying its entry in cell ij by sigma_u at each u in that cell; all exterior sites are zero.

For clarity choose any 3-by-2 matrix U whose columns are a basis of L. The three nonzero rows u_i of U are three distinct projective lines: if two rows were proportional, their sum-zero relation with the third row would imply rank(U)<=1. Therefore a basis of K is supplied by the four independent columns of P(U tensor U), and the coordinate evaluation on K at a site in class ij is, in this basis, sigma_u (u_i tensor u_j). In an orthonormal basis the projected coordinates are related to these by a common invertible linear transformation; the dimensions of spaces of quadratic forms vanishing on them are unchanged.

Consider any symmetric bilinear form on the four-dimensional tensor space, with quadratic polynomial Q. Its evaluation Q(a tensor b) is a homogeneous polynomial of bidegree (2,2) in the two coordinates of a and the two coordinates of b. If it vanishes at the nine grid types u_i tensor u_j, fix i: a homogeneous polynomial of degree two in two variables with three distinct real projective zeros is identically zero. Therefore Q(u_i tensor b)=0 for all b. Fix b and apply the same argument in a. We get Q(a tensor b)=0 for every a,b. The linear map taking Q to the polynomial Q(a tensor b) is surjective onto the 9-dimensional space of homogeneous polynomials of bidegree (2,2): each of the nine monomials a_r a_s b_t b_w is the image of a degree-two coordinate monomial of the tensor variables. Its domain has dimension 10, so its kernel has dimension one. (The familiar determinant of a 2-by-2 tensor matrix spans it.) Hence the frame space C of [ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) has dimension one. The actual D supplies a nonzero element of that space; the lemma applies.

Every nonzero K vector is nonzero on at least four distinct grid cells. To see this, write its bilinear evaluation a^T B b with B a nonzero 2-by-2 matrix. At most one u_i is in the left kernel of B, so at least two cell rows have a nonzero linear functional in b. Each such linear functional vanishes on at most one of the three distinct b lines, so has at least two nonzero cell entries. All cells are nonempty. Therefore no vector e_x-e_y for distinct graph vertices can belong to K. Equality of two full all-ones rational responses is equivalent to e_x-e_y in K (by their Laurent expansion), so every full response lambda_x is distinct, including exterior vertices.

The [quadratic pencil lemma](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) now implies both full invisible restrictions have exactly two eigenvalues each of multiplicity two, and for every active omitted v its true matched card isomorphism P_v has at most two nonreal eigenvalue pairs. Every nonzero active D row corresponds to a nonzero projected coordinate since D|K is invertible. We distinguish P_v from the signed indicator P used to represent D.

## 3. Each affected card must have a single compressed cycle

For v in cell ij, write Y_v for the union of the four cells with row index different from i and column index different from j. These are precisely the nonzero entries of the v row of D. The subspace of K supported on Y_v is one-dimensional: a bilinear matrix B must vanish on the entire i-row and j-column of the grid, so u_i^T B=0 and B u_j=0, because the other lines span R². These two conditions restrict B to a scalar multiple of the outer product of the two perpendicular directions, a one-dimensional space. The nonzero row D_v belongs to this space.

The pencil lemma gives E'-E=h(z)D for full resolvents, with h nonzero. Recall the paired card coordinates from [RANK-TWO-LINE-INTERSECTION-CYCLES.md](RANK-TWO-LINE-INTERSECTION-CYCLES.md) and the ordinary proof: for v omitted, put a_v=E_vv, s_u=lambda_u/lambda_v, t_u=E_vu/a_v. Then the old local paired coordinates are

```math
r_u=s_u-t_u,\quad w_u=a_u/a_v+s_u^2-2s_ut_u .
```

The new pair uses t'_u=t_u+h D_vu/a_v. They are invariants of the v-deleted graph at u and lie on a fixed line w=2s_u r+a_u/a_v-s_u² for that full vertex. Thus outside Y_v the paired coordinates are unchanged, whereas on Y_v each old/new pair differs. All these lines have distinct slopes since full responses are distinct.

For an actual old-to-new permutation P_v supplied by the matched deletion, compress each cycle meeting Y_v through intermediate unchanged paired points. Each compressed cycle still matches a site's old point to the successor's new point, because every intermediary old and new point coincide. A one-cycle is impossible since its site changes, and a two-cycle is impossible since distinct full lines intersect at at most one point. Summing differences in r around a compressed cycle gives the sum of its D_vu signs equal to zero; hence it has even length at least four. Summing differences in w around that same cycle gives

```math
\sum_{u\text{ in cycle}}D_{vu}\lambda_u=0.
```

The restriction of D_v to that cycle, extended by zero elsewhere, is therefore a nonzero vector in K supported on Y_v. Disjoint compressed cycles give independent vectors with disjoint supports. The dimension-one result forces exactly one compressed cycle containing all Y_v. It is contained in a single actual permutation cycle. The at-most-two-nonreal-pair bound on P_v implies actual cycle length at most six, since a cycle of length ell contributes floor((ell-1)/2) pairs. Consequently |Y_v|=4 or 6. If |Y_v|=6 then the actual cycle has length exactly six on those changed sites, so no migrants and every other actual permutation cycle is an involution or fixed point. If |Y_v|=4 we do not assert that all migrants or other nonreal cycles are excluded.

## 4. Exact possible size arrays

For each cell ij, |Y_v| is independent of the chosen v in that cell. It equals the sum of the four n_kl lying in the complementary 2-by-2 subgrid. By the previous section all nine 2-by-2 subgrid sums are 4 or 6. Each n_kl occurs in four such sums. Thus

```math
4\sum_{k,l}n_{kl}\le9\cdot6,qquad \sum_{k,l}n_{kl}\le13.
```

All n_kl are positive integers. A single entry cannot exceed 3, because any 2-by-2 sum containing it must include three other positive entries and be at most six. Also two entries 3 cannot coexist: any two distinct cells belong to some 2-by-2 subgrid, whose sum would be at least eight. Every 2-by-2 sum is even. Let e_ij be the indicator that n_ij is even. Over F_2 the vanishing of all 2-by-2 sums of e implies e_ij=alpha_i+beta_j (take first row and column; the relation is exactly e_ij+e_i1+e_1j+e_11=0).

Since the total extra above nine is at most four, the number of even entries is at most four. If alpha has a ones and beta b ones, their exclusive-or grid has 3a+3b-2ab ones. For integers a,b between zero and three, the possibilities not exceeding four are 0,3,4. More explicitly:
- 0: all entries odd and hence 1 or 3, with at most one 3.
- 3: the pattern is a complete row or column (complementing both alpha and beta leaves e unchanged). All even entries must be 2; there is insufficient extra budget for a 3 elsewhere.
- 4: up to complementing both, a=b=1. The pattern is the exclusive-or of one row and one column. All other entries are 1, as the four even entries exhaust the extra budget.

This proves the necessary four size patterns (9,11,12,13), without enumeration of graphs of fixed total order. These patterns each satisfy the numeric subgrid conditions, but that is not enough to be a deck mate.

## 5. A further degree- and sign-array constraint

For each possible full degree d, let eta^d_ij=sum of sigma_u over u in X_ij of full degree d. These 3-by-3 arrays must be additively separable:

```math
\eta^d_{ij}=a^d_i+b^d_j.
```

Indeed matched ordinary decks give equal full degree at each label. For every omitted site v, the old/new local degree histograms agree. The only changed local degrees are at Y_v, where old degree is g_u-(1-D_vu)/2 and new degree is g_u-(1+D_vu)/2. If h_d is the sum of the D_vu signs at full degree d, cancelling unchanged vertices and comparing local degree counts gives h_d-h_(d+1)=0. Finitely supported sequences force h_d=0 for all d. Therefore D annihilates every full degree indicator. From D=P C P^T and P injective we obtain C eta^d=0. Since C=Omega tensor Omega, its kernel consists of arrays of the form a_i+b_j: they are all in the kernel because Omega annihilates ones, and their space has dimension 5 equal to nullity(C). Summing over d gives the analogous additive separability for the total signed cell imbalances.

This is an exact additional condition, not an assumption that each signed cell is itself balanced. The rank-four core has nine types, and the coefficient matrix C is singular, so D1=0 does not imply individual cell balance.

## 6. Attribution, scope and audit

Stanić's [primary accepted manuscript](https://amc-journal.eu/index.php/amc/article/download/3666/2272) gives the signed-matrix reduction; Theorem 4.3 explicitly includes the disconnected two-rank-two case, and Figure 1 identifies the six connected maximal reduced cores. We derive the nine-type grid model by recognizing the unique nine-vertex maximal extension, not claiming the classification as novel. The [ProofAtlas graph-reconstruction research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits the quadratic-frame and higher-rank ambiguity directions, with the latter open/audit-sensitive; its full source remains inaccessible. We found no accepted ordinary-deck result giving this specific maximal row-type finite-active-core restriction in today's bounded primary checks. Priority is uncertain.

Audit: nonzero original rows up to proportionality equal signs only (ternary); all sign changes are in D's factor representation, not graph isomorphisms of G,H. The tensor basis for K uses injectivity of P, rank equality, and the actual rank-four core. Its projective evaluation argument is invariant under changing basis. The degree-(2,2) polynomial implication requires three *distinct* projective lines in each factor (proved). The K support lower bound excludes any repeated full response, no genericity assumption. The one-dimensional support property requires vanishing at all sites of the selected row and column, supplied by nonempty cells. Paired-point compression uses genuine card isomorphisms only, and independent weighted-cycle sign vectors are indeed in K by the Laurent response identity. The upper bound is on the length of the actual cycle; we do not assert four-site cycles have no migrants. The size pattern calculation uses all subgrids, not the order of the full graph. The signed-degree constraint uses exact equality of local degree histograms, not just the global degree multiset. This leaves all four size patterns, smaller signed cores and rank-two alternatives unresolved. No independent review or formal verification. Keep on research.

# Edge-local signed cycle moments from an ordinary graph deck

31 December 2026. Research continuation for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This is a proposed structural partial theorem at arbitrary graph order and arbitrary discrepancy rank, extending [equitable pair reconstruction](EQUITABLE-PAIR-CLASSES-SIGNED-CYCLE-RECONSTRUCTION.md). General reconstruction remains open. The input and positive-weighted homomorphism count identities used below are from Leandre Rutz's [28 December primary TeX, pinned](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), Section 2. No reliance on his claimed general distinct-row theorem, no new distinct-only claim.

## 1. Setup and main result

Let a graph G have only singleton and size-two full response classes for x=(tI-A)^(-1)1. Write m for the number of size-two classes, s for singletons, n=2m+s>=3, and r=m+s. Assume either:

- all response classes are pairs and the response partition is equitable; or
- the walk span has dimension r (the number of distinct full responses).

The second condition permits singletons, an arbitrary number of invisible pair directions, and is sufficient because the walk span is contained in the class-constant space S of dimension r. Equality of the dimensions makes the spaces equal, so S is invariant and A on S is known from the sequence A^k 1. For equal ordinary decks, actual omission alignment gives exactly the same x and all walk vectors by Rutz's input lemma. Thus this recognition and common action also hold for every mate. In the first condition, equitability and the common action follow instead from the weighted variance proof in the preceding file (with n=2r).

In the orthonormal class-constant and signed-pair bases, therefore, A=C ⊕ F and A'=C ⊕ F' with common C. The m-by-m symmetric matrices F,F' have identical diagonals, and each off-diagonal is zero for empty/full pair blocks or ±1 for matching blocks. Singleton-to-pair connections make no contribution to F by equitability. Let H be the common simple matching-block support.

Suppose any simple cycle has different edge-sign products in F,F'. Let L be the minimum length of such a cycle, 3<=L<=m. Write delta_K for the sign product in F' minus that in F, for an unoriented L-cycle K (zero if unchanged). Every changed L-cycle is chordless, since a chord would split it into shorter cycles whose product recovers the original sign.

**Edge-local theorem.** For every edge ij of H and every symmetric polynomial P of total degree at most s in L−2 variables, with coefficients over the rational function field Q(t), the ordinary deck forces

    sum_(K contains edge ij) delta_K [product_(k in K−{i,j}) x_k]
                            P((x_k)_(k in K−{i,j})) = 0.         (1)

Here the nodes x_k are the distinct responses of the m paired classes. For s=0 take P=1. These are individual *edge* equations on minimum-length changed cycles, not merely aggregate graph or vertex incidence equations. In particular no assumptions on linear independence of cycle incidence vectors or on the size of H are needed for (1).

## 2. Weighted trace proof with a degree-budget interpolation

For positive integers a,b, assign the first two adjacent positions of an L-cycle exponents a,b. At all its other positions assign positive exponents 1 plus the exponents of a monomial of P. The total is at most a+b+L−2+s. Rutz's weighted homomorphism identity gives equality whenever a+b<=2m−L+1, since the total is then <=2m+s−1<n. Linear combinations, with the same rational coefficients for both graphs, give the corresponding equality for the symmetric polynomial P.

Each weighted homomorphism count is a trace of alternating diagonal power matrices and A. The diagonal matrices respect S and the signed-pair space; the common C trace cancels. In the remaining F trace, any sequence of L steps with a repeated vertex has the same sign product in both graphs: a closed walk splits into closed walks on shorter simple cycles, backtracks and possible diagonal one-step loops; the first have equal sign products by minimum L, the others equal edge squares or equal diagonals. A sequence containing a zero edge contributes zero in both. Thus only simple changed L-cycles remain.

For fixed first two vertices i,j define T_ij to be the left-hand side of (1), and set it zero at the diagonal and nonedges. Given edge ij in a simple unoriented cycle, precisely one orientation starting i,j contributes; all interior exponents have been combined into P symmetric, so T_ij=T_ji. The trace identity becomes

    (x^a)^T T x^b = 0  for a,b>=1, a+b<=2m−L+1.             (2)

The powers in (2) are on the m paired-class nodes only. Let V_ia=x_i^a, a=1,...,m. This square matrix is invertible because the x_i are pairwise distinct nonzero rational functions. Put B=V^T T V. Its only potentially nonzero coefficients B_ab have a+b>=2m−L+2, i.e. (m−a)+(m−b)<=L−2.

Let w_a denote column a of V^(-T), with w_a(i)= coefficient of u^(a−1) in the Lagrange polynomial

    L_i(u) = product_(j != i)(u−x_j)/(x_i−x_j)

divided by x_i. Indeed the inverse of V interpolates the vector values divided by x_i in the basis 1,u,...,u^(m−1). In particular w_m(i) is nonzero. The ratio w_a(i)/w_m(i) is (−1)^(m−a) times the elementary symmetric polynomial of degree m−a in all nodes except x_i. By the elementary identity

    e_d(all except x_i) = sum_(h=0)^d (−x_i)^h e_(d−h)(all),

this ratio is a fixed polynomial in x_i of degree at most m−a, with coefficients independent of i. Since T=V^(-T) B V^(-1), there is a symmetric polynomial R(u,v) over Q(t) of total degree at most L−2 such that

    T_ij = w_m(i) w_m(j) R(x_i,x_j).                          (3)

The zero diagonal of T gives R(x_i,x_i)=0 for all m distinct nodes. Because degree R(u,u)<=L−2<m, this univariate polynomial is identically zero. Hence R is divisible by u−v. Symmetry in characteristic zero gives divisibility by (u−v)^2 (the quotient by u−v is antisymmetric and also vanishes on the diagonal).

For L=3 the degree bound already forces R=0. For L>=4 write R=(u−v)^2 Z(u,v), where deg Z<=L−4. Choose **one actual changed L-cycle**, which is chordless. Within its vertex set every vertex i has precisely L−3 nonneighbors j besides itself. For each such pair T_ij=0 by the support condition and (3) forces Z(x_i,x_j)=0. This gives L−3 distinct roots of Z(x_i,v), whose degree is at most L−4. Thus it vanishes identically. Repeating for all L vertices of the chosen cycle gives L distinct roots in u for each coefficient of Z(u,v), whose degree is at most L−4. Consequently Z=0, R=0, T=0. This proves (1).

The argument uses the strict ordinary deck exponent budget, not label access or a marked deck. It uses **only the nonedges within one shortest changed chordless cycle** to force the polynomial to vanish; it is not assuming all m-by-m matrices can be recovered from the truncated bilinear moment block.

## 3. Reconstruction consequences without order bounds

The preceding file's vertex incidence and rational-pencil conditions may be combined with (1). Several simple sufficient conditions follow directly.

### 3.1 Independent edge-weighted cycle functions

For every L, form columns indexed by chordless L-cycles K with rows indexed by edges ij of H, the entry zero unless ij belongs to K, otherwise product_(k in K−{i,j}) x_k. If for every L these columns are independent over Q (as vectors of rational functions), (1) with P=1 forces every delta to vanish. It also suffices to have independence after appending the earlier vertex-incidence or diagonal-pencil rows. A stronger easy-to-check sufficient property is that every nonempty family of same-length chordless cycles has an edge contained in only one member.

All cycle products agreeing implies literal isomorphism: choose a sign on one paired class per component of H and propagate along a spanning tree to realize all edge sign ratios, using every cycle product equality to verify nontree edges. Negating that signed basis direction while fixing its class constant direction is exactly a pair transposition. The common quotient and all singleton edges are preserved.

### 3.2 Chordal matching support and linearly independent full response functions

If H is chordal, any cycle sign products are determined by those on triangles (split along chords inductively). In particular the minimum differing length, if any, is 3. Equation (1) becomes

    sum_(k common neighbor of i,j) delta_(ijk) x_k = 0.        (4)

If the response functions on common neighbors of each edge are linearly independent over Q, each triangle sign is identical. In particular, **full walk rank equal to the number of response classes implies ordinary reconstruction for every graph in this setup with chordal H**, with no clique-size, order or discrepancy-rank restriction. The functions x_i for different classes are linearly independent over Q under that rank condition: if a rational linear combination with constant coefficients were zero, expand at infinity to get that the coefficient vector annihilates every walk vector on the classes; these span the entire class-constant space.

Full independence can be weakened to no equal sums of distinct disjoint subsets on every common-neighbor set of an edge (only coefficients 0,±2 occur in (4)). One can use an elimination order and require the corresponding condition on the later common-neighbor sets only: choose the first vertex in any differing triangle, so earlier third vertices contribute zero.

### 3.3 Any matching support with sufficient singleton separation

Suppose the setup uses the full-walk-rank hypothesis and s>=floor((m−2)^2/4) for m>=3. If some shortest changed cycle K has length L and edge ij, choose

    p(u) = product_(h paired class outside K)(u−x_h),
    P(u_1,...,u_(L−2)) = product_(j=1)^(L−2) p(u_j).

This symmetric polynomial has degree (L−2)(m−L)<=floor((m−2)^2/4)<=s, so (1) applies. All cycles through ij with any interior vertex outside K vanish. A changed L-cycle using the same vertex set as K must be K itself: the induced subgraph of a chordless cycle has just its cycle edges. The contribution of K is nonzero, since its delta is nonzero and all x nodes are distinct and nonzero. Contradiction. This proves reconstructibility for arbitrary H under the stated structural singleton supply (or with the smaller s bound for the possible shortest changed lengths). If m<=2 there are no simple cycles, and sign propagation alone suffices. This is not a finite-order check.

### 3.4 A response-rank-free triangle-peeling corollary

In the all-pairs equitable setting no full-walk-rank assumption is necessary if H is chordal with a perfect elimination order having at most six later neighbors per vertex (clique number at most seven). More generally any triangle collection with an edge in at most three members cannot be the nonempty set of changed triangles: (4) and its leading coefficient at infinity imply equal numbers of +2 and −2 at that edge, and two nonzero terms would require two distinct response nodes to be equal.

For the stronger stated elimination-order corollary, choose the earliest vertex v in a changed triangle. All changed triangles through v use later neighbors. On those <=6 neighbors, make a symmetric zero-diagonal matrix D with D_uw=delta_(vuw)/2 if the triangle differs, zero otherwise. Equation (4) at edge vu gives D x=0; since x_i=t^(-1)+O(t^(-2)), also D1=0. Every nonzero row has an even number of nonzeros and at least four (two would force equal response values). On at most six vertices this means exactly four per active row. There are either five active vertices with full support K5, or six with support K6 minus a perfect matching. The + edges and − edges each have degree two.

For five active vertices the + graph is a 5-cycle with matrix B. Then D=2B−J+I. On the orthogonal complement of 1, D²=5I, using B²+B−I=J for a 5-cycle. Its kernel is exactly the constant line, contradicting distinct responses.

For six active vertices the + graph is either two disjoint triangles or a 6-cycle. With two triangles the missing perfect matching pairs them across the triangles. In that order D has blocks [[B,−B],[−B,B]] with B=J_3−I_3 invertible; its kernel forces three equal-response pairs. For a 6-cycle, index the + cycle 0,1,...,5 modulo six. The missing matching lies among distance-two and antipodal chords. The number of antipodal chords in it is odd (distance-two chords are in two disjoint triangles), so either three or one. With all three, − edges are distance-two chords. Putting d_i=x_i−x_(i+3) for i=0,1,2, the rows 0,1,2 of D x give d_1−d_2=d_0+d_2=d_1−d_0=0, so d_i=0. With one, rotate so it is 03; the other missing edges are 24 and 15. The rows 1 and 5 give x_0+x_2=x_3+x_4 and x_0+x_4=x_3+x_2, so x_2=x_4 and x_0=x_3. Every case contradicts distinct full response functions. Hence no changed triangle and chordal support gives the graph isomorphism.

This local proof is a consequence of the arbitrary-size edge-moment theorem rather than a graph-order enumeration.

## 4. Audit and attribution

The class split is justified either by the earlier weighted variance recognition or by equality of the full walk span with the class-constant space; merely having a pair of equal response values does not imply equitability. With singletons the signed basis still has exactly m vectors and all diagonals of the fiber split are class-constant; cancellation of C in a cycle trace remains valid despite the class sizes. The positive weight bound is a+b+L−2+s<=n−1, including at s=0. All monomials have positive vertex weights after adding one to each interior exponent; symmetric P ensures T symmetric. The closed walk reduction allows diagonal F loops and repeated steps without implying that G itself has loops. The inverse Vandermonde columns are nonzero rational functions and the low-degree diagonal identity is used before exploiting nonedges. The singleton separation polynomial may depend on the pair under comparison: common rational coefficients are allowed when taking linear combinations of already intrinsic weighted counts. No actual label interpolation in the unlabelled cards is assumed.

Targeted current primary checks: the Rutz pinned TeX, blob be4301331e2039ca670d3583ca0d61d9cea0cfc0, was read again at Section 2. Its aiXiv listing 2612.12018 concerns the all-distinct setting. Related signed reconstruction sources and their different notions are documented in the preceding file. The primary [Separating signatures in signed planar graphs](https://www.sciencedirect.com/science/article/pii/S0166218X23001919) uses cycle sign switching equivalence and shortest negative cycles, not these ordinary-deck weighted endpoint constraints; signed determinant and spectral cycle papers returned in today's targeted search likewise have different inputs. The exact named general Kelly–Ulam statement is still the open target; bounded source review does not certify priority for the structural theorem.

Proposed complete proof of the stated partial theorem and its consequences, self-audited only; no independent mathematical review or formal verification. No general resolution, and the case of arbitrary non-equitable classes or arbitrary pair-equitable matching support with unresolved edge-moment equations remains open. Keep on research pending the required review gate.
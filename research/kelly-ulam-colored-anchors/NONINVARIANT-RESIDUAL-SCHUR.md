# Non-color-invariant invisible spaces: effective Schur decoding

**27 December 2026 partial research toward [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** The preceding residual reconstruction theorems assumed the common invisible space was invariant under the color projections. This note shows that hypothesis is not automatic even for a connected simple vertex-colored graph, and replaces it with a general effective-pencil reconstruction test. Self-audit only, no independent review or formal verification; no general resolution or established priority.

## 1. Full response ambiguity is an affine invisible block

Use the complete persistent colored deck model of [COLOR-PENCIL-TRANSFER.md](COLOR-PENCIL-TRANSFER.md), or obtain such colors from an ordinary deck by [DECK-PERSISTENT-SPECTRAL-REFINEMENT.md](DECK-PERSISTENT-SPECTRAL-REFINEMENT.md). All full response columns, their paired diagonals, and the determinant are known:

```math
D(x)=\sum_c x_cP_c,\quad E=(D-A)^{-1},\quad
B=VE,\quad a_i=E_{ii},\quad p=\det(D-A).
```

Labels are the paired full occurrences; arbitrary order within identical occurrences is allowed as in the earlier extraction. Let K be the constant-coordinate nullspace of all coefficient rows of pB and L=K-perp. Both are known; no assumption on their invariance is made. Choose fixed real orthonormal bases, with known coordinate isometries, for L,K.

The row identity BA=BD-V gives

```math
(pB)A=(pB)D-pV.
```

The coefficient rows of pB span L, so by symmetry the action of A on every vector of L is known in the full coordinate space. Accordingly, in the L,K basis the symmetric blocks have the form

```math
A=\begin{pmatrix}
A_{LL}&A_{LK}\\ A_{KL}&S
\end{pmatrix},
```

where A_LL,A_KL and the transpose A_LK are known. Only the symmetric S=A_KK remains unknown. When K is not invariant, A_LK need not be zero, but it is still known.

This is the exact affine ambiguity of the full response B alone among symmetric matrix realizations. If another symmetric candidate has the same B then the row equation fixes its action on L, so its difference is supported on K on both sides. Conversely, replacing S by any symmetric S' gives a full symmetric matrix A' with B(D-A')=V since B kills K. The determinant of D-A' is not identically zero (its common-diagonal specialization is monic), and hence the actual response of A' is B. Of course a matrix in this affine family need not be a simple graph adjacency or have the same other deck data. This statement does not claim equality of ordinary cards.

## 2. Eliminate the known visible coordinates

Partition the known D(x) in the same L,K basis and put

```math
P(x)=D_{LL}-A_{LL},
\qquad Q(x)=D_{LK}-A_{LK},
\qquad H(x)=D_{KK}-Q^TP^{-1}Q.
```

All are known rational matrices. P is invertible over the function field: on the common diagonal x_c=z it is zI_L-A_LL, with nonzero determinant. The full inverse admits the block representation

```math
E=
\begin{pmatrix}P^{-1}&0\\0&0\end{pmatrix}
+\begin{pmatrix}-P^{-1}Q\\ I_K\end{pmatrix}
R(x)
\begin{pmatrix}-Q^TP^{-1}&I_K\end{pmatrix},
\qquad R(x)=(H(x)-S)^{-1}.
```

The determinant factorization is p=det(P) det(H-S); in particular the scalar det(H-S) is known. None of these formulas requires D or A to preserve K.

For each full coordinate e_i let l_i,k_i be its known projections to L,K in the chosen bases, and set

```math
\xi_i(x)=k_i-Q(x)^T P(x)^{-1}l_i .
```

The known full diagonal minus its known visible contribution is

```math
a_i-l_i^TP^{-1}l_i=\xi_i^T R(x)\xi_i .
```

These are quadratic measurements of a symmetric unknown `R(x)` in an effective residual shape. The vectors xi_i are known rational functions, not just the constant projections k_i.

**Effective diagonal polarization criterion.** If the matrices xi_i(x) xi_i(x)^T span the space of real symmetric k-by-k matrices over the rational function field with real algebraic constants, where k=dim K, the equations determine R(x) uniquely. Consequently S=H-R^(-1) and the entire adjacency A are known. It is enough that the corresponding rational coefficient matrix have full rank, or full rank at some defined evaluation. Existence of a genuine graph gives consistency. This is a sufficient criterion for arbitrary common K, not an assertion that it always holds.

For comparison, the earlier constant outer-product diagonal criterion required the matrices k_i k_i^T to span on K. That implies this new sufficient condition, since at x_c=z tending to infinity, Q=-A_LK is constant and xi_i tends to k_i. But in the noninvariant case the xi_i can vary, and the new rank test does not require the constant projections to span. In the invariant case Q=0 so this particular polarization mechanism reduces to the constant one; the separate residual-color methods can still be stronger there.

## 3. Add the actual-card projection group probes to this same linear system

The diagonal measurements need not be the only rows.

If the full paired fingerprint (color,b_v,a_v) is unique, its omitted card is identified. For any complete full projection group P_v of surviving sites as in [PROJECTED-CARD-COMPLETION.md](PROJECTED-CARD-COMPLETION.md), the exact group sum gives

```math
\sum_{i\in P_v} E_{vi}
=\frac{a_v}{b_v}
\left(\sum_{i\in P_v}b_i-\sum_{j\in J_{P_v}}c_j\right).
```

Division by b_v here means extracting the known scalar multiple using the nonzero ones component, as before. This identity is independent of any unknown surviving correspondence within the group. Thus subtract the known visible contribution from the Schur block representation to obtain the linear measurement

```math
\xi_v^T R(x)\sum_{i\in P_v}\xi_i
\quad\text{is known}.
```

Because R is symmetric, this amounts to pairing R with the symmetrized outer product of the two known vectors. Likewise any individual E_vi already reconstructed by the wedge-level degree-two peeling rule or other sound method supplies the separate measurement xi_v^T R xi_i. Include all such rows in the effective linear system, in addition to the diagonal outer products. If their joint function-field span is Sym(k), reconstruct again.

No distinctness of every full fingerprint is needed for the diagonal equations; the additional group equations use only omitted cards whose full occurrence is identified, or whose corresponding group sums have otherwise been proved paired. The theorem is not restricted to the complete identifiable-column case.

This is a concrete use of the actual card information to recover the residual block even when its entries mix different original color coordinate subspaces. It does not treat the rank of a single unweighted Krylov matrix as sufficient.

## 4. A second determinant test in residual dimension two

When k=2 there is also a direct test independent of full diagonal-polarization rank. Write the known real symmetric effective matrix H with entries h_11,h_22,h_12, and the unknown S with entries s_11,s_22,s_12. Then

```math
\det(H-S)-\det H
=-h_{22}s_{11}-h_{11}s_{22}+2h_{12}s_{12}+\det S.
```

The left side is known. The only unknown coefficients on the right are four real constants, three of which are the desired entries. If the functions h_22,h_11,h_12,1 are linearly independent over the real constants, these coefficients are uniquely determined. This is a sufficient recovery test for S, without assuming the two invisible directions split by color, or even that the effective pencil consists of independent diagonal variables.

Even when there is dependence among those functions, the above equation gives a finite linear condition on the entries of S and one auxiliary constant det S. It can be intersected with the known full zero-diagonal conditions

```math
k_i^T S k_i
=-l_i^TA_{LL}l_i-2l_i^TA_{LK}k_i.
```

The actual auxiliary constant must equal det S. If these constraints uniquely determine the three entries, the graph is again reconstructed. No general uniqueness of the resulting nonlinear finite system is asserted. For k>2 the determinant identity remains available as a polynomial constraint but is not linear in the entries of S without introducing higher minors.

## 5. Exact connected simple-graph example: K need not be color-invariant

Take three vertices c_1,c_2,c_3 of color c and three vertices d_1,d_2,d_3 of another color d. Make each triple a triangle and join c_i to d_i by a perfect matching. Add a single vertex x of its own color, joined to c_1 and d_2. This is a connected seven-vertex simple graph with persistent given colors.

Let V consist of the three class indicators and the ones row. Their row space U is the space of vectors constant on each triple, with arbitrary x coordinate. The orthogonal complement is H_0 direct sum H_0, where H_0={h in R^3:sum h_i=0} in each triple and the x coordinate is zero. Since a full invisible vector lies in ker V by the leading common-diagonal term, write it as (h_c,h_d) in this space.

The restriction of the graph adjacency to the two zero-sum triple spaces has diagonal blocks -I (each triangle adjacency is J-I) and off-diagonal identity (the perfect matching). The only coupling of these zero-sum spaces to U is through the singleton x, with the projected vectors

```math
p_0=e_1-\tfrac13\mathbf1,\qquad q_0=e_2-\tfrac13\mathbf1
\quad\text{in }H_0.
```

They are not proportional. Couplings to the constant triple indicators vanish by the internal regularity and the matching; the singleton has the specified edges and no others.

The compressed D-A on H_0 direct sum H_0 is

```math
M(x)=\begin{pmatrix}
(x_c+1)I&-I\\-I&(x_d+1)I
\end{pmatrix}.
```

For h in this subspace, V(D-A)^(-1)h=0 identically if and only if [p_0^T,q_0^T] M(x)^(-1)h=0 identically. To see this, eliminate the H_0 blocks in the full inverse; the U component of E h is the inverse of the U Schur complement times the coupling applied to M^-1 h. This Schur complement and M are invertible over the function field, and V restricted to U has full column rank, so vanishing of the U component is equivalent to vanishing of that coupling. The coupling has precisely the one displayed row up to nonzero scaling/sign from the singleton.

The numerator of this scalar rational function is

```math
(x_d+1)p_0^Th_c+(x_c+1)q_0^Th_d
+p_0^Th_d+q_0^Th_c .
```

Its denominator is (x_c+1)(x_d+1)-1. Independence of x_c,x_d yields the three exact conditions

```math
p_0^Th_c=0,\qquad q_0^Th_d=0,
\qquad p_0^Th_d+q_0^Th_c=0.
```

Both triple zero-sum spaces have dimension two. The first conditions reduce each to a line and the last is a nonzero relation on their coefficients. Explicitly the common invisible space is the line generated by

```math
h_c=(0,1,-1),\qquad h_d=(-1,0,1),
\qquad h_x=0.
```

Indeed p_0^T h_d=-1 and q_0^T h_c=1 cancel. But projecting this vector onto color c alone gives (h_c,0), violating the third condition since q_0^T h_c=1. Therefore the common K for this connected simple colored graph is **not** invariant under its color projections.

This is an exact obstruction to a tempting algebraic simplification, not a graph-reconstruction counterexample. The example has only one invisible dimension, already covered by the earlier zero-diagonal corank-one criterion; its purpose is to show that a proof for arbitrary colored decks cannot assume color-invariance for free. No numeric-order search was used.

## 6. Attribution and audit

Schur complements and their inverse formulas are classical, for example [Spielman, Spectral and Algebraic Graph Theory, section 12.7](https://cs-www.cs.yale.edu/homes/spielman/sagt/sagt.pdf). [Burgarth 2017](https://arxiv.org/pdf/1709.02932) develops related boundary observability/forcing; [Lu 2026](https://arxiv.org/html/2611.01838v1) treats a different invariant AD-word module; [Maciążek–Smilansky](https://arxiv.org/pdf/2106.01819) and [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) address other inverse-spectral reconstruction settings. Parameter-varying observability has its own established literature; a common kernel of a fixed-parameter pencil is not automatically an invariant module for all parameter-dependent generators. The new-purpose step here is the exact Schur reduction with **known** visible action from reconstructed per-omitted-vertex response columns, and the effective residual polarization including actual paired-card group measurements. Bounded searches in inverse-spectral and graph reconstruction literature today did not locate this precise combination, but no priority claim is made.

Audit: B has full coordinate columns from paired omission occurrences; the coefficient equation fixes A on L without assuming A-invariance. Its affine ambiguity uses symmetry explicitly. P is invertible as a rational matrix from the common diagonal; singular numerical arguments are irrelevant. The effective projection xi_i includes the known off-diagonal block Q and is not replaced by the constant k_i without justification. All group probes use identified omitted cards and preserve multiplicity. The determinant dimension-two test extracts constant coefficients of known rational functions, not independent arbitrary matrix variables. The explicit graph example computes the exact common kernel from its observation-space Schur complement and includes the matching and triangle compression; it falsifies automatic color invariance but does not contest graph reconstruction. No claim that any of these sufficient ranks always holds. Keep on research pending independent review and consolidation; general Kelly–Ulam remains open.

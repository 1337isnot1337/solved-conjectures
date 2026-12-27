# Rank-two resolvent switches: local invariant spaces and direction multiplicity bounds

**27 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Builds on [RANK-TWO-SINGLE-COLOR-OBSTRUCTION.md](RANK-TWO-SINGLE-COLOR-OBSTRUCTION.md) and [PROJECTED-FIRST-MOMENT-DECODER.md](PROJECTED-FIRST-MOMENT-DECODER.md). Self-audited proof of restrictions on rank-two ambiguities; no independent review or formal verification; general conjecture open.

## 1. Factor the full resolvent difference, not only the adjacency difference

Use the complete persistent colored deck, obtainable in suitable cases from the ordinary deck by the previous refinement. Assume full response columns b_i are distinct within every color. Align any two same-deck adjacencies A,A' by the known full fingerprints. Let

```math
\Delta=A'-A,\qquad E=(D-A)^{-1},\quad E'=(D-A')^{-1},\quad T=E'-E.
```

Work over the real rational function field of the independent color potentials. We have T=E' Delta E and the full diagonals E_ii=E'_ii are known. Thus if Delta is nonzero of rank at most two, it has rank two, and T also has rank two with zero diagonal. Rank one is excluded by symmetry and zero diagonal for both matrices.

There is a useful field-valued factorization with no eigenvalue square roots. Choose a,b with T_ab nonzero. The principal two-by-two block on a,b is invertible. Since T has rank two, its Schur complement relative to that block is zero. For every i,j,

```math
T_{ij}=\frac{T_{ia}T_{bj}+T_{ib}T_{aj}}{T_{ab}}
=f_i g_j+g_i f_j,
\qquad f_i=T_{ia},\quad g_i=T_{ib}/T_{ab}.
```

The diagonal condition gives f_i g_i=0 over the field. Thus f and g have disjoint nonempty supports X,Y; T has exactly one complete bipartite rectangle of nonzero entries and its transpose. The supports and weights can differ from those of Delta. They are finite sets of rational functions, not asserted to be constant or binary.

## 2. Confinement of the *entire resolvent difference* and its reachable space

For each omitted v, the actual card determines the zeroth and first moments in every survivor projection group P, as in PROJECTED-FIRST-MOMENT-DECODER. Subtracting the two completions gives

```math
\sum_{i\in P}T_{vi}=0,\qquad \sum_{i\in P}b_i T_{vi}=0 .
```

In the first factor support X, divide these relations by the nonzero f_v; they are precisely zero line sums and zero vector first moments of g on Y restricted to each survivor color, in the direction b_v. Reverse the roles for the rows in Y. Vertices outside the opposite support have zero coefficients and do not affect the equations.

If X meets color c and Y meets a different color d, restrict the relations to X_c and Y_d. The same separated-cone geometric obstruction as in RANK-TWO-SINGLE-COLOR-OBSTRUCTION applies even with these field-valued weights. To see that the specialization is legitimate: at a generic real specialization near a sufficiently large common diagonal, avoid the finitely many poles, zeros of the relevant nonzero weights and differences of distinct columns. The leading color components guarantee separated cones after planar projection onto the two distinct color-indicator components and a sufficiently small generic perturbation. Every original group with zero sum maps to a parallel line, and any group mergers retain zero sum. This yields a pair of nonzero real-weighted finite point sets in separated cones with mutual zero line sums, which is impossible by the earlier lemma. All X and Y therefore lie in a **single color c**. In particular T vanishes identically on every row and column outside c, not just in its first off-diagonal Laurent coefficient.

This has an additional invariant-subspace consequence. Write U=range(Delta), a fixed real two-dimensional space. The coefficient of z^(-2) of T on the common diagonal is Delta, so U lies in the coordinate space of color c. For the common diagonal potential z, the identity T(z)=E'(z) Delta E(z) implies

```math
\operatorname{range}T(z)=E'(z)U
```

for each nonsingular z. Since T(z) has zero rows outside c, the rational matrix P_out E'(z) Delta is identically zero. Expanding at infinity gives P_out (A')^k Delta=0 for all k>=0, where P_out is the coordinate projection outside c. Therefore the cyclic subspace

```math
W=\operatorname{span}_{\mathbf R}\{(A')^k u:u\in U,\ k\ge0\}
```

is contained in color c and invariant under A'. It is invariant under A=A'-Delta as well, since Delta maps every vector into U subset W. It is also the A-generated cyclic subspace of U, by the reverse containment obtained with the same argument using A and A'=A+Delta.

Finally W is in the constant-coordinate common response kernel K. Indeed U is in K by B Delta=0, with B=VE. For k in K, Vk=0 by the leading common-diagonal coefficient. If k also lies entirely in color c then Dk=x_c k, so the row equation BA=BD-V gives BAk=0. This proves by induction that every A-generated iterate stays in K, since all of W is already known to be in c.

**Localized invariant-space necessity.** A rank-two ambiguity requires a common, adjacency-invariant invisible subspace W of dimension at least two contained entirely in one color. This holds without requiring the whole invisible space K to be color-invariant, and without assuming its dimension is two. In particular if dim(K intersect coordinate-c)<=2 for every color, then any rank-two switch has W=U and U is invariant under both adjacencies. The zero-diagonal factor of Delta in the previous checkpoint then has constant disjoint signed supports forming a basis of U.

## 3. A planar counting obstruction from zero first moments

Here is an elementary geometric lemma, used with the exact field-valued weights above. Let X,Y be finite nonempty sets of distinct nonzero points over the rational function field, with nonzero weights f_i and g_j. Suppose for every direction supplied by a point of X the sums of g and the vector first moments of g vanish on each parallel line intersecting Y, and symmetrically for every direction supplied by Y. Let k_X,k_Y be the numbers of distinct projective directions of X,Y.

Specialize generically to real points with weights defined and nonzero. Preserve distinct points and all nonzero wedges that distinguish projective directions. Choose a real linear map into the plane preserving distinctness and those distinct directions (avoid finitely many proper algebraic conditions). The previous vanishing equations still hold after possible group mergers: sums and vector first moments add and the latter commute with a linear map. We may thus reason in the real plane with the same support sizes and direction counts. Every line meeting a support in one or two points is forbidden for the prescribed directions: for two distinct points, the zero-sum and zero-first-moment equations are independent. A line that meets a support must contain at least three support points.

If either planar support is collinear, its affine supporting line is parallel to every direction from the opposite support; otherwise a line in a nonparallel direction would meet it at exactly one point. This forces the opposite support onto a single projective ray-line through the origin. Applying the same reasoning to that collinear support implies both supports have one and the same projective direction. Each has at least three sites. These statements about projective multiplicity transfer back to the original field because distinct directions were preserved.

Otherwise each convex hull is a two-dimensional polygon. For each of the k_X directions, the two extreme supporting lines of the Y polygon parallel to that direction both have at least three support points. Each is a nontrivial polygon edge with at least one extra support point in its relative interior. Distinct directions give distinct pairs of edges. A planar polygon has as many vertices as edges, so Y contains at least 2 k_X polygon vertices and at least 2 k_X additional distinct interior-of-edge support points. (Interior points of different polygon edges cannot coincide.) Reverse the roles to obtain

```math
|Y|\ge4 k_X,\qquad |X|\ge4 k_Y.
```

If weights on each support are equal in absolute value within that support, a nonempty line group must have even size by its zero sum. Hence at least four sites are needed on each of the two supporting edges, including at least two relative-interior sites per edge. Then

```math
|Y|\ge6 k_X,\qquad |X|\ge6 k_Y
```

in the noncollinear case, while in the common-direction case each support must have at least four sites. This is a counting lower bound on switching supports, not an existence theorem. The argument makes no assumption about lattice spacing or convex position of the supports themselves.

## 4. Consequences for reconstruction

Apply the general weighted form to the rational factors of T from section 1. By section 2 all points lie in one color, so the line groups are exactly the group partitions used in the moment identities; complete full b distinctness ensures the support points are distinct. Thus a rank-two ambiguity either requires at least six distinct sites in a single projective class (the two disjoint collinear supports), or must satisfy the two noncollinear inequalities with coefficient four.

In particular, **if every projective response class within each color contains at most three vertices, there can be no rank-two ambiguity**. In the noncollinear case, |X|<=3 k_X and |Y|<=3 k_Y would give 4 k_Y<=3 k_X and 4 k_X<=3 k_Y, impossible. In the collinear case a class of at least six is impossible. If additionally dim K<=2, every possible adjacency difference has rank at most two, so this is a sufficient reconstruction criterion. The cardinality bound controls response direction multiplicity, not the size of color classes, number of vertices, or order of the conjecture.

There is a stronger bound in the invariant two-line case. If U is A-invariant then, because U lies in a single color, D preserves U, and A' does as well. All three real symmetric matrices A,A',D preserve U and its orthogonal complement. On U-perpendicular the two adjacencies agree since Delta is symmetric with range U. Consequently T has range U over the function field and annihilates U-perpendicular. By the earlier adjacency rank-two factorization, U is spanned by constant disjoint vectors p,q whose nonzero coordinates are +/-1. Write T as a symmetric two-by-two coefficient matrix in the outer products of p,q. Since on each disjoint support the diagonal of T is zero and p_i^2=q_j^2=1, both diagonal coefficients vanish identically. Hence

```math
T=\kappa(x)(pq^T+qp^T)
```

with nonzero rational kappa. The equal-absolute-weight form of section 3 applies. A common-direction switch now requires at least eight vertices in one projective class. Otherwise |X|>=6 k_Y and |Y|>=6 k_X. It follows, by multiplying the inequalities as before, that **a maximum projective-class size of five excludes all such rank-two switches**.

By section 2, invariance of U is automatic for rank-two candidates whenever each color contains a subspace of K of dimension at most two. This includes dim K<=2, though the exclusion itself also applies at higher total residual dimension. In the dim K<=2 case we have a sufficient reconstruction theorem with upper bound five on projective multiplicity, no restriction on actual color sizes, no global color-invariance hypothesis, and no need for the earlier separated-projective-hull hypothesis. The theorem does not assert reconstruction when higher-rank differences are possible, or when the direction multiplicity bound fails.

## 5. Prior art and audit

The elementary zero-diagonal rank-two factorization is related to [Grood et al., Minimum rank with zero diagonal, ELA 27 (2014)](https://www.emis.de/ft/34536). Zero line sums and signed switching components are established tomography concepts; see [Stolk–Batenburg, SIAM J. Discrete Math. 24 (2010)](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf). The particular additional steps here are confinement of the *full* rank-two resolvent difference, its implication for the common invariant space reachable from the adjacency switch, and the support-direction count using the deck-derived mixed-moment equation. Searches for graph reconstruction, line moments and tomography support bounds found related spectral and geometric literature, but no exact prior criterion in this setting. Priority remains uncertain. The currently checked 2026 primary sources [Dufresne et al.](https://arxiv.org/pdf/2604.16567) and [Aravind–Monikandan](https://arxiv.org/pdf/2601.00620) do not resolve the general conjecture.

Audit: rank of T follows from two-sided multiplication by invertible field matrices, and the 2x2 principal pivot has determinant -T_ab^2. The disjoint rational supports follow from the diagonal; the weights need not equal those of Delta before invariance is proved. All group sums use the actual identified omission and persistent survivor colors. The generic projection preserves only the finite necessary nonvanishings; new line mergers are harmless because both moments add. In the collinear case the other support must be on a ray-line through the origin, and repeating the argument forces a common direction, not merely parallel affine lines. In the noncollinear case the edge counts use polygon vertices and disjoint relative interiors. The invariant-space consequence uses the identity range(T)=E' U at *all* nonsingular common-diagonal z, and coefficient extraction of the outside rows, not invariance of K by assumption. Invariance of U for the stronger coefficient-six count requires dim(K intersect coordinate-c)<=2 or an independent proof of invariance; we do not use it for the general coefficient-four count. No independent review, priority claim or general resolution; keep this work on research.

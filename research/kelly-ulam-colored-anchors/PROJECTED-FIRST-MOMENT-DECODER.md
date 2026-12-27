# First moments of projected deletion cards and cubic-core decoding

**27 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Extends [WEDGE-LEVEL-THREE-CORE.md](WEDGE-LEVEL-THREE-CORE.md) and [NONINVARIANT-RESIDUAL-SCHUR.md](NONINVARIANT-RESIDUAL-SCHUR.md). This is a sufficient reconstruction criterion, not a resolution of the general conjecture. Self-audited; independent review and formal verification absent.

## 1. A new linear probe from the actual paired card

Use the complete persistent colored deck, including a deck obtained by the ordinary-deck refinement procedure in [DECK-PERSISTENT-SPECTRAL-REFINEMENT.md](DECK-PERSISTENT-SPECTRAL-REFINEMENT.md). The data are the recovered full pairs

```math
E=(D-A)^{-1},\quad b_i=VEe_i,\quad a_i=E_{ii}
```

with their persistent colors, and each actual card's local pairs (c_j,d_j). Work over the real rational function field of the potential variables. Suppose the full pairs are distinct within each color so the omitted card v is individually identified. For a surviving full site i, put t_i=E_{vi}/a_v. The associated actual card site has c_j=b_i-b_v t_i and d_j=a_i-a_v t_i^2. No correspondence on the survivors is known in advance.

Fix one same-color group P of full surviving sites with common projection modulo the nonzero vector b_v; let J be the corresponding multiset of local sites in the actual card. Choose any representative b_0 of that affine line (for instance a full member). There are known unique scalar functions s_i,r_j with

```math
b_i=b_0+s_i b_v,\qquad c_j=b_0+r_j b_v.
```

For the unknown actual correspondence, r_j=s_i-t_i. Hence the following three expressions are all known from the unmapped pair multisets:

```math
S=\sum_{i\in P} s_i-\sum_{j\in J}r_j=\sum_{i\in P}t_i,
\qquad
Q=\frac{\sum_{i\in P} a_i-\sum_{j\in J}d_j}{a_v}=\sum_{i\in P}t_i^2,
```

```math
M=\frac{\sum_{i\in P}s_i^2+Q-\sum_{j\in J}r_j^2}{2}
=\sum_{i\in P}s_i t_i.
```

The last follows by expanding (s_i-t_i)^2 and summing, and is a **linear first-moment measurement** of the unknown entries of the full resolvent. In coordinate-free form it recovers

```math
\sum_{i\in P} b_i E_{vi}=a_v(b_0 S+b_v M).
```

The identity does not require matching either the full response columns or the full diagonals to individual surviving vertices. Changing the line origin changes M by a multiple of S and leaves the vector measurement unchanged. The earlier group sum/square probes S,Q alone do not encode this mixed moment.

If some sites in P have already been resolved, subtract their t_i, t_i^2 and s_i t_i from S,Q,M, and remove their predicted paired local fingerprints with multiplicities from J when a later multiset check is needed. The same identities apply to the unresolved part.

## 2. Consequence for the noninvariant Schur decoder

In the notation of NONINVARIANT-RESIDUAL-SCHUR, the known vectors xi_i over the function field and known base term f_vi give

```math
E_{vi}=f_{vi}+\xi_v^T R\xi_i,\qquad R=(H-S_K)^{-1}.
```

Here S_K is the unknown residual adjacency block, not the scalar sum S above. In addition to the already known diagonal and zeroth-group linear forms on the symmetric matrix R, we now know

```math
\xi_v^T R\Big(\sum_{i\in P}s_i\xi_i\Big)
=a_v M-\sum_{i\in P}s_i f_{vi}.
```

If the symmetric coefficient matrices of all these linear functionals, together with the earlier probes, span the symmetric matrices on K over the function field, solve for R and then S_K=H-R^{-1}. This needs no color invariance of K, no distinct diagonals other than identification of the omitted type, and no assumed labeling of the local survivors. It is a checkable sufficient rank condition, not a guarantee the forms span in all graphs. Weighted group moments can add independent equations when the vectors xi_i on a line are not identical.

## 3. Linear decoding in each wedge level

Suppose now that the full b_i themselves are distinct within colors. For each ordered color pair and wedge value w, construct the bipartite graph of possible pairs vi with b_v wedge b_i=w, excluding self-pairs, exactly as in WEDGE-LEVEL-THREE-CORE. Each row and column neighborhood is a projection group in its actual deletion card.

Write unknown e_vi=E_vi, using the same scalar for either orientation. Every vertex of this graph yields two known linear constraints on its incident entries: their sum and their s-weighted sum (multiply S and M by the known a_v). At a column vertex the s coordinates and a_v are replaced by those from the actual column-omission card. Distinct b ensure distinct s at any fixed vertex.

The coefficient matrix of this single global linear system can be computed exactly from the deck. If it has full column rank on the unresolved pairs of every wedge level, all E entries follow, and A is the coefficient of z^(-2) on the common diagonal. This strengthens the purely degree-two peeling test: one or two entries at a vertex already follow by linear algebra, and remaining levels can be jointly constrained. It does not depend on the spectral residual dimension.

For homogeneous differences between two completions, a nonzero vertex neighborhood must contain at least three nonzero entries. Indeed the two vectors (1,1) and (s_i,s_j) are independent for any two distinct sites. A graph with more edges than twice its number of vertices cannot be uniquely solved by these local linear equations alone, but it may still be decoded by the remaining quadratic and multiset constraints or by other spectral equations.

## 4. Exact cycle test on cubic components

First peel sites of degree at most two, subtracting their known contributions. Consider a connected component of the unresolved wedge graph which is 3-regular on both sides. At each vertex u, number its three incident edges 1,2,3, with respective distinct line coordinates s_1,s_2,s_3. Any homogeneous solution on these edges is a scalar alpha_u times

```math
h_u=(s_2-s_3,\ s_3-s_1,\ s_1-s_2).
```

All three coefficients are nonzero. On an edge e=uv the same full resolvent entry must occur from both ends, so

```math
\alpha_v=\alpha_u\frac{h_{u,e}}{h_{v,e}}.
```

No factor of a_u is needed because the homogeneous sums were expressed in e=E entries (rather than t). Thus a nonzero homogeneous solution exists precisely when the product of these rational ratios along every cycle is 1. Necessity is telescoping. For sufficiency choose a spanning tree, assign alpha at its root, propagate, and use the cycle identities on every non-tree edge. Connectivity and nonzero coefficients give a one-dimensional kernel in this case. If a single cycle fails, the kernel is zero and linear recovery is unique on the component. The test is independent of the ordering chosen for each h and the origin selected for each local line. The same argument works on a connected component whose remaining degrees are all three after peeling.

If the cycle identities hold, compute an affine solution e=e_0+lambda h by linear algebra over the function field; existence is guaranteed by the actual graph. Each vertex adds the already known squared constraint

```math
\sum_{e\ni u}(e_{0,e}+\lambda h_e)^2=a_u^2 Q_u
```

where Q_u has had any resolved contributions subtracted. This is a genuine quadratic in lambda: its leading coefficient is the sum of three nonzero rational squares, nonzero over the formally real field. It has at most two rational roots. Intersect the roots over the vertices and discard candidates failing any adjusted actual-card paired fingerprint multiset, adjacency integrality, or other required consistency test. A singleton proves unique recovery in this component. If two candidates survive, the method does not claim either to extend to a full same-deck graph. In particular the quadratic consistency can break a cycle-consistent linear ambiguity. All steps are exact, with no assignment of arbitrary survivor labels.

## 5. Arbitrarily large groups with zero residual variance

The same probes yield a separate local criterion even for high-degree groups. For unresolved P of size k with at least two distinct s values, the 2-by-k matrix C with rows ones and s has full row rank. Its Gram matrix CC^T is invertible, since its determinant is k times the sum of squared deviations of the s_i from their mean, nonzero in this real rational function field. Write y=(S,M)^T and t_*=C^T(CC^T)^{-1}y. Every permissible vector t has Ct=y and t-t_* in ker C; consequently

```math
\|t-t_*\|^2=Q-y^T(CC^T)^{-1}y.
```

If the right side is identically zero as a rational function, t=t_* is forced, no matter how many sites the group contains. A sum of rational squares can vanish identically only if every summand vanishes (evaluate on a common real open domain). This is an exact variance certificate, not a numerical tolerance test. If k=3 and distinct coordinates, the same affine-line/quadratic-root test of section 4 can be applied locally before any global cycle analysis. Nonzero residual variance is not evidence of nonreconstructibility.

## 6. Scope, prior art and audit

[Hagos 2000, equations (1)–(3)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) supplies the classical scalar walk/deletion relations. [Stolk–Batenburg 2010](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf) develops classical line-sum tomography and its linear dependencies. Linear algebra, squared norm projection and cycle consistency themselves are elementary. The particular contribution here is the mixed-moment equation obtained from the actual deletion response and diagonal multisets, and its application to these residual and wedge-level inverse problems. Bounded targeted searches found no exact matching earlier theorem; priority is uncertain. [Dufresne et al., arXiv:2604.16567v1](https://arxiv.org/pdf/2604.16567) states the general conjecture as open and describes a distinct invariant-theoretic approach; [Aravind–Monikandan, arXiv:2601.00620v1](https://arxiv.org/pdf/2601.00620) gives domination/diameter reductions, not a full answer.

Audit: b_v is nonzero from its leading observation. Projection groups and their local multiplicities are known and an actual correspondence exists for deriving the identities, without being recovered. Squared t follows from the diagonal differences and squared r uses the full vector response line coordinate, not an arbitrary numerical projection. The first-moment measurement is exact after cancellation of known entries; all forms in section 2 are linear in R. Full b distinctness is required only for distinct line coordinates and the two-equation/cubic claims; the extraction itself permits repeated b with distinct complete pairs. Each wedge edge is the same E entry at both ends, and the normalization is accounted for before computing ratios. The cycle test is sufficient on a connected cubic component, not a claim about higher-degree components. The quadratic variance and root checks use the field of real rational functions, not a complex positivity assumption. No exact general reconstruction, new catalogue entry or independent review is claimed. Keep unfinished campaign on research.

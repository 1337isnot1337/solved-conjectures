# The four-type rank-four spectral ambiguity has a bipartition switch

28 December 2026. Structural partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Extends [RANK-FOUR-DISCONNECTED-RECTANGLE-STRUCTURE.md](RANK-FOUR-DISCONNECTED-RECTANGLE-STRUCTURE.md) to every full-rank four-projective-row-type discrepancy at walk corank four. In particular all four-type signed cores containing a triangle are excluded by local cubic moments. The connected path and signed four-cycle cases reduce to explicit bipartition reflections. No general corank-four reconstruction result. Self-audited, no independent review, formal verification or priority claim.

## 1. Setup and classification

Let A,A' be aligned adjacency matrices of two simple graphs with the same ordinary vertex-deleted deck. Let K be their common all-ones walk complement, D=A'-A, and assume dim K=rank D=4. Suppose the nonzero rows of D have exactly four projective directions. Rows that are proportional differ only by a sign, since each nonzero entry is ternary. Choose four representative rows, partition all active vertices by their direction, and define disjoint signed indicator columns p_i on their respective nonempty classes X_i. Symmetry and zero diagonal give

```math
D=P C P^T,
```

where P has columns p_i and C is a symmetric 4-by-4 ternary zero-diagonal matrix recording the representative cross entries. In particular entries within each class vanish (a row proportional to another has zero pairing with it by its own zero diagonal). Since P is injective on R^4 and rank D=4, C is nonsingular and K=span(p_i). Thus every p_i is balanced in signs; write n_i=|X_i|, an even positive integer.

The result is:
- The signed support graph of C has no triangle. If connected, it is a four-vertex path P4 or an unbalanced signed four-cycle C4; if disconnected it is two disjoint edges.
- In the connected P4 case, order the four classes along its path, and let B=A|K in normalized signed basis p_i/sqrt(n_i). Its coefficient b_14 between opposite path endpoints must be zero. The other two unchanged offdiagonal coefficients b_13,b_24 (within the bipartition sides) may be arbitrary as far as the rooted-spectral condition is concerned.
- In the C4 case order around the cycle; its two unchanged coefficients b_13,b_24 are unrestricted by this condition.
- In the two-edge case the unchanged cross couplings form a matching, as previously established.

In every surviving case a diagonal sign assignment in the normalized basis conjugates the invisible restrictions of A,A'. For either connected case the assignment is precisely negating one bipartition side and fixing the other. It extends to a full orthogonal involution fixing the walk space. Conversely the described restriction patterns suffice for equality of full spectra and matched diagonal resolvents, when A,A' agree on the walk space. They do not by themselves suffice for ordinary deck equality.

## 2. Cubic diagonal moments exclude every odd changed triangle

In the normalized signed basis, the diagonal entries of B,B' agree. Whenever C_ij!=0, the actual binary A cross block X_i-X_j is forced to the complementary checkerboard. Balance and normalization give

```math
b_{ij}=-C_{ij}\sqrt{n_i n_j}/2,
\qquad b'_{ij}=-b_{ij}.
```

If C_ij=0, the block is unchanged and b'_{ij}=b_{ij}, possibly nonzero. All diagonal squares and offdiagonal squared entries coincide.

The [ordinary deck extraction](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md) gives equality of full characteristic polynomials and matched diagonal resolvents, and both adjacencies agree on the walk space. Every projected coordinate of a site in X_i is plus or minus the normalized p_i direction multiplied by 1/sqrt(n_i); hence the matched diagonal resolvent equalities imply equality of all diagonal powers of B,B' at their four normalized basis sites.

For a real symmetric B, the exact cubic diagonal formula is

```math
(B^3)_{ii}=b_{ii}^3+\sum_{j\ne i}(2b_{ii}+b_{jj})b_{ij}^2
+2\sum_{j<k,\ j,k\ne i} b_{ij}b_{jk}b_{ki}.
```

For each triple T of indices, let t_T be its product of three offdiagonal entries if the number of changed C edges in that triple is odd, and zero otherwise. Equality of the cubic diagonals states sum_{T containing i}t_T=0 for every i. This is the linear system J_4-I_4 on the four variables indexed by the omitted vertex of the triple, and J_4-I_4 is nonsingular. Hence every t_T=0.

If a triple in C had three nonzero edges, all three corresponding coefficients in B would be nonzero, and its odd-changed triple product would be nonzero, contradiction. Thus C support triangle-free. More generally every triple having exactly one changed edge must have at least one of the other two unchanged couplings zero.

The possible four-vertex connected triangle-free support graphs are P4, the three-leaf star and C4: a connected graph has at least three edges, a triangle-free graph on four vertices has at most four, and those exhaust the trees or cycles at those sizes. A signed star has rank two, not four. A signed C4 has rank four exactly when the sign product around the cycle is -1: its 2-by-2 cross block has all entries +/-1 and is invertible precisely when its determinant is nonzero, equivalently the two products of diagonally opposite entries have opposite signs. If disconnected, there can be no isolated active representative row, and each nontrivial component has rank at least two, hence there are exactly two edges.

This proves the first assertion; it also rules out every complete signed four-type core, regardless of its inertia signature.

## 3. The path endpoint coupling must vanish

Suppose C has path support 1-2-3-4. The nonzero changed coefficients are b_12,b_23,b_34. In the triple (1,2,4) there is exactly one changed edge, so b_12 b_24 b_14=0. In (1,3,4) similarly b_13 b_34 b_14=0. Since b_12,b_34 nonzero, b_14!=0 would force b_13=b_24=0.

In that event B has precisely a four-cycle as its offdiagonal support, with three changed coefficients on the path and the unchanged endpoint coupling b_14. In the determinant expansion, the diagonal-only terms and transposition terms use only unchanged diagonals or squared offdiagonal entries. Three-cycle terms vanish because this support has no triangles. The two oriented four-cycle terms sum to -2 b_12 b_23 b_34 b_14, a nonzero number that changes sign between B and B'. These are the only terms that can change. Thus their determinants would differ, contradicting full cospectrality and agreement on the walk space, which give the same characteristic polynomial on K. It follows b_14=0.

Consequently the diagonal sign assignment + on indices 1,3 and - on 2,4 flips exactly the mandatory path edges and preserves all unchanged possible b_13,b_24. The alternate assignment works as well. The C4 case has exactly the same bipartition flip with unchanged diagonal chords. In the disconnected two-edge case, every triple has one mandatory edge, and the t_T=0 condition is exactly the cross-matching restriction proved in the preceding two-rectangle note; its diagonal sign assignment is supplied there.

In each case conjugation by the diagonal sign matrix takes B to B'. Such a sign matrix preserves all diagonal resolvents and the spectrum. Extending by identity on the common walk space gives the full orthogonal involution and the stated converse for the rooted-spectral conditions. When the two negated support classes both have size two, their reflections are literal transpositions on those pairs, hence the conjugator is a graph isomorphism. For other sizes this conclusion is not asserted.

## 4. Scope and audit

The low-rank signed adjacency classification is established by [Stanić, 2026, Thm 4.3](https://amc-journal.eu/index.php/amc/article/download/3666/2272). We use the ordinary deck's additional diagonal spectral information to constrain the possible invisible restrictions, and credit the prior [ProofAtlas quadratic-frame and higher-rank direction](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/). The signed support classification or diagonal spectral symmetry by itself is not ordinary reconstruction. Bounded primary searches today found no accepted full result or exact prior identification of this deck-specific restriction; priority uncertain.

Audit: projective row class entries differ only by signs because some ternary coordinate in each is nonzero; the signed indicator realization is symmetric, with zero entries within each class by the original zero diagonal. Full rank yields individual class balance, unlike singular larger cores. The cubic equations match basis-index diagonal powers, not only the total trace. The all-four-triples linear system is nonsingular even when some t_T are zero from even sign changes. In the hypothetical path with b_14!=0, the triple equations eliminate both diagonals of the four-cycle, so the determinant's changing four-cycle contribution has no other changing triangle or cycle terms to cancel it. Sign assignments affect the normalized invisible basis only; no survivor labels or ordinary card match are inferred from conjugacy. Three surviving support types, repeated walk rows and higher corank remain to be analyzed in the broader campaign. Keep on research.

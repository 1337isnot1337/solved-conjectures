# Projected clean-card completion without a full-rank hidden stack

**27 December 2026 partial checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Uses the ordinary clean hidden-card model of [COLOR-PENCIL-TRANSFER.md](COLOR-PENCIL-TRANSFER.md). Unlike the separate residual sign-lock criterion, this does not assume color invariance of the common invisible space or a one-dimensional residual per color. No independent review, formalization, priority claim, or general solution.

## 1. A single actual card and its observed local data

Assume all hidden deletions are clean and the persistent boundary labels are available, as required for the full column reconstruction in the preceding note. For each full hidden occurrence i its paired multivariate response and diagonal are known:

```math
b_i(x)=VE(x)e_i,\qquad a_i(x)=E_{ii}(x),
\qquad E(x)=(D(x)-A)^{-1}.
```

The full incidence type of each occurrence follows from its leading coefficient on the common diagonal x_c=z. Choose one recognized card omitting v. Its omitted occurrence's b_v,a_v and boundary incidence are known directly from that card, even if another card has the same data. Remove one occurrence of this data from the full inventory; no unique full label for v is needed. Let A_0 and V_0 be this actual surviving hidden adjacency and augmented observation matrix, in any fixed order of the card vertices, and E_0=(D_0-A_0)^(-1). Compute for every actual card vertex j

```math
c_j=V_0E_0e_j,\qquad d_j=(E_0)_{jj},
```

and retain its persistent color. These are known exactly as rational functions.

A possible completion adds the omitted vertex with its known original anchor incidence and a binary hidden neighbor vector n on the actual surviving card. Write t=E_0 n. The block inverse formula for a genuine completion gives, if full site i is represented by actual card site j,

```math
c_j=b_i-b_v t_j,\qquad d_j=a_i-a_v t_j^2.
```

Here t_j=E_{vi}/a_v. Also

```math
n^TE_0 n=x_{c(v)}-1/a_v,
\qquad V_0E_0 n=b_v/a_v-Ve_v.
```

The omitted vertex has zero adjacency diagonal; x_{c(v)} is its known color potential. On the common diagonal x_c=z, t_j has expansion n_j/z+O(z^(-2)), with all coefficients nonnegative integers since t=(zI-A_0)^(-1)n. The t functions cannot be selected independently of a single binary vector n.

## 2. Exact compatibility graph and forced edge allocation

A full surviving fingerprint (color,b_i,a_i) and an actual card fingerprint (color,c_j,d_j) are compatible only if their colors agree and b_i-c_j is a scalar multiple t_{ij} of b_v over the function field. This scalar is unique because the distinguished ones response is not identically zero. Require in addition d_j=a_i-a_v t_{ij}^2 and the necessary common-diagonal leading term and nonnegative-integer walk coefficients just stated. For the leading-edge test only finitely many initial terms are needed; the entire rational identity is exact. Testing nonnegative coefficients to a finite horizon is only a necessary filter, not proof of positivity of all orders. The results below remain valid if this filter is omitted or weakened.

Build the compatibility bipartite graph after collapsing equal full fingerprints and equal card fingerprints to capacity nodes. A genuine completion gives nonnegative integer edge multiplicities with sums equal to both node inventories; within each capacity group the individual occurrences are interchangeable at the fingerprint level, not necessarily graph-automorphic.

**No four-cycle lemma.** Distinct full fingerprint classes have at most one common card fingerprint class. Indeed if their b's coincide, then compatibility with the same card fingerprint fixes t to the same value and forces their a's equal, contrary to distinctness. Otherwise their difference must be a nonzero multiple tau of b_v for any shared card point. Denote the two full fingerprints by (b_i,a_i),(b_h,a_h). For a shared card point the response identity and diagonal identity imply

```math
t_{ij}-t_{hj}=\tau,
\qquad
a_i-a_h=a_v(2\tau t_{hj}+\tau^2).
```

Thus t_hj=(a_i-a_h-a_v tau^2)/(2a_v tau) is fixed. Both c_j=b_h-b_v t_hj and d_j=a_h-a_v t_hj^2 are then fixed, which determines the entire compatible card fingerprint class. This proves the assertion over the function field, without a numerical branch selection.

In particular if the compatibility graph is a forest its feasible integer allocation is unique, by successively subtracting the forced capacity at a leaf. More generally every bridge has fixed allocation and the remaining differences of feasible flows lie on cycles of length at least six. Allocation alone may not identify the neighbor bit within a repeated card fingerprint class, since different contributing full fingerprints could give different bits for its occurrences.

A sufficient actual-graph criterion is that **for each card fingerprint class, all edges that can have positive multiplicity in a feasible allocation prescribe the same coefficient [z^(-1)]t_{ij}**. Then each actual vertex of that card class has a forced neighbor bit, even if its full correspondence is not forced. The feasible allocation restriction can be tested by standard finite integer flow with the known capacities and a lower bound one on the tested edge. A genuine completion exists, so a forced bit is the actual bit. The supplied card together with this vector n and the known omitted anchor incidence reconstructs the graph.

This criterion does not assume distinct full b columns, a full-rank walk matrix, or the spectral residual hypotheses. Different compatible allocations can still yield nonisomorphic completions when a repeated card class has mixed bits; no uniqueness is claimed in that case.

## 3. Group sum and square probes even when the allocation is ambiguous

In fact the main linear constraints do not require solving any compatibility matching.

Group the full surviving fingerprint occurrences by persistent color and the projection of b_i modulo the one-dimensional function-field span of b_v. Group the actual card vertices by their same color and the projection of c_j modulo b_v. The two projected multisets, with multiplicity, must agree by the deletion identity. Let P be a group on the full side and J_P its actual card group. Matching within these groups need not be known.

Summing each deletion equation over the group gives exact known scalars

```math
\sum_{j\in J_P} t_j
=\frac{\sum_{i\in P}b_i-\sum_{j\in J_P}c_j}{b_v},
\qquad
\sum_{j\in J_P} t_j^2
=\frac{\sum_{i\in P}a_i-\sum_{j\in J_P}d_j}{a_v}.
```

In the first expression division of vectors means taking the unique multiple of b_v (use the distinguished ones component). The computed scalars are jointly tied to the actual card groups. There is no subtraction of independently matched fingerprint components.

Let U be the matrix of indicator rows of the actual groups J_P. These disjoint groups partition the surviving card vertices and refine their literal persistent colors. Since t=E_0 n, all entries of U E_0 n are known. This is a new set of card-side linear probes; U need not equal, or have its rows in the original row span of, V_0. The diagonal sum supplies the additional quadratic forms

```math
n^T E_0 \operatorname{diag}(1_{J_P}) E_0 n
```

individually for every group P. The symmetry of E_0 justifies the expression. Its values are exact rational functions, not squared norms taken at an arbitrary complex parameter.

Clear the known nonzero determinant of D_0-A_0 in the linear equations, and stack all polynomial coefficient rows of U adj(D_0-A_0) into a matrix M. The corresponding known coefficient vector is y. Every possible card completion satisfies M n=y. Its rank and kernel are directly computed from that actual card with the projection groups; this is a different matrix from the full-graph coefficient stack C.

- If M has full column rank, n is unique. More generally, if ker M contains no nonzero ternary vector, at most one binary vector solves M n=y. Existence makes it the actual one.
- Even if binary vectors remain, test the group square equations, the full self-energy n^T E_0 n=x_{c(v)}-1/a_v, the observed original incidence responses, and any other actual-deck constraints. They are all necessary.
- If the sole residual direction of ker M is generated by a vector whose nonzero absolute coordinates are not all equal, the ternary condition holds immediately. If instead it is generated by a two-coordinate difference, the only possible distinct completions are actually isomorphic, as proved in section 4.

There is no claim of polynomial-time feasibility testing of an arbitrary binary system. The rank criteria and ordinary linear equations are exact sufficient certificates. Different projected groups can create many more probes than the original boundary incidence. A group containing just one card site already supplies its full t_j, and hence its exact missing adjacency bit.

## 4. Two-coordinate residuals are genuine twin swaps

Suppose ker M is one-dimensional and a nonzero ternary difference of two possible binary n vectors has support two. Because the indicator rows U themselves occur in the common-diagonal leading term of U E_0, its kernel consists of vectors summing to zero within every group. Hence this difference is a scalar multiple of h=e_i-e_j for two card vertices in the same group, and in particular in the same original color. Thus D_0(x)h=x_{c(i)}h.

For all parameter values U E_0 h=0. The identity U E_0 A_0=U E_0 D_0-U then gives U E_0 A_0 h=0. As ker M is exactly this common annihilator, A_0 h belongs to the same one-dimensional kernel. Thus h is an eigenvector of the symmetric binary zero-diagonal adjacency of the actual card.

For every site outside i,j, this eigenvector equation says that its adjacencies to i and j are equal. Consequently swapping i,j is an automorphism of the card; it preserves the persistent color and all original anchor incidences (they are encoded in that color). Two binary vectors differing by a nonzero multiple of h have complementary entries (1,0) and (0,1) at these positions and agree elsewhere, so this same swap takes one entire missing-neighbor vector to the other. The augmented decorated graphs are isomorphic. This also proves reconstruction even though the unique labeled completion test fails.

For a larger-support one-dimensional kernel, a ternary direction must have equal absolute nonzero values and balance in each projected group. Missing neighbor masks may still differ by that direction, and the above two-site transposition proof does not apply. No extrapolation to that case is made.

## 5. Attribution and audit

The standard vertex-deletion resolvent/total-walk identities appear in [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/), equations (1)–(3). [Wang–Wen–Guo 2025, Theorems 3 and 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) addresses generalized rooted cospectrality and reconstruction by extension of a card. [Weinstein 1975](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) gives classical color refinement reductions; [Burgarth 2017](https://arxiv.org/pdf/1709.02932) gives boundary forcing. The parabola/no-four-cycle calculation is also related to the earlier full/pruned fingerprint method in this same campaign; the new scope here is its use on individual clean hidden deletions after the matrix-valued multivariate extraction, and the additional projected card-side group rows and squares available without matching. These are sufficient criteria, not proven novel as separate algebraic facts. Bounded direct prior-art search found no exact statement of this combined extraction, but priority remains uncertain.

Audit: the chosen card is a recognized ordinary card, with actual labeled boundary rows. Full fingerprint inventories are paired by card occurrence with multiplicities. The omitted occurrence is removed exactly once regardless of repeated full fingerprints. All projections are over the function field with a nonzero b_v, not a numerical ratio. The compatibility graph collapses equal complete fingerprint classes; a feasible allocation need not itself define a graph realization, hence all comparisons are necessary filters. Group-level sums and squares hold without choosing individual matches. The linear equation uses known actual E_0, not an assumed full adjacency or unknown n in the coefficients. The twin argument requires one-dimensional common annihilator, same color and two-coordinate support; it does not infer an eigenvector from a one-variable rank hypothesis alone. This remains partial work on the general conjecture, pending independent review and consolidation.

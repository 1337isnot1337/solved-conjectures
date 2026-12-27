# Every rank-two adjacency ambiguity is confined to a single persistent color

**27 December 2026 partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Uses the ordinary-derived persistent colored response and mutual line-sum obstruction from [RESIDUAL-COLOR-LINE-RECONSTRUCTION.md](RESIDUAL-COLOR-LINE-RECONSTRUCTION.md). No assumption that the common invisible space is color-invariant. Self-audited only; independent review and formal verification absent; general conjecture unresolved.

## 1. Rank-two symmetric zero-diagonal differences

In the complete persistent colored deck model let A,A' be two possible same-deck adjacency matrices aligned by their recovered full response columns and diagonals. Assume all full b_i columns are distinct within their colors, so all omitted cards are individually identified. Write Delta=A'-A and let K be the known common constant-coordinate response kernel. The row equation gives B Delta=0, hence range(Delta) is contained in K.

If Delta is nonzero of rank at most two, it must have rank exactly two: a symmetric real rank-one matrix with zero diagonal is zero. Its two nonzero eigenvalues are opposite by trace zero. Let them be lambda,-lambda with lambda>0, with corresponding unit orthogonal eigenvectors u,v. Then, putting

```math
f=\sqrt{\lambda/2}(u+v),\qquad
g=\sqrt{\lambda/2}(u-v),
```

we have Delta=f g^T+g f^T. The zero diagonal implies f_i g_i=0 for every coordinate. Thus f,g are nonzero with disjoint supports X and Y. The only nonzero entries of Delta form a complete bipartite rectangle between X,Y (and its transpose). This structural rank statement is classical; the nonzero support pattern is a zero-diagonal rank-two matrix graph.

Because Delta is an adjacency difference, every entry in that rectangle is +1 or -1. The nonzero absolute values of f on X must therefore be constant, and those of g on Y reciprocal. Rescale f,g inversely, obtaining both vectors with entries in {0,+1,-1}, without changing Delta. Their span is exactly range(Delta), so f,g belong to K. In particular their entries sum to zero separately in every color because the leading observation matrix contains all color indicators. This gives balanced sign counts on every nonempty same-color portion of either support.

## 2. Ordinary cards force the entire rectangle into one color

The previous projection-sum extraction applies to any two same-deck candidates, irrespective of the invariance of K. For omitted vertex i and any same-color group P of surviving full sites with equal projection of b_j modulo the function-field line of b_i,

```math
\sum_{j\in P}(E'_{ij}-E_{ij})=0.
```

Take the common-diagonal z^-2 coefficient to get

```math
\sum_{j\in P}\Delta_{ij}=0 .
```

This is an exact equation derived from one actual identified omission and its surviving response multiset. It also holds with rows and columns reversed.

Suppose for two distinct persistent colors c,d that X_c=X intersect c and Y_d=Y intersect d are both nonempty. For i in X_c, its nonzero row entries are precisely f_i g_j at j in Y, so the group-sum equations in color d imply that the g weights on the Y_d response points have zero line sums along b_i. Reverse: for j in Y_d, its nonzero column entries are precisely f_i g_j at i in X, giving zero line sums of the f weights on X_c along b_j.

The response points in each support are distinct and their corresponding class-indicator components have distinct leading directions. By the exact specialization and nearby injective planar projection in [RESIDUAL-COLOR-LINE-RECONSTRUCTION.md](RESIDUAL-COLOR-LINE-RECONSTRUCTION.md), these yield finite nonzero weighted point sets in separated cones with mutually vanishing line sums. The geometric impossibility lemma there excludes them. Notice that it is not necessary for the entire c-by-d block of Delta to have rank one: if X and Y both meet c,d, the row restricted to X_c still sees only the Y-side weights, and the column restricted to Y_d only the X-side weights. Unused entries contribute zero to these particular row/column equations.

Therefore X_c and Y_d cannot be simultaneously nonempty for any distinct c,d. Since both X,Y are nonempty, choosing a color of X forces all Y into that same color, and then choosing a vertex of Y forces all X there as well.

**Rank-two confinement theorem.** Any nonzero same-deck adjacency difference of rank at most two, under the individually distinct full responses hypothesis, is supported entirely in one persistent color. Its shape inside that color is a complete signed bipartite switch between two disjoint balanced supports. No invariant-kernel hypothesis, residual block spectral simplicity, or distinct aggregate card spectra of different omitted types beyond the proven response labeling is assumed.

In particular, if dim K<=2 and K is not contained entirely in the coordinate space of any single color, the graph is reconstructible: rank one is impossible, and a rank-two difference would have range exactly K and the theorem would confine all of it to one color. This includes the non-color-invariant case of corank two. Corank one is already reconstructed by the earlier zero-diagonal argument.

More generally, let s_min be the minimum support size of a nonzero constant vector in K (when K is nonzero). A rank-two difference requires its color to contain two disjoint K-supports, each of size at least s_min. So if dim K<=2 and every color has size less than 2 s_min, reconstruct as well. In the binary case just proved, each support is sign-balanced and has even size. If it had size two then its two b columns would coincide from Bf=0 or Bg=0, contrary to distinctness. Thus each side must contain at least four sites, giving another (weaker) exclusion when no color can accommodate both. The theorem is structural and not a numeric record or a general small-color reconstruction claim.

## 3. Same-color exclusion when the two response sets are projectively separated

The two cone argument can also apply to a candidate rectangle wholly within one color. Suppose its two response-support sets can be separated in the following precise sense. At a defined real evaluation of the full response variables, the ones components of all relevant b_i are positive, and there is a real linear functional ell such that the real ratios ell(b_i)/ones(b_i) for i in X all lie strictly below the corresponding ratios for j in Y (or strictly above). A common-diagonal large positive real value makes the ones components positive, but existence of this separator is an additional hypothesis.

Then the candidate rank-two difference is impossible.

Indeed the same row and column group sums within this one color imply mutual vanishing line sums for the f and g weights on X,Y, since Delta has no nonzero entries within either support and self-pairs are excluded. Specialize in a small open neighborhood of the witness to keep all rational response points distinct and preserve positivity and strict separation; generic defined values exist by the nonzero rational differences. Project linearly to the two coordinates (ones,ell). If this merges any of the finite distinct points within a support, perturb the map slightly to be injective there while preserving all strict inequalities; avoid the finite union of proper linear subspaces given by the point differences. The original function-field line groups map to real lines parallel to the corresponding projected response, with zero sums retained under harmless mergers.

The geometric lemma of [RESIDUAL-COLOR-LINE-RECONSTRUCTION.md](RESIDUAL-COLOR-LINE-RECONSTRUCTION.md) holds in this more general setting as well. Both point sets now have positive first coordinate and their slopes lie in disjoint intervals, one below the other. For each distinct direction from X, zero line sums on Y force parallel supporting polygon edges in that direction. Orient the edge with positive first coordinate; these edges lie in a contiguous angular chain of the convex hull of Y. On each such edge p to p+t the slope of t lies strictly below the slope of p, so

```math
\det(p,p+t)=p_1t_1(\operatorname{slope}(t)-\operatorname{slope}(p))<0.
```

Both endpoints have positive first coordinate, so the slope strictly decreases along the chain. As before this yields at least one more distinct radial direction in Y than in X. Reverse the roles, with slope strictly increasing, to get the opposite additive-one inequality. If either hull is a segment, its only possible direction gives a single direction and two distinct endpoint rays by strict separation; a one-point hull is inconsistent with its nonzero weight. The contradiction includes these degenerate cases. Thus disjoint strict projective slope ranges, not the particular horizontal/vertical cones from the earlier proof, suffice.

This is a necessary condition on a genuine within-color rank-two ambiguity: its two normalized response-support point sets cannot have a strict affine separating functional of this kind at any defined positive-ones evaluation. Equivalently, at each such evaluation where the points are distinct, their normalized convex hulls must intersect (finite convex hulls in the affine hyperplane ones=1 admit a strict separator when disjoint). This is a testable additional obstruction conditional on the support partition. It does not prove that all two-support decompositions are separated, and it remains possible that a within-color residual common kernel has dimension two and satisfies none of the previous uniqueness criteria.

## 4. Prior art and audit

Classical zero-diagonal rank patterns are treated in [Grood–Harmse–Hogben–Hunter–Jacob–Klimas–McCathern, Minimum rank with zero diagonal, Electronic J. Linear Algebra 27 (2014)](https://www.emis.de/ft/34536), especially section 2 on low ranks; the elementary spectral factorization used above is not claimed new. Earlier ordinary-card and spectral reconstruction work [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/), [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) and classical zero-line-sum tomography [Stolk–Batenburg 2010](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf) are also credited. The distinct step is using the actual card constraints on **each opposite support** of a rank-two difference to prove monochromatic confinement, and then applying the separated-response obstruction inside one color. Bounded targeted searches found no precise matching earlier theorem; priority remains uncertain.

Audit: rank two with trace zero gives a real indefinite two-line factorization; zero diagonal gives disjoint supports, and ternary entries force uniform magnitudes on the rectangle. The row-equation implies both factors are in K even without invariance. Group equations compare the same identified omitted vertices and are used only at the exact common-diagonal coefficient. For the cross-color contradiction, row/column restrictions to one sign-support set are justified by the actual zero pattern of Delta, not by discarding unknown terms from arbitrary matrices. For the same-color comparison, the line group includes only surviving j!=i, and opposite support sites are all distinct from the omitted vertex; same-side weights are zero. Positive coordinate and strict projective separation persist under generic nearby specialization/projection, and line sums survive group mergers. The rank-two restriction does not exclude higher-rank differences or same-color supports lacking separation. Keep on research pending independent review/consolidation. General Kelly–Ulam remains open.

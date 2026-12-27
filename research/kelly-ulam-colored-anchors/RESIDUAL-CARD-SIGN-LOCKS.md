# Ordinary-card sign locks for the residual color-pencil family

**27 December 2026, partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This goes beyond aggregate transfer measurements by using the actual surviving vertices in each recognized clean hidden card. It refines [RESIDUAL-COLOR-PENCIL-SWITCHING.md](RESIDUAL-COLOR-PENCIL-SWITCHING.md). No general conjecture solution, independent review, formal verification, or priority claim.

## 1. The remaining exact transfer ambiguity and the stronger card data

Retain the complete clean hidden-card hypotheses, including persistent color labels derived from the original boundary incidence. The full multivariate response B(x)=V(D(x)-A)^(-1) has canonically paired column occurrences b_v. The common coefficient kernel K is invariant under the color projections P_c and has at most one invisible line in any color c. Let L=K-perp, and for every nonzero K_c choose a unit vector u_c supported on c and with zero sum. Its support size is s_c. The known visible restriction A_L and the residual symmetric matrix S describe the full hidden adjacency.

Write E=(D-A)^(-1), E_L for its visible restriction extended by zero on K, R=(diag(x_c)-S)^(-1) for the residual resolvent, and a_v=E_vv. The exact transfer fiber is contained in the sign choices Q=diag(q_c) relative to a reference compatible realization, with S'=QSQ. All compatible candidates share A_L and D, the same b_v and a_v, and the same paired aggregate card functions p_v,F_v. Binary feasibility already locks certain sign products (see the preceding note). This does not ensure equality of the ordinary cards.

In an actual supplied clean card that omits v, we can compute much more: for each individual surviving hidden vertex j in that card, its response column c_j=V_{-v}(D_{-v}-A_{-v})^(-1)e_j and its diagonal entry a'_j, and its persistent color. The whole multiset of these paired fingerprints in any given color is known. We can also keep these fingerprints as vertex labels on the corresponding induced color class of the supplied card.

## 2. A large invisible support identifies the omitted vertex on its own

If b_v=b_w as multivariate functions, then B(x)(e_v-e_w)=0 identically, so e_v-e_w lies in K. The leading common-diagonal coefficient of b identifies the color (the augmented rows include each class indicator). Hence v,w belong to the same color c. If distinct, their difference is supported on two coordinates and must span K_c.

It follows that for **every** vertex v in a color with an invisible line of support size>2, the full response b_v is distinct from that of any other vertex. Thus any same-deck realization must pair its ordinary clean deletion of this v with the same response-labeled v, not an arbitrary deletion within its color. This follows from the exact extraction on the same card occurrence. There is no assumed surviving-vertex labeling in that card.

Support-two lines may have coincident b columns at their two support sites; we do not use those deletions in the sign-lock argument below unless the deleted site's response is separately known to be unique.

## 3. A pair of colors gives an exact one-bit test in each identified card

Choose v in the support of u_c in a color with s_c>2, and another residual color d!=c. In the reference realization,

```math
E_{vi}(x)=(E_L)_{vi}(x)+(u_c)_v(u_d)_i R_{cd}(x)
\quad (i\in d).
```

For a sign candidate the same formula holds with R_cd replaced by epsilon R_cd, where epsilon=q_c q_d. All other gauge signs are immaterial for this entry.

The principal-deletion resolvent identity gives, for a surviving vertex i in d,

```math
t_i(\epsilon)=\frac{(E_L)_{vi}+\epsilon (u_c)_v(u_d)_i R_{cd}}{a_v},
\qquad
c_i(\epsilon)=b_i-b_v t_i(\epsilon),
\qquad
a'_i(\epsilon)=a_i-a_v t_i(\epsilon)^2 .
```

Both possible sets of predicted fingerprints are explicitly computable from one reference binary candidate and the known visible and residual decomposition. For this pair of colors and this actual omitted-vertex card, compare the observed multiset of (c_j,a'_j) in color d with each of these two multisets, preserving multiplicity. A stronger test compares the induced graph on d with these pairs as vertex labels: the within-color adjacency is unchanged under every sign choice, so this comparison too depends only on epsilon. No cross-card vertex identification is needed.

If exactly one sign passes, the corresponding sign product q_c q_d is fixed for every ordinary deck realization. If both pass this test adds no restriction. If neither passes the reference has not represented a valid transfer fiber, since an actual realization must pass one. The test is necessary, not a claim that every passing gauge is an ordinary deck mate.

Because the full gauge family is finite, one can begin with any binary reference candidate from the preceding note, including one not yet verified to match the ordinary deck. Pair constraints can then have either sign relative to that reference. Solve the joint sign equations; existence of the original graph ensures consistency. Relative to any feasible assignment the forced relations on differences are equality of signs. In particular the extra constraints can be incorporated in the locked-component criterion of the preceding note. They may lock pairs not directly adjacent in the support graph of S.

## 4. A reference-independent line-sum obstruction

There is a particularly economical sufficient sign lock that does not require enumerating card-fingerprint matchings.

Work over the rational function field in the x variables, extending the constant field by the algebraic coordinates of the chosen normalized u vectors if necessary. For fixed omitted v, group the full vertices i in d by their projected response

```math
[b_i]_v\in\mathbb F^k/\mathbb F b_v,
```

where k is the number of augmented observation rows. Since c_i=b_i-b_v t_i, each surviving vertex of the actual card has exactly the same projection as its full response. The grouping has no dependence on the candidate signs. In particular the observed response columns can be assigned to their projection classes, including multiplicities, without knowing the individual vertices.

Let P be any such full class of vertices of d. Summing c_i(epsilon) over this class gives

```math
\sum_{i\in P}b_i-\frac{b_v}{a_v}
\left(\sum_{i\in P}(E_L)_{vi}
+\epsilon (u_c)_v R_{cd}\sum_{i\in P}(u_d)_i\right).
```

All but epsilon are known relative to the reference. Therefore if R_cd is not identically zero and the last sum is nonzero, the measured sum on this actual card determines epsilon uniquely. The same conclusion follows by comparing two arbitrary same-deck realizations, with their relative q's, without choosing a reference that passes any other card tests.

Consequently opposite relative signs on c,d with s_c>2 can occur between same-deck realizations only if

```math
\sum_{i\in P}(u_d)_i=0
```

for **every** projection class P and **every** v in the support of u_c. This is an intrinsic test from their common B, K and residual support. The orientation chosen for u_d does not affect whether the sum vanishes.

If c and d are in the same connected component of the off-diagonal support graph T of S, R_cd is nonzero. To prove this without genericity assumptions, take a shortest path in T from c to d. It is chordless. Expand R as the formal series (I-D_K^(-1)S)^(-1)D_K^(-1) in y_c=1/x_c. The coefficient of the product of y's over the path's distinct vertices in R_cd comes from a walk with exactly these vertices each once. The induced path has exactly one such walk from c to d, and its edge product is nonzero. Loops cannot contribute to this square-free monomial. If c and d lie in different components the entry is identically zero. This justifies testing connected pairs even if S_cd=0.

**Card-locked reconstruction criterion.** Add an edge cd to the locked graph whenever c,d are in the same component of T, at least one of the two supports is larger than two, and from that larger support as omitted source there is a projection class with nonzero signed sum on the other line. (Test both directions when both are larger than two.) Also add any other forced pair relations from section 3. If in each component of T the colors whose invisible support exceeds two all lie in a single connected component of this enlarged locked graph, then every ordinary deck realization is color-preservingly isomorphic. Indeed its relative q's must be constant on these locked components. Reverse all signs in a T component if necessary to make every larger-support color unflipped, without changing its residual S'. The only remaining reflections have support two and are actual same-color transpositions. This is a reconstruction theorem under the stated checkable hypotheses, not an assertion that every residual component satisfies them.

## 5. Direction-packing and independent-direction obstructions

Suppose both s_c and s_d exceed two and c,d are in the same T component. Full response columns within either support are pairwise distinct by section 2. Let k_c be the number of distinct one-dimensional directions generated by b_v for support v of u_c. Let r_c be the rank over the function field of these vectors. Define k_d,r_d analogously. Let n_d^+ and n_d^- be the counts of positive and negative entries of u_d; both nonzero because its sum is zero.

If relative signs on c,d are opposite, section 4 says that the finite signed measure

```math
\sum_{i\in\operatorname{supp}(u_d)}(u_d)_i\delta_{b_i}
```

has zero line sums in every direction b_v of the source support. Fix any positive support point. In each of the k_c directions its line must contain a negative support point. The same negative point cannot serve two distinct directions, since the two points are distinct. The same argument from a negative point bounds the positive count. Hence

```math
k_c\le \min(n_d^+,n_d^-),\qquad
k_d\le \min(n_c^+,n_c^-).
```

For a free binary block the supports are balanced, so the applicable bound is s_d/2 (and s_c/2 in the reverse direction). In particular both supports having pairwise projectively distinct responses forces a card lock, regardless of their relative sizes.

There is also an independent-direction bound. A nonzero finitely supported signed measure on a vector space over a field with zero sums along r linearly independent directions has support at least 2^r. To see this, extend these directions to a basis and use the resulting coordinates. Slice by the last of the r direction coordinates (and, if present, hold all other coordinates fixed in a nonempty affine slice of the span of the directions). The remaining r-1 zero-line constraints hold independently within each slice. At least two nonempty last-coordinate slices are necessary because any nonzero point needs cancellation on its last-direction line. Induction from r=0 therefore gives at least 2^r points. This is the elementary independent-axis case of classical discrete-tomography switching components, not a novel tomography theorem.

Apply the bound to a basis of the source directions. The support points are distinct, so opposite relative signs require

```math
s_d\ge 2^{r_c},\qquad s_c\ge 2^{r_d}.
```

Failure of any of these inequalities supplies an intrinsic card lock in section 4. These bounds involve rank over the actual function field, not the real coefficient-space rank from the reconstruction stack. No identification of the two ranks is made. For support-two colors, distinctness of their two response columns need not hold, so the two-sided direction argument is deliberately restricted to larger supports.

## 6. An illustrative genuinely nonpermutation transfer ambiguity eliminated by cards

Take two hidden color classes c,d, each with four vertices with unit residual directions (1,1,-1,-1)/2. Put a complete checkerboard block between c,d, joining equal signs, and no edges within either class. For each of these classes attach two additional hidden vertices of distinct singleton colors. In each class label its four vertices 1,2,3,4; join the first singleton to sites 1,3 and the second singleton to sites 1,4. Use no other hidden edges.

The class sums and the two singleton-neighbor count vectors in each four-site class are linearly independent and orthogonal to its residual direction (the latter count vectors are (1,0,1,0) and (1,0,0,1)). By the rank certificate of the preceding note the visible coordinate space contains their whole three-dimensional complement; singleton coordinates are directly observed. The two lines are A-invariant as a joint space and D-invariant, since the checkerboard sends one line to twice the other while singleton couplings kill each line. Thus these are exactly the invisible lines. Their cross block is free, and each line has support four, so the earlier binary lock criterion alone does not reconstruct. The opposite checkerboard gives the same paired multivariate transfer measurements. It is not color-isomorphic: the adjacency to the two singleton colors separately gives all four sites of each class distinct signatures, so a color-preserving isomorphism would have to fix them in the full graph.

Nevertheless in a card deleting a recognized vertex of c, the two singleton colors adjacent to d survive. Their adjacency signatures still label every vertex of d. The degrees in color c of the individual d vertices differ between the two checkerboards in this card: the full degree is two and the omitted adjacency flips. Thus the cards differ. Equivalently in the response projection test, two distinct d sites cannot have equal projected response modulo b_v: at least one of the two d-singleton observer rows distinguishes them at common-diagonal order z^-2, whereas b_v in those rows has zero coefficients at z^-1 and z^-2. A possible proportionality scalar for b_i-b_j must be O(z^-1) since both have the same color leading coefficient and the ones response of b_v starts 1/z. Hence it cannot produce that singleton-row difference. All projection classes on d are singletons and sign locking follows.

This setup can again be realized with a clique of tagged boundary anchors using distinct persistent incidence patterns of weight at least two for the six hidden colors. All hidden bare-core vertices have internal degree at least two plus boundary neighbors, so all hidden deletions are clean. This is a transparent illustration of the extra card information, not a claim that the family falls outside classical colored reconstruction methods (singleton classes can often be peeled by Weinstein).

## 7. Prior-art reconciliation and audit

[Mudassir Shabbir, August 2026 working note](https://amessbee.github.io/reconstruct/) explicitly studies whether nonisomorphic Godsil–McKay switches can have equal ordinary decks. Its stated criteria include vertex-degree and local triangle statistics, neighbor-degree profiles, and other proper-subgraph invariants; universal GM-deck separation remains open there. We do not claim that universal assertion or novelty for those classical simple tests. [Abiad–Haemers 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p13/pdf/) provides standard orthogonal switching background. [Weinstein 1975](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf), Lemma 5 and Theorems 8–10, already handles rigid/small colored pieces; [Lu 2026](https://arxiv.org/html/2611.01838v1) handles adjacency-degree moment fibers. [Stolk–Batenburg 2010, SIAM J. Discrete Math. 24, 1056–1079](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf), Section 2, and [Hajdu–Tijdeman](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf) describe classical zero-line-sum switching components. The distinct step here is the forced signed line-sum constraint on coordinate-aligned multivariate response points from individual actual clean ordinary cards, and the resulting extra locks on a residual gauge family. Bounded direct searches have not identified an exact equivalent theorem; priority uncertain.

Audit: uniqueness of omitted v is proved via the common coefficient kernel and does not claim that every surviving vertex is canonically labeled. The two sign-dependent multivariate fingerprints are computed via the exact principal-deletion formula, with fixed per-vertex diagonals and a nonzero ones response. The grouped sum needs projection classes over the rational function field, not comparisons at a numerical parameter. The residual cross-resolvent nonvanishing uses independent variables and a unique chordless path monomial, not a supposition that signed paths cannot cancel at a fixed z. The direction argument requires distinct points and uses both positive and negative cancellation; the independent-axis induction permits arbitrary signed real weights. The enlarged lock graph constrains only relative gauge signs within residual support components. No equality of ordinary decks is inferred from passing these tests. No independent review or formalization; remain on research. General Kelly–Ulam and the residual cases not meeting the locks are unresolved.

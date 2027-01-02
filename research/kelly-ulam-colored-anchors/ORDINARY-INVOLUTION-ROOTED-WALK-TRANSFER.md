# Kelly–Ulam: signed resolvent overlap from ordinary singleton cards

2027-01-02. **Research only; general conjecture OPEN.** Further restricted test for the two-doubled-site obstruction of [ORDINARY-INVOLUTION-SKELETONS.md](ORDINARY-INVOLUTION-SKELETONS.md). Unlike geodesic moment tests, this one does not require a sign-sensitive shortest path or degree-separated interior layers. Direct self-audit only; no independent review or Lean verification; priority unverified.

## New criterion

Let K be a prime graph with full automorphism orbits of size at most two. Use the signed antisymmetric block B from the preceding note, and define S(x)=(xI−B)^(-1). Fix distinct two-point orbits i,j, and competing parents obtained by doubling representatives (u,v) or (u,v') in those orbits, keeping the two internal fiber types l,m in {0,1} fixed.

A **recognizable singleton cohort** C is a union of original vertex orbits disjoint from the two marked orbits, such that K-w is prime of order |K|−1 for each w in C and no vertex outside C has a skeleton deletion isomorphic to any K-w with w in C. (In particular one can take a single two-point orbit if its prime deletion type determines its orbit, without having to assume that every automorphism of the card extends.)

If the two candidate parents have the same ordinary vertex deck, then:

- S_ij(x)=0, as in the previous spectral test.
- For every recognizable singleton cohort C, the exact identity
  Σ_{k : paired orbit k included in C} S_ki(x) S_kj(x)=0
  holds in the rational function field.
- Thus if a particular third pair orbit k is such a recognizable cohort and both signed resolvent functions S_ki and S_kj are nonzero, the rival orientation cannot have the same deck. This is equivalent to each of the two pairs of indices having some nonzero cross-power of B, with the lengths possibly different.
- More generally any unmarked cohort whose parent rooted-walk functions are recognizable as a multiset by other ordinary-deck invariants (e.g. isolated degree ranges in both competing candidate parents) gives the same identity. Fixed singleton orbit contributions vanish.

A further sufficient specialization: if the graph of nonzero entries outside the diagonal of S has, for every pair i,j in a signed component with S_ij=0, a common neighbor k whose singleton deletion cohort is recognizable on its own, then the two-fiber obstruction is resolved for all choices of those orbits and both internal fiber types. Combined with the prior M>=3 and sole-fiber results, one obtains all proper inflations for such K whenever the sole size-two fiber case is covered (e.g. its vertex-deleted generalized polynomial or two-round degree profile separates the original orbits). No claim that the common-neighbor condition always holds.

## A. Inputs and source review

Godsil and McKay, *Spectral conditions for the reconstructibility of a graph*, JCTB 30 (1981), 285–289, https://doi.org/10.1016/0095-8956(81)90046-0, Theorem 2.4, recover rooted open and closed walk sequences from the ordinary deck. The current published repository theorem [spectral-width partial proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kelly-ulam-nonmain-spectral-width/PROOF.md) uses the resolvent version. We restate the needed algebra for clarity, not as a new theorem. BGW https://arxiv.org/pdf/1112.1509 Theorem 3.2 and §§3–5 supply prime skeleton recognition and orbit multisets; their single-fiber extension criteria are distinct from the cohort criterion here. Rooted generalized cospectrality and near-controllability reconstruction were investigated in https://arxiv.org/abs/2408.02488. The 2026 primary paper https://doi.org/10.1016/j.laa.2025.09.020 distinguishes hyper-cospectral reconstruction and ordinary reconstruction. Gonçalves–Thatte https://arxiv.org/pdf/2312.17022 explicitly warn that arbitrary root-specific subgraph counts cannot be recovered even within a graph when pseudo-similar vertices occur; their Proposition 2.2 recovers the multiset of rooted radius-k balls when the radius of the graph exceeds k. We use the specific rooted **walk** response theorem, not arbitrary rooted subgraph counts or labeled cards. Direct searches for rooted walk profiles, degree-associated cards and modular reconstruction did not locate the exact signed-cohort criterion. Priority remains unverified.

## B. Rooted walk responses from ordinary cards

For any graph H, let R_H(x)=(xI−A_H)^(-1), b_H=R_H 1, c_H=1^T R_H 1, and p_H(x)=det(xI−A_H). For a deleted vertex a, the usual block inverse identity yields
(b_H)_a^2=(R_H)_{aa}(c_H-c_{H-a}).
Indeed R restricted off a differs from R_{H-a} by the rank-one term R_{off,a} R_{a,off}/R_aa, and expanding the all-ones sums gives this equality. Cramer's rule gives R_aa=p_{H-a}/p_H. The determinant lemma gives 1+c_H=(-1)^{|H|} p_{complement H}(-x-1)/p_H(x). Analogous formulas apply to H-a.

Tutte's characteristic-polynomial reconstruction theorem applies to the ordinary deck and its complemented deck, so the displayed quantities on the right are known for each card occurrence. In the present comparison it also suffices to use equality of the parent and complement polynomials already forced by the two-doubled-site determinant formula in the prior note. The rational square root b_a has Laurent leading term 1/x, so it is unique, and determines the rooted open-walk sequence through all lengths. Thus matching ordinary cards yield identical associated b values, and any deck-recognizable cohort of deletions has the same multiset of these rational functions in both parents. No consistent matching of labels within the cards is imposed.

## C. Transfer under doubled-site inflation

Write A=A_K, R=(xI−A)^(-1), b=R1. A parent with doubled sites u,v has root response h_w constant on each fiber w (the two members of a doubled fiber are automorphic). The fiber-constant equations are

x h_w = 1 + Σ_z A_wz h_z + A_wu h_u + A_wv h_v + [w=u]l h_u + [w=v]m h_v.

Multiplying by R and using RA=xR−I gives the exact transfer

h = b + [(x+l)R e_u−e_u]h_u + [(x+m)R e_v−e_v]h_v.

In particular the marked-site values are the unique solution in rational functions of

2h_u = b_u + (x+l)R_uu h_u + (x+m)R_uv h_v,
2h_v = b_v + (x+l)R_vu h_u + (x+m)R_vv h_v.

The two-by-two system is invertible because its coefficient matrix tends to the identity as x→∞ (R_aa=1/x+O(x^-2), R_uv=O(x^-2) since u!=v). Equal ordinary decks give R_uv=R_uv' by the preceding pair-deletion characteristic polynomial and nonnegative resolvent argument. Since v,v' are automorphic, b_v=b_v' and R_vv=R_v'v'. Hence both marked values h_u,h_v are exactly the same under the two alternatives, with h_v' in place of h_v in the second parent. Put α=(x+l)h_u and β=(x+m)h_v. These are common nonzero functions; their leading terms are both 1.

For any unmarked pair orbit k=(w^+,w^-), let c_k=(h_{w^+}+h_{w^-})/2. This is equal in both candidates, because the global simultaneous flip of all paired orbits is an automorphism of K, so the symmetric sums of the R entries to v and v' agree. The difference between the two entries is

h_{w^+}−h_{w^-}=α S_ki + β S_kj

for the orientation u=i^+, v=j^+, and is α S_ki−β S_kj when v'=j^- is doubled. Here the restriction of R to f_k=(e_{k+}−e_{k-})/sqrt(2) is S, so R_{w+,u}−R_{w-,u}=S_ki. The b terms cancel inside a pair by automorphism. For a fixed singleton orbit w the individual h is unchanged: R_wv=R_wv' under global flip. We have made no new assumption about the signs in B or about the ordinary graph distance between roots.

Consequently the difference of the sums of the squares of rooted open-walk functions at the two vertices of pair k between the two parents is

2 α β S_ki S_kj.

This follows from (c+d/2)^2+(c−d/2)^2=2c²+d²/2, comparing d=αS_ki+βS_kj and d'=αS_ki−βS_kj. At all unmarked fixed vertices the difference is zero.

## D. Cohort recognition

Let C satisfy the definition in the statement. Deleting a vertex w in C gives a card which is a proper inflation of prime K-w (both doubled fibers remain nonempty). Its recognizable skeleton has order |K|−1 and is the desired isomorphism type. A card formed by deleting a vertex in a doubled fiber retains K of order |K|. Deleting any singleton outside C yields an inflation of K-x; if K-x is prime its skeleton is K-x, and if not, its top skeleton has strictly smaller order (or is degenerate), by ordinary modular decomposition. Thus the ordinary deck identifies exactly the card occurrences for deletions in C. This does not require the card automorphism to extend to K. Sections B–C now give equality of the sums of squares over C. Divide the difference formula by 2αβ in the rational function field to obtain the claimed cohort identity.

In particular for a single pair cohort the product must be zero. Laurent expansion of S at infinity gives the equivalence to vanishing of all cross-powers, independently for the two factors. For a cohort recognized by any other invariant, the same argument applies if it identifies exactly the same unmarked vertices of K in both candidate parents (a union of orbits). One elementary example is a pair whose two parent degrees in both candidates lie in a degree set disjoint from all other parent vertices' degrees in both candidates. Summing squared rooted responses in that degree set is ordinary-deck reconstructible via B. We do not assert that degrees always provide such an isolation.

## E. Explicit case missed by the degree-refined and earlier cross-power tests

Use skeleton K on vertices 0,...,9, pair orbits (0,1),(2,3),(4,5),(6,7), fixed vertices 8,9, and edges

0-4, 0-6, 0-8, 1-5, 1-7, 1-8,
2-4, 2-7, 3-5, 3-6, 4-9, 5-9, 6-8, 7-8.

Degrees in label order: (3,3,2,2,3,3,3,3,4,2). Vertex 8 is uniquely of degree four. Degree-three groups (0,1),(4,5),(6,7) have respectively distinct neighbor degree multisets {3,3,4}, {2,2,3}, {2,3,4}. Among degree-two vertices, 9 sees both members of (4,5), while 2,3 each see one member of (4,5) and one of (6,7). Thus automorphisms preserve those four pairs and fix 8,9; joined via nonconstant diamond blocks, all flips are simultaneous. The global flip exists. Its signed matrix B is identical to the diamond in the previous note:
[ 0  0  1  1 ]
[ 0  0  1 -1 ]
[ 1  1  0  0 ]
[ 1 -1  0  0 ]
so B²=2I. Compare (u,v)=(0,2) to (0,3). All cross powers vanish between endpoint pair indices 0 and 1; complementary signed powers vanish too. Common neighbor sets are respectively {4} and {6}, and now both have degree three. The degree-polynomial mixed difference is identical and the prior geodesic-degree test at distance two also cannot distinguish. This is not a claim of equal ordinary decks or equality of every known invariant.

The two-point orbit {4,5} is a recognizable singleton cohort. K and K-4 are prime: explicitly check every unordered starting pair by the exact module closure algorithm in the previous note (repeatedly adjoin every mixed-neighborhood outsider). Direct execution gives all 45 K pairs reaching order10 within at most three rounds; all 36 pairs in K-4 reach order9 within at most four rounds. K-5 is isomorphic under global flip. Its deletion orbit is recognizable solely by distinct degree sequence of the nine-vertex skeleton card. Sorted degree multisets by deletion groups are:

- 0,1: 2,2,2,2,2,3,3,3,3;
- 2,3,9: 2,2,2,2,3,3,3,3,4;
- 4,5: 1,1,2,2,3,3,3,3,4;
- 6,7: 1,2,2,2,3,3,3,3,3;
- 8: 2,2,2,2,2,2,2,3,3.

Hence only deletions 4,5 can produce that prime skeleton. In the signed block S=(xI+B)/(x²−2), both entries S_{2,0},S_{2,1}=1/(x²−2) (zero-based pair indices), so their product is nonzero. The rooted open-walk cohort test separates the two directions for every fixed choice of the two internal fiber labels (l,m). It distinguishes a case where the previously established spectral comparison and degree-class common-neighbor comparison both cancel. The explicit small graph verifies strict usefulness of the general transfer criterion, not a fixed-size conjecture.

## F. Scope and audit

All calculations use rational functions at a formal variable x and allow arbitrary internal edge indicators. At a marked site the −e_u contribution is essential, leading to the factor 2 in the system; at unmarked sites it vanishes. The two-by-two system and αβ are nonzero by their Laurent expansions, so dividing is legitimate. Cohorts explicitly exclude the *entire* two marked orbits, not just the doubled positions; this avoids confusing the surviving singleton on a marked pair. Full graph equality is not claimed merely because all cohort tests vanish. Connected signed support need not imply that two given resolvent columns have overlapping coordinate support: cancellation can isolate invariant cyclic subspaces. Hence the remaining case may involve disjoint resolvent supports or cancellations inside all recognizable cohorts. General Kelly–Ulam remains open. No independent review or priority claim; keep on research under #2397.

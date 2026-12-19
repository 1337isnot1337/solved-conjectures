# BEC island prepacking by weighted backward degree

**Scope:** Exact-product partial theorem under the attached-island core and interface conditions. The prepacking treats arbitrary capped sources, including balanced caps. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Local slack theorem

Let H,F have order n, maximum degrees at most a,b, and (a+1)(b+1) ≤ n+1. Let the exceptional target I be partitioned into an ordered list of p nonempty pieces V₁,…,Vₚ. For i≠j let wᵢⱼ be a symmetric nonnegative integer bound on the maximum degree on either side of the bipartite graph F[Vᵢ,Vⱼ]. Define Dᵢ as the sum of wᵢⱼ over j<i and D as the maximum Dᵢ. Assume 4p ≤ a and pD=o(b), as b tends to infinity. If every piece satisfies
~~~math
 |V_i|\le b+1-32D_i,
~~~
then I has a legal prepacking for arbitrary H. In particular a piece with Dᵢ=0 may have order b+1 even if it sends edges to later pieces. The pieces need not induce cliques. Compared with the [uniform balanced lemma](bec-balanced-clique-piece-slack.md), each piece pays according to the part of the quotient it actually sees earlier, not the number of pieces overall.

## Reserve source classes along the quotient order

By the Hajnal–Szemerédi equitable coloring of H, fix a disjoint independent sets of order b+1 by truncating full classes. The degree product inequality guarantees at least a such classes, even at exact equality. Preselect a distinct class Cᵢ for each Vᵢ, before making any placement. At choice i, for every previously reserved Cⱼ, the sum of e_H(C,Cⱼ) over all available classes C is at most a(b+1), by the source degree bound. At least a−p choices remain. Therefore some available Cᵢ satisfies
~~~math
 \sum_{j\lt i}w_{ij}e_H(C_i,C_j)\le 2(b+1)D_i.
~~~
Reserve it. This argument uses no estimates on edges from Cᵢ into later classes. Let A be the union of all p reserved classes.

## Placement

Process the pieces in order. A helper is a source label outside A. Maintain that all helpers are mutually H-independent, each has at most 100p H-neighbors in A, and at most 32Dⱼ helpers were used for the earlier piece Vⱼ. On the board Cᵢ by Vᵢ, count entries forbidden by an edge conflict with earlier assignments. The earlier labels from Cⱼ contribute at most wᵢⱼ e_H(Cᵢ,Cⱼ), since each such label's image has at most wᵢⱼ neighbors in Vᵢ. The earlier helpers in Vⱼ contribute at most wᵢⱼ(32Dⱼ)(100p). Thus the total number of forbidden entries is at most
~~~math
 2(b+1)D_i+3200pDD_i\le 4bD_i
~~~
for large b by pD=o(b). This bound is exactly zero when Dᵢ=0. Mark a row or column bad if its number of forbidden entries exceeds b/8. There are at most 32Dᵢ of each kind.

Give each bad column x a new helper that is legal at x against all earlier pieces, is distinct from and nonadjacent in H to previous helpers, has at most one H-neighbor in Cᵢ, and has at most 100p H-neighbors in A. To see that a choice remains, A excludes at most n/4 labels. The requirement on Cᵢ excludes at most a(b+1)/2 ≤ n/2 labels; the requirement on A excludes at most a(b+1)/100 ≤ n/100 labels. Earlier conflicts at x exclude at most aDᵢ labels, since x has at most Dᵢ earlier target neighbors; previous helpers and their neighborhoods exclude at most 32(a+1)pD labels, including the helpers just assigned to this piece. Both latter quantities are o(n), since n≥a(b+1). A positive fraction of source labels remains. Assigning at most 32Dᵢ helpers closes the helper-count induction.

Let e be the original number of bad rows and d the number of helpers just used. Delete the bad rows and the neighbors in Cᵢ of the d new helpers. The remaining pool has size Q≥b+1−e−d≥|Vᵢ|−d. All remaining columns and rows have defect at most b/8 against earlier pieces. The M=|Vᵢ|−d remaining columns can be filled greedily if M≤Q−b/8. Otherwise Q≥b+1−64Dᵢ and D=o(b) give M>b/4. Restrict to any M pool labels. In the resulting square board the sum of maximum row and column defects is at most b/4<M, which gives Hall's condition: any nonempty row subset of size at most M minus the row defect has enough neighbors from a single row, and every larger subset meets every column. The resulting labels are independent inside the piece, including the preassigned helpers, because all their source neighbors in Cᵢ were discarded. This proves the prepacking theorem.

## Exact equality with many pieces and constant reserve

Combine the lemma with the post-prepacking steps of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md), retaining its full cut, core and interface hypotheses. Maximal augmentation of H respects the cap and supplies the source for prepacking and transfer. This gives full packing at exact degree product, not just a prepack.

For an explicit family take even a=b, n=b²+2b, r=floor(b^(3/5)), t=floor(b/20), and s=128. Each of the r original islands is a disjoint union of two cliques of orders b+1−s and t+s. On the cycle of original islands put a perfect matching between each pair of neighboring islands and no other inter-island edges. A piece has links to at most four other pieces, each with weight at most one. Consequently D≤4 in every order, p=2r satisfies pD=o(b), and the large pieces have enough slack, with equality if Dᵢ=4. Each original island has order b+1+t and internal complement matching number exactly t+s. This reserve is constant even though the number of islands grows faster than sqrt(b). The previous uniform balanced lemma cannot certify this family because kp² is not o(b) for k=1, and the earlier matching-reserve hypothesis also fails.

Attach every island vertex to h=s−2 core vertices by the shifted injections from the [balanced proof's witness](bec-balanced-clique-piece-slack.md#transfer-and-an-exact-degree-witness), on a core regular circulant of degree d, the largest even integer at most b−h. The largest island clique vertices now have degree b−s+2+h=b, and every other vertex has degree at most b. An a-regular source exists by the even-degree circulant construction, so actual cap equality is possible. The same sampling argument gives nontrivial core eigenvalue bound O(sqrt(b log n)), and hence sparse neighborhoods. Here L=r(b+1+t)=O(b^(8/5)), still o(n/log^6 n). The ordered discrepancy calculation from the balanced witness gives normalized error O(log²n sqrt(log n/b)+L log⁴n/n)=o(log⁻² n) on every eligible full cut. Attachments are bounded by h=o(b) in both directions. Thus all transfer hypotheses hold, and the family packs against every capped source at the exact product.

## Audit and missing case

The order is fixed before source-class selection, and helper choices occur only after every class is reserved. The weighted count uses the image-to-current cap for earlier contributors and the current-to-earlier cap for legality of new helpers. Taking a symmetric cap ensures both bounds; the number of prior helpers used in the count is local to linked pieces, not global. Bad-column helpers pay for their own pool deletions, leaving only the backward-degree slack needed for bad rows. The argument does not handle arbitrary quotient complexity at near-full piece sizes or establish that a general high-degree target can be partitioned this way. The full packing consequence relies on the earlier transfer and its use of [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1).

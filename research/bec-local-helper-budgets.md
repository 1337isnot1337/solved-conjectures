# Local helper budgets for BEC island prepacking

**Scope:** An exact-product consequence in the attached-island host class, for arbitrary capped sources. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Local condition

Use the [ordered piece model](bec-weighted-degeneracy-island-prepacking.md): H and F have order n, maximum degrees at most a and b, and (a+1)(b+1)≤n+1. Exceptional target I is partitioned into p ordered pieces V₁,…,Vₚ; wᵢⱼ=wⱼᵢ is an integer upper bound on the maximum degree on either side of the bipartite graph F[Vᵢ,Vⱼ]. Write Dᵢ for the sum of wᵢⱼ over j<i, D for the maximum Dᵢ, and qⱼ for the number of indices i>j with wᵢⱼ>0. Define
~~~math
 B_i=\sum_{j\lt i}w_{ij}D_jq_j.
~~~
Assume 4p≤a, D=o(b), and Bᵢ=o(bDᵢ) uniformly over i with Dᵢ>0. Zero backward degree gives Bᵢ=0. If |Vᵢ|≤b+1−32Dᵢ for every i, there is a legal prepack of all of I. This result does not require pD=o(b). For example, if the piece quotient has maximum degree q and all positive weights are at most k, it suffices that kq²=o(b), regardless of the number of pieces allowed by 4p≤a.

## Proof

Reserve all independent classes Cᵢ of order b+1 exactly as in the previous ordered-piece proof, so the sum over j<i of wᵢⱼ e_H(Cᵢ,Cⱼ) is at most 2(b+1)Dᵢ. Let A be their union. For each j let Aⱼ⁺ be the union of the Cᵢ for i>j with wᵢⱼ>0; it contains exactly qⱼ(b+1) labels.

Process pieces in order, using helpers to assign columns with more than b/8 forbidden Cᵢ entries. Maintain that the j-th piece used at most 32Dⱼ helpers, each has at most 100qⱼ neighbors in Aⱼ⁺, and the helpers within that piece are mutually independent. Helpers in different pieces need only be legal at their images, not mutually independent. For i, a previous helper in Vⱼ can contribute to the forbidden board only if wᵢⱼ>0. In that case Cᵢ is one of the classes in Aⱼ⁺, so that helper contributes at most 100qⱼ wᵢⱼ forbidden entries. Thus the board total is at most
~~~math
 2(b+1)D_i+3200B_i\le 4bD_i
~~~
for all large b, including the zero case. The board has at most 32Dᵢ bad rows and 32Dᵢ bad columns at threshold b/8.

At each bad column x of Vᵢ choose an unused helper outside A, legal at x relative to earlier pieces, nonadjacent to all helpers in Vᵢ already chosen, with at most one H-neighbor in Cᵢ, and with at most 100qᵢ H-neighbors in Aᵢ⁺. The reserved set excludes at most n/4 labels; requiring at most one neighbor in Cᵢ excludes at most n/2 labels. If qᵢ>0, the future-neighbor requirement excludes at most a(b+1)/100≤n/100 labels by averaging over Aᵢ⁺; if qᵢ=0 it excludes none. Prior-placement conflicts at x exclude at most aDᵢ labels. Current-piece helpers and their neighborhoods exclude at most 32Dᵢ(a+1) labels. All previous helpers themselves exclude at most 32pD labels; adjacency to a previous-piece helper is already accounted for in the legality requirement when it matters. All three latter quantities are o(n), since p≤a/4, D=o(b), and n≥a(b+1). So a candidate exists at each step and the helper invariants close.

With d current helpers and e bad Cᵢ rows, delete the e rows and the at most d total neighbors in Cᵢ of the helpers. The remaining pool has size Q≥b+1−e−d≥|Vᵢ|−d. For M=|Vᵢ|−d, greedy filling works if M≤Q−b/8. Otherwise M>b/4 for large b, so choosing M pool labels gives a square board whose row and column defects are at most b/8 each. It has a perfect matching by the same Hall argument as before. All labels within the piece are independent, and earlier conflicts were excluded in the board or in helper choice. This proves legal prepacking.

## Equality family beyond the global budget

Retain the cut, core and interface assumptions of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md). Apply the prepacking to the maximally augmented source and use the post-prepacking transfer to obtain exact-product packing.

For an explicit family take even a=b, n=b²+2b, r=floor(b^(3/4)), d=floor(b^(1/3)), t=floor(b/20), and s=128d. Each original island has two disjoint clique pieces of orders b+1−s and t+s. Link pairs of original islands at cyclic distance 1 through d with a perfect matching between their corresponding large pieces and a perfect matching between their corresponding small pieces. In the piece quotient every piece has exactly 2d distinct neighbors and all edge weights can be 1. For any order, Dᵢ≤2d, qᵢ≤2d, and Bᵢ≤4d²Dᵢ=o(bDᵢ). The size slack holds for large b. For every order the final piece has Dᵢ=2d, so pD=4rd, which grows faster than b. Thus changing the order cannot repair the previous theorem's global assumption.

Attach each island vertex to h=s−2d core vertices by shifted injections as in the [balanced witness](bec-balanced-clique-piece-slack.md#transfer-and-an-exact-degree-witness), and use a core regular circulant of degree the largest even number at most b−h. The largest island clique vertices attain b; all others and the core respect b, and h=o(b). The island union has L=r(b+1+t)=O(b^(7/4))=o(n/log⁶ n). Thus the spectral construction and centered cut estimate from the balanced witness apply unchanged: the error after division by (b/n)|W||T| on eligible large cuts is O(log²n sqrt(log n/b)+L log⁴n/n)=o(log⁻² n). The core neighborhoods are sparse and core degrees above b/2. With an a-regular source both actual maximum degrees are exactly b and the product is n+1; the transfer applies to all capped sources.

## Audit and remaining gap

Checked that each helper is charged only to future classes it can constrain, that nonadjacency is required only within the current piece, that previously used labels remain excluded even when previous helper neighborhoods are not, and that the exact clique and core degree arithmetic is preserved. This is a structural host theorem depending on the earlier attached-island transfer and ultimately [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1). The unresolved step is arbitrary near-full pieces whose backward loads or their predecessors' future-neighbor loads are too large, and targets without this decomposition.

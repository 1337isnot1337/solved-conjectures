# Oriented star links in exact BEC island prepacking

**Scope:** Exact-product packing for a class of hosts satisfying the attached-island transfer. The source remains arbitrary within its cap. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Separate the two directions of the target interface

Keep the [quantitative random-helper prepacking model](bec-linear-load-complete-islands.md). For an ordered pair j<i, let wⱼᵢ bound only the maximum number of neighbors in Vᵢ of a vertex in Vⱼ. It need not bound the reverse degree. Define Dᵢ as the sum of wⱼᵢ over j<i, D as the maximum Dᵢ, qⱼ as the number of later pieces for which wⱼᵢ is positive, and Qᵢ as the maximum wⱼᵢ qⱼ over j<i with positive weight. Separately let Rᵢ be the maximum, over vertices of Vᵢ, of the total number of their neighbors in the union of all earlier pieces. Assume
~~~math
 4p\le a,\qquad D\le b/2048,\qquad \max_i R_i\le b/64,\qquad
 \max_{i:D_i>0}\frac{Q_i}{D_i}\log(2p)=o(b).
~~~
An empty maximum in the last condition is zero. If |Vᵢ|≤b+1−32Dᵢ then the pieces admit legal prepacking.

The reserve-class construction, the contribution of earlier class labels to the forbidden-board total, and the increment bound for earlier helpers all use wⱼᵢ only in the forward direction. In detail, a prior image in Vⱼ can send at most wⱼᵢ forbidden entries into the current piece for each source edge it participates in. This is exactly the weighting used in the average selecting Cᵢ and in both the current load Zᵢ and the future increment tail estimates. Consequently the 4bDᵢ total board bound, the 32Dᵢ row and column budgets, the stopped-process tail, and the Hall step carry over verbatim once the helper pool still has size at least n/5.

The bound for candidate pool at a fixed bad column x is a different calculation: x has at most Rᵢ earlier neighboring target vertices, each vetoing at most a source labels. So use aRᵢ, not aDᵢ, for this loss. The other nonconstant exclusions remain at most 32(a+1)D+32pD, for current helper neighborhoods and previously used helper labels. Because n≥(a+1)b and p≤a/4, these three losses sum to at most n/64+(40/2048)n. The reserved set, the at-most-one requirement into Cᵢ and the future class truncation exclude at most n/4+n/2+n/100. The total is less than 4n/5. This proves the needed pool density, and thus legal prepacking. In the symmetric setting of the previous theorem, Rᵢ≤Dᵢ, so the new assumptions include that setting.

The [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md) only needs a legal prepack at this step. Retaining its full core, cut and interface hypotheses therefore gives the exact-product consequence.

## Equality witness with linear-degree stars between pieces

Let even a=b, n=b²+2b, r=floor(b^(2/3)), t=floor(b/20), and d=floor(b/128). For each j=1,…,r, let the j-th original island be a disjoint union of a large clique Lⱼ of size b+1−r and a small clique Sⱼ of size t+r. Fix d vertices Xⱼ in each Lⱼ. For every pair j<i, reserve a distinct hub in Sᵢ for j and join it to all d vertices of Xⱼ. No other edges are added between original islands. There are enough hubs because each Sᵢ needs at most r−1. Every pair of original islands is linked.

Process all L pieces before all S pieces. For a nonempty pair between a large and a small piece, wⱼᵢ=1 when its earlier piece is the large one. The reverse maximum degree is d, but distinct hubs for different earlier pieces give Rᵢ≤d for every piece, not rd. We have D≤r−1, qⱼ≤r−1, Qᵢ/Dᵢ≤r, and the sizes satisfy the near-full requirement: a large piece has no earlier links, while a small piece is smaller than b+1−32r for large b. Thus the oriented hypotheses hold. For the older symmetric theorem, every nonempty pair has weight at least d>b/2048 for large b. Whichever endpoint is later in any order incurs that weight, so every order fails its D bound. This is an obstruction to the symmetric sufficient test, not a nonpacking example.

Attach each island vertex to exactly one core vertex, with distinct core ends. Use a b−2 regular core circulant of the [balanced witness](bec-balanced-clique-piece-slack.md#transfer-and-an-exact-degree-witness). Vertices of X₁ have total degree (b−r)+(r−1)+1=b; other large vertices have at most this degree. A small hub has degree at most t+r−1+d+1<b. The core is also within cap b. The cut-interface maximum is one in both directions. The core has degrees at least b/2, sparse neighborhoods, and nontrivial eigenvalues O(sqrt(b log n)). The island union has size L=r(b+1+t)=O(b^(5/3)), so the same normalized upper-cut discrepancy bound O(log²n sqrt(log n/b)+L log⁴n/n)=o(log⁻² n) applies. An a-regular source is available to show exact degree-product equality. The theorem packs against every capped source, not just the regular example.

## Audit

The direction enters only when charging how many columns a prior placement can veto. The distinct current-column step instead needs the total earlier neighbors of that specific column, even when its individual reverse degree is large. The witness puts the high reverse degrees on disjoint hubs and verifies both calculations directly. The proof does not establish a target decomposition for general graphs and retains all transfer conditions; it is not an unrestricted solution or a priority claim.

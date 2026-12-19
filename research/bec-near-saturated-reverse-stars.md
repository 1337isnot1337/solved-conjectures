# BEC island prepacking with nearly saturated reverse star degree

**Scope:** A host-class exact-product theorem with arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Allow larger helper neighborhoods in exchange for slack

Use the [oriented piece model](bec-oriented-star-links.md). In particular wⱼᵢ bounds the number of neighbors in Vᵢ of a vertex in an earlier piece Vⱼ; Dᵢ is its sum over j<i; D is the largest Dᵢ; qⱼ counts future linked pieces; Qᵢ is the largest wⱼᵢ qⱼ over positive earlier weights; and Rᵢ is the largest total degree from a vertex of Vᵢ back to all earlier pieces. Let ε in (0,1] be allowed to depend on b and let ℓ=ceil(8/ε). Assume
~~~math
 p\le \epsilon a/8,\qquad D=o(\epsilon b),\qquad
 R_i\le(1-\epsilon)b,\qquad
 \max_{i:D_i>0}(Q_i/D_i)\log(2p)=o(\epsilon b).
~~~
As before, take the empty maximum to be zero. If each piece has order at most b+1−32ℓDᵢ, all pieces admit legal prepacking. The reverse cap may now be close to the full degree b. The extra source slack permits a helper to have several neighbors in its reserved class, in contrast to the preceding one-neighbor repair.

## Candidate count and helper tail

Reserve all Cᵢ by the earlier weighted average, so the nonhelper contribution to the forbidden board for piece i is at most 2(b+1)Dᵢ. Abort before piece i if its earlier helper load Zᵢ exceeds bDᵢ, as in the stopped random-helper proof. Otherwise row and column defects greater than b/8 define at most 32Dᵢ bad rows and at most 32Dᵢ bad columns.

Give each bad column x one uniformly chosen eligible helper, requiring it to be unused, outside all reserved classes, legal at x against earlier pieces and nonadjacent to current-piece helpers. The helper may have up to ℓ neighbors in Cᵢ and up to ℓ qᵢ neighbors in each future linked reserved class. There is no future-degree cap to check when qᵢ=0.

The eligibility losses are as follows:
- The earlier placements veto at most aRᵢ≤(1−ε)n labels.
- The reserved union has p(b+1)≤ε n/8 labels.
- The requirement into Cᵢ excludes at most n/(ℓ+1)≤ε n/8 labels, and the union bound for qᵢ future classes adds at most n/ℓ≤ε n/8.
- The current helpers and their neighborhoods plus all previously used helper labels cost at most 32(a+1)D+32pD=o(ε n), using n≥(a+1)b and p≤a/8. In particular this is at most ε n/8 for all sufficiently large b.

Thus at least ε n/2 labels are eligible in every history until the first abort. For any fixed future board i the load increment from a draw in piece j is nonnegative, conditionally has mean at most 2wⱼᵢ/ε, and is at most ℓQᵢ. Use 32Dⱼ padded slots per earlier piece with zero increments for absent draws and after an abort. The chord bound on exp(Y/(ℓQᵢ)) and iteration of conditional expectations give, for the stopped sum Ẑᵢ,
~~~math
 \mathbb E\exp\bigl(\widehat Z_i/(\ell Q_i)\bigr)
 \le \exp\left(\frac{64(e-1)}{\epsilon\ell Q_i}
                   \sum_{j\lt i}w_{ji}D_j\right).
~~~
When Dᵢ>0 the denominator is positive, and the weighted sum is at most DDᵢ. By D=o(ε b), the exponent's numerator before division by ℓQᵢ is at most bDᵢ/2 for large b. Markov's inequality therefore bounds the probability of a first abort at piece i by exp(−bDᵢ/(2ℓQᵢ)). Since ℓ≤9/ε, the assumed logarithmic condition and a union bound make the probability of any abort o(1). The zero-Dᵢ boards never abort.

## Filling a piece

With d helpers and e bad reserved rows, discard the e rows and all reserved neighbors of the helpers, at most ℓd more labels. The net overhead after d helpers have already occupied d target slots is at most e+(ℓ−1)d≤32ℓDᵢ. Hence there are enough surviving labels for the remaining columns. If their number M is at most the pool size Q minus b/8, use greedy filling. Otherwise the bound Q≥b+1−32(1+ℓ)D=b−o(b) implies M>b/4 for large b. A square board on any M pool labels has row and column defects at most b/8 each, so Hall applies. Assign deterministically for the probabilistic proof; all current labels are independent within the piece and conflict-free against the earlier placements. Combining this with the stopped-process estimate proves existence of a prepack.

The [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md) then gives a host-class exact-product theorem under its existing cut, core and interface conditions, by using the lemma on the maximally augmented source.

## An equality family with hubs adjacent to almost a full earlier piece

Take even a=b, n=b²+2b, ε=b^(-1/8), r=floor(b^(1/2)), t=floor(εb/4), and d=floor((1−2ε)b). Start with r original islands, each the disjoint union of a large clique Lⱼ of size b+1−r and a small clique Sⱼ of size t+r. Choose d vertices Xⱼ in each Lⱼ. For j<i connect Xⱼ to a designated hub in Sᵢ, using a different hub for each earlier j. All original islands are pairwise linked. The chosen Xⱼ fit since εb≫r, and each small piece has enough distinct hubs.

Order all large pieces before all small pieces. Positive forward weights are one; D≤r, Qᵢ/Dᵢ≤r for Dᵢ>0, and Rᵢ≤d≤(1−ε)b. We have 2r≤ε a/8 for all large b, D=o(ε b), and r log(2p)=o(ε b). Each large piece has zero backward weight; each small piece is of order o(b) and its required slack is O(r/ε)=o(b). Thus the new theorem applies. In this order the earlier oriented cap b/64 fails by a factor tending to 64. More generally, no order satisfies the earlier pair of caps: reversing a large-to-small nonempty interface puts d into a forward weight for the later large piece, while orienting it forward gives reverse degree d at the later small piece.

Join each island vertex to one distinct core vertex and use the same b−2 regular circulant core as in the [previous star witness](bec-oriented-star-links.md#equality-witness-with-linear-degree-stars-between-pieces). Vertices in X₁ attain degree (b−r)+(r−1)+1=b. Any hub has degree at most t+r−1+d+1<b for large orders as r=o(ε b). The interface degree is one, and the core has the required high degrees and sparse neighborhoods. The centered upper-cut error is unchanged in form: noncore terms cost O(bL) for L=r(b+1+t)=O(b^(3/2)), which is o(n/log⁶ n), and the circulant contributes spectral error O(sqrt(b log n)). An a-regular source attains exact degree product n+1 and every capped source packs into this host.

## Audit

Checked the dependence on the vanishing ε in the candidate pool, exponential load bound and Hall slack. Newly selected helper neighbors do not enter the earlier board; they are removed before its final matching. Hubs with reverse degree b−o(b) coexist with cap equality at large vertices, but the theorem still needs reverse deficit and substantial slack when Dᵢ>0. It does not address arbitrary nearly full pieces with high reverse degree, nor remove the transfer's conditions. No priority claim is made.

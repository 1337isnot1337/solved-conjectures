# A universal label near the equal-quota case

**Companion note.** The [full-width theorem](SEPARATOR-UNIVERSAL-HUB-FULL-WIDTH.md) removes the quota restrictions below. The earlier bounds are included as alternate proofs; the prescribed-fan criteria remain useful on their own.

**Scope.** In the balanced complete-interface slot model, assume one label h is eligible for every physical slot, the integer reserve is t≥1, the number of labels is at most 2t+1, and the total quota excess over t per label is at most t−1. Then there is a connected realization. Other labels have arbitrary, possibly overlapping eligibility. This does not resolve Chvátal’s toughness conjecture or the arbitrary-quota complete-interface model. Written self-audit; no independent review or priority claim.

Let L be the set of non-hub labels, put ell=|L|≤2t, and let Delta=Σ_i(p_i−t)≤t−1. Each p_i≥t by complement Hall when there is more than one label. If ell=0 the assertion is immediate. We first find at most t physical slots servicing every leaf, with at most two different leaves per slot. A leaf can use a slot only when eligible there. Unlike wholesale trimming of each eligibility set, this selects only slots that the hub can own.

## Match two leaves to a physical slot

Build a simple auxiliary graph H on the ell leaves and two copies of each original slot. Join the two copies to each other and each to the eligible leaves of their slot. There are no edges between leaves or between unrelated slot copies. We claim that H has a matching leaving at most epsilon unmatched vertices, where epsilon is ell modulo two.

Delete any vertex set X of H. Write k for the number of deleted leaves, f for the number of slots with both copies deleted, and b for the number with exactly one copy deleted. Write c for the number of components of H−X that still contain a leaf. For each such component let C be its remaining leaf family. Every nonfully-deleted slot that sees C belongs to this same component, since every surviving copy is joined to every eligible leaf still present. Thus these nonfully-deleted neighbor sets of different leaf components are disjoint. By the original Hall reserve, each C has at least p(C)+t eligible slots; at most f of these are fully deleted. Summing yields
```text
p(L minus deleted leaves)+c(t−f) ≤ n−f,
c(t−f) ≤ t(1+k)+Delta_X−f,
Delta_X = (p_h−t) + sum over deleted leaves i of (p_i−t) ≤ Delta.
```
Also c≤ell−k≤2t−k. These imply c≤k+2f+1. Indeed if c≥k+2f+2, then k≤t−f−1 and f<t. Substituting the lower bound for c into the second displayed inequality would force
```text
(k+2f+2)(t−f)−t(1+k)+f−Delta_X ≤ 0.
```
But the left side is at least t(f+1)−f²−Delta_X≥t−Delta_X>0 by k≤t−f−1 and 0≤f<t, contradiction. This reasoning avoids dividing by t−f when f might be large.

A leaf-free component is either an intact isolated pair or a singleton copy of a partly deleted slot. Hence the number of odd components is at most c+b≤k+2f+b+1=|X|+1. By parity of the vertex count, it is at most |X|+epsilon. Tutte’s theorem gives a perfect matching when ell is even. When ell is odd, add one vertex joined to every old vertex: for deletions containing that vertex use the bound just proved, and for other deletions the remaining graph is connected through it (if the deletion is empty its order is even). Tutte gives a perfect matching of the enlarged graph; remove the added vertex to get a near-perfect matching of H.

In a perfect matching of H, a slot pair is either matched internally or both its copies serve leaves. In the odd case, if a slot copy is the unmatched vertex, its mate serves one leaf and every other used pair serves two. If the unique unmatched vertex is a leaf, first use the paired slots of the other leaves and then assign that leaf an additional eligible slot not yet used. Such a slot exists because the leaf sees at least 2t slots and at most (ell−1)/2≤t−1 have been used. The resulting number of selected slots in all cases is ceil(ell/2)≤t. This proves the needed capacitated leaf coverage.

## Turn the coverage into a connected realization

Assign the at most t selected slots to h in a reference quota matching. On the remaining slots Hall for every nonempty family of leaves still holds: removing these slots spends at most its original reserve t. Any family containing h sees every remaining slot, so its reduced demand is also feasible. Thus the partial assignment extends to all quotas. For each leaf choose one of its reference-owned slots and the selected hub-owned slot covering that leaf. The leaf-owned slot does not belong to the selected hub set, and the chosen leaf-owned slots are distinct. Color the leaf-to-selected-slot cover in two colors so that two leaves assigned to the same selected slot have different colors. In each color independently, swap the owners in the corresponding pairs of slots of the reference matching. Every swap is eligible because the hub sees all slots and the leaf was eligible for its selected hub slot. Within a color all swaps are disjoint. The resulting two matchings differ at each chosen leaf-owned slot, as that slot exchanges with the hub in exactly one color. Their disagreement therefore contains a spanning star. The [complete-interface Euler lift](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd55075b491b905e88aba32e80f875d/results/chvatal-toughness/SEPARATOR-SIGNATURE-CIRCUITS.md) completes the construction.

This is a parity matching argument using [Tutte’s classical factorization theorem](https://doi.org/10.1112/jlms/s1-22.2.107), not a new matching theorem. The proof in fact needs only that (p_h−t) plus the largest t−1 leaf excesses totals at most t−1, with nonexistent terms omitted, since a possible violating Tutte deletion has k≤t−f−1. With unrestricted excesses the proof does not claim feasibility.

## Replay

Run `node check_universal_hub.js`. Across generated profiles, the replay checked 50,920 Hall cuts, found valid covers and explicit connected assignments on 1,274 reserve-feasible inputs (598 of odd leaf count), and audited 19,110 auxiliary vertex deletions. These finite checks supplement the proof.

## Why a small fixed hub cannot always use a t-slot cover

Let t≥2. Take two universal labels h,x, with p_h=t and p_x=2t(t−1), and 2t−1 other labels y_i of quota t. For each i use 2t slots seeing {h,x,y_i} and no other slots. The quota total is the slot count. A family containing h or x sees everything and omits at least one quota t when proper. A family containing only y labels has disjoint slot neighborhoods, each contributing surplus t. Thus the full reserve holds and there are 2t+1 labels, but at least 2t−1 slots are needed even to hit all y labels: each slot sees just one of them. So the t-slot construction for the particular hub h fails when the equal-quota hypothesis is dropped. This is not a counterexample to connected realization: differently arranged endpoints, or a different choice of hub, are not ruled out.

## Width-sensitive excess bound

The same auxiliary graph yields a stronger sufficient condition below the extreme width. Write ell for the number of non-hub labels and suppose t<ell≤2t. Set d=2t−ell+1 and K=max(0,ell−t−1). Then a universal hub suffices if
```text
(p_h−t) + sum of the K largest leaf quota excesses (p_i−t) < t d.
```
For ell≤t there is no quota-excess restriction: each leaf sees at least 2t slots, so choose distinct eligible slots greedily and force them to h as in the proof above. At ell=2t the displayed test reduces to the preceding largest-excess version. At smaller width it allows larger excesses without requiring divisibility.

To prove it, use the same deletion variables k,f,b,c, and D=2t−ell=d−1. Suppose c≥k+2f+d+1. Since c≤ell−k, we get k≤ell−t−f−1, so k≤K and f<t. Substitute the lower bound on c into c(t−f)≤t(1+k)+Delta_X−f, with Delta_X the hub plus deleted-leaf excess. Then
```text
Delta_X ≥ (k+2f+d+1)(t−f)−t(1+k)+f
        = t(d+2f)−kf−2f²−df
        ≥ t d + f(t−f),
```
where the last inequality uses k≤ell−t−f−1 and d=2t−ell+1. This contradicts the displayed test. Thus c≤k+2f+d. Counting the leaf-free odd components as before gives odd(H−X)≤|X|+d; parity improves this to |X|+D since ell and D have the same parity. Add D mutually adjacent universal dummy vertices to H. If all dummies are deleted the improved bound is Tutte's condition on that cut; otherwise the surviving graph is connected (and has even order for the empty cut), so Tutte applies there too. Deleting the dummies from a perfect matching leaves at most D original vertices unmatched.

Let g be the number of slots whose twin copies serve two leaves, j the number whose copies serve exactly one leaf, and z the number of unmatched leaves. Each singleton-serving slot has an unmatched copy, and consequently j+z≤D and 2g+j+z=ell. Keep the used slots, then give every unmatched leaf a distinct additional eligible slot. The final count is g+j+z=(ell+j+z)/2≤t. There are always fresh eligible slots for these additions because each leaf sees at least 2t. Complete and swap the two matchings exactly as above. This is still not a fixed-threshold result for arbitrary quotas or for graphs without a universal label in the slot model.

The extended replay additionally checks 608 reserve-feasible profiles admitted by the width-sensitive test, including 332 with odd leaf count, and 9,120 auxiliary graph deletions. The two modes share the same literal quota completion and star-switch audit.

## Fixed-reference fans with forbidden slots

A separate augmentation works for arbitrary quotas and does not require a universal label. Fix any one-incidence quota matching M and root h. For each label i in a prescribed target set T not containing h, suppose a physical slot w_i currently owned by i also sees h. Let F be a set of forbidden slots disjoint from the w_i. If |T|+|F|≤t, there is another quota matching agreeing with M on F whose disagreement with M contains all the star edges h–i on the specific slots w_i.

For each slot s draw a unit-capacity gate from its M owner to a slot node, and allow the slot node to send that unit to any eligible label. Forbid F and the w_i for the routing step. Demand one unit of flow from h to each label in T. For a label cut with h outside the receiving family I, the full incoming gate capacity is exactly |N(I)|−p(I), because all slots currently owned by labels in I see I and all other slots that see I contribute one incoming gate. Removing F costs at most |F|. Removing the return slots costs at most |T minus I|, since their respective owners are the target labels. Thus the remaining incoming capacity is at least t−|F|−|T minus I|≥|T intersect I|. In the expanded max-flow network this is precisely the needed cut bound: a gate from outside I with any permitted destination in I costs at least one whichever side its slot node is put on, and a target outside I contributes its unit sink arc. Integral max flow provides one route from h to each target, with distinct physical slots.

Close each route by its designated w_i from i to h. Each gate is used at most once, and the resulting circulation balances the number of owners changed at every label. Reassign each used slot to its selected destination and leave other owners alone. This gives the required matching. No assertion is made that the constructions for two disjoint target groups can be combined without losing some of their disagreement edges. For a universal root every leaf owns a compatible slot, so in particular a connected support with **either reference matching fixed** is obtained for at most t leaves, without equal quotas.

The same cut test characterizes feasibility for this specified routing construction more generally: for every receiving family I not containing h, the number of currently outside-owned slots seeing I that are neither forbidden nor designated returns must be at least |T intersect I|. The uniform size bound is only an immediate sufficient case. The replay includes 1,057 reserve-feasible fan networks, with 159,544 directed cuts across all generated inputs and 1,562 designated return swaps verified.

## Two-color fan certificate at the full width (conditional)

Fix a reference quota matching and root h. For every other label i choose a distinct physical return slot w_i currently owned by i and eligible for h. Remove **all** these slots in the gate network. Write a(I) for the number of remaining physical slots owned outside a receiving family I that see some label in I. If
```text
2 a(I) ≥ |I|      for every nonempty I not containing h,
```
then there are two quota matchings whose assignments on each w_i are i and h in some order. The test is also necessary with these designated slots and the given reference ownership. It is not claimed that all models admit such a choice.

Give each remaining gate capacity two and demand one unit at each non-root label. The displayed inequalities are the max-flow cut conditions, by the same gate argument as above. Take an integral flow f and close it back to h with an artificial sink-to-source arc to view it as a circulation. Impose integer lower and upper capacities floor(f_e/2), ceil(f_e/2) on every arc. The half flow is feasible and integrality of circulation gives an integral f_1; then f_2=f−f_1 is also an integral circulation. Each real gate is used at most once in each color, and each unit target demand is in exactly one color. In each color, replace the artificial wrap and target deliveries by the corresponding designated physical return slots from targets to h. This leaves balanced ownership changes. In the color targeting i, w_i changes from i to h; in the other color it stays with i because it was excluded from both gate networks. Thus the two quota matchings disagree on the required star edges.

For necessity, express each of the two matchings as ownership changes from the reference, sending an arc along each changed slot from its reference owner to its new owner. Each change system balances at every label. Their sum uses every gate at most twice and sends exactly one unit i-to-h on each designated return slot. Delete those designated changes; the residual is a flow supplying one unit at each non-root label from h. Hence the displayed cuts are necessary as well.

The open selection problem is to choose reference owners and simultaneous return slots so all the residual fan cuts meet this bound. Original reserve supplies at least t incoming slots at every cut; it does not by itself control their loss when *all* target returns are removed.

The literal checker independently enumerates quota-matching pairs on 1,419 reference/return specifications, 486 feasible, and verifies the two-color cut equivalence with 4,945 cuts.

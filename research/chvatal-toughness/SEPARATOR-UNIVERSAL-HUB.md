# A universal label near the equal-quota case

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

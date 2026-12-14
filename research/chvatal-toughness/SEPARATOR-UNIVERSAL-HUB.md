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

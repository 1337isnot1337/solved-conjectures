# Fixed-exterior lifting by pairing equal root stubs

**Scope.** A sufficient contraction-lift condition for the balanced complete-interface separator-slot model. It preserves the given exterior endpoints. It neither settles the general fixed-endpoint lifting problem nor resolves Chvátal's toughness conjecture. Same-author check only; no priority or independent review.

Let A be a proper label family in the balanced model, let s(A)=|N(A)|−d(A), and suppose every nonempty proper U⊂A satisfies s(U)≥s(A)+g. A need not be tight. Fix a successful connected even assignment after contracting A, and leave all its exterior endpoints fixed. Each retained A-internal slot has two available seats; each cross slot has one available seat and its other end fixed in one exterior component. Write E_e for the nonempty set of allowed A labels on an available slot. Within each exterior component pair up its cross slots; this is possible because its cut in the contracted even support is positive and even.

Replace each cross-slot pair e,f temporarily by a two-seat physical slot on E_e∩E_f. Require these intersections to be nonempty. Keep each original two-seat slot unchanged. Let b be the number of paired stubs whose eligibility sets are distinct, r=g−b, a=|A|, and D0 the incidence excess of the resulting compressed system after private slots are removed. If
```text
r≥12,     a≤2r+1,     D0≤6r−1,
```
then the original fixed exterior assignment lifts. In particular equal-profile pairing costs no reserve. The count b can be replaced by the maximum cut-specific loss computed below, divided by two with rounding up.

## Proof

Exactly 2d(A) seats are available on slots seen by A. Among all their initial 2|N(A)| seats, 2s(A) are not available. For any proper nonempty U⊂A, the available incidence count w(U) on slots meeting U therefore satisfies
```text
w(U) ≥ 2|N(U)|−2s(A) ≥ 2d(U)+2g.
```
Write N0 for the neighborhood in the paired system. Each pair's discrepancy between its old contribution and its new doubled contribution is
```text
1[E_e meets U] + 1[E_f meets U] − 2[E_e ∩ E_f meets U].
```
It is 0 if the profiles agree, and otherwise is 0, 1 or 2. Hence 2|N0(U)| ≥ w(U)−2b. All compressed slots have nonempty eligibility, and their number is exactly d(A). We have reserve at least r. Removing forced singleton loops does not change the surplus or eliminate any A label: the reserve of the complement of a singleton guarantees at least r units of demand after private-loop removal. The one-label case is immediate and needs no theorem.

Apply the [six-reserve theorem](SEPARATOR-SIX-RESERVE-FULL-CLOSURE.md) to obtain a connected even assignment on the A labels. Expand each compressed edge between a_1,a_2 into the two original cross slots, with A endpoints a_1 and a_2 respectively, both eligible on both stubs. The given exterior component connects those fixed exterior endpoints; this also works when the compressed edge is a loop (use the same A label on the two different physical slots). Every A-to-A connection made by a compressed edge becomes a walk through its corresponding exterior component and every exterior component has a cross pair. Thus the support stays connected, all A incidences are unchanged, and no exterior endpoint moves. This proves the lift. For a sharper test use the maximum over U of the sum of the displayed discrepancies, instead of bounding it by 2b; or directly compute the reserve of N0 by anchored mincuts.

Equal-profile pairs give an elementary sufficient parity condition within each exterior component: each A-eligibility profile there occurs an even number of times. If unequal pairs are allowed, a minimum-b pairing is precisely a minimum-cost perfect matching on the stubs of each component: edges are allowed if the profiles intersect, and have cost zero for equality and one otherwise. This minimizes the uniform debit bound, not necessarily the exact cut-specific deficit or compressed excess. Failing the pair certificate is no evidence that the original fixed quotient cannot lift.

## A family beyond the linear-gap lift certificate

Let g≥12 and let A consist of 2g+1 cyclically ordered labels of demand k=g+1. Start with k copies of every cyclic pair, one unit of reference ownership per copy at its first cyclic endpoint. Add an exterior label z of demand t=k. Make all existing slots eligible also for z. Replace one physical cyclic pair with two copies, and add t−1 universal slots. The total number of physical slots is d(A)+t and all see A, so A is tight. A nonempty proper U⊂A gains at least g+1 from the original directed cycle and t−1 from the added universals; the extra copy can only help. The internal gap is exactly g, as a singleton avoiding the copied pair witnesses equality. Any proper family containing z sees every slot, so the entire system has proper reserve t.

In the contracted model use the two copied slots as cross edges and the t−1 added universals as z-loops; all original slots other than the copied slot are A-loops. Pair the two equal-profile cross stubs. The compressed system returns to the original cyclic pair pool, D0=0. Its connected assignment can also be seen directly: make one full cycle, and assign all remaining copies as loops at their first endpoint. It expands with the exterior endpoints unchanged. Here a=2g+1 and the older gap a−2 is 2g−1, strictly larger than the available g. This is not a relaxation for arbitrary fixed exterior stubs: the [existing obstruction](SEPARATOR-LINEAR-LIFT-OBSTRUCTION.md) is not contradicted, since its compressed pool itself lacks the new theorem's width/reserve guarantee.

A non-twin example uses a=2g−1 and enlarges the second copied A-profile by one other cyclic label. The maximum discrepancy is one, the intersection on the copy pair is unchanged, and r=g−1 still suffices for g≥13. A singleton outside the enlarged pair supports the same exact-gap calculation. The examples and discrepancy computation have a direct bounded replay; the argument, rather than those replays, proves the stated contraction-lift condition.

**Attribution.** Uses the existing [tight-family contraction model](SEPARATOR-TIGHT-CONTRACTION.md), ordinary Hall reserve, and the cited six-reserve theorem. Pairing exterior cross stubs and bounding profile mismatch is the new transfer. No claim about arbitrary tough graphs.

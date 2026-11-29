# Closed local pairing for bridge splices

Partial research on [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). In the [three-state bridge optimizer](BRIDGE-MARK-SHORTAGE.md), the local pairing and mark allocation for a fixed vector of incoming arm counts can be done with a constant number of arithmetic operations. The aggregation over child count vectors and the fixed-link recursion are unchanged.

## Consolidate E marks at an anchor

The endpoint components changed by the bridge routes are paths. First select labels by O, E, U priority and erase neutral O marks as before. In any complete placement, keep one E mark at an anchor and move all other E marks at that anchor immediately next to it, onto the same route. Removing internal E entries from their old paths cannot increase shortage: U gaps stay fixed, and exterior E indicators can only disappear. Adjacent duplicates of the kept E do not change any term of the shortage. The tied-anchor geometry realizes the new order on the chosen route. Repeat independently at every anchor. Thus keeping just one E representative at any anchor with positive E stock gives exactly the same global optimum, and witnesses can restore the omitted marks beside it. This assertion concerns complete path shortage; it does not equate every pinned intermediate ownership state.

## Pairing without E marks

Let c0, c1, c2 count the normalized incoming arm types. Remove any outgoing arm and any exceptional pair first, so the remaining count is even. For u U marks, with at least one ordinary pair, the exact extra shortage for the remaining pairs is

~~~text
max(0, c2 + 2u - c0).
~~~

If there are no pairs, only u = 0 is feasible, at cost zero. Already accrued arm costs do not belong to this formula.

With j > 0 U marks, a pair of state a and state b costs a+b+2(j−1): the first append U in state a costs a, subsequent U marks cost two, and closing state 2 against b costs b. With zero marks use the three-state closure table. Compare either cost with the contribution to the baseline c2+2u. The only savings are one for each 0–2 pair, two for a marked 0–0 pair, and one for a marked 0–1 pair. Each uses one distinct state-0 arm per unit of saving. The first kind uses a distinct state-2 arm, and the other kinds save at most two units per mark. The saving is at most min(c0,c2+2u).

Pair as many 0 arms with 2 arms as possible. Pair the remaining 0 arms together, putting one final 0 with a 1 if their count is odd; even parity of the total ensures that a 1 exists in that case. Finish the other pairs arbitrarily. Activate 0–0 pairs first and the possible 0–1 pair second, one mark per pair, and distribute any surplus marks anywhere. This attains the bound and gives a witness.

## One exceptional E, with or without an outgoing arm

Choose the outgoing arm type if one is needed. If there is an E representative, choose whether it goes on that arm or on a single exceptional closed pair, and choose the pair's two types if needed. There are constantly many choices. For the selected special parts (at most two), classify each one's U allocation as exactly zero, exactly one, or at least two. For each regime consider its canonical order or orders: if there is one U with the E, either side may be used; with at least two U marks, place E between the first U and the remaining U marks.

Within a regime, the output state of each special part is fixed once its canonical order is selected. Its cost is fixed in a singleton regime and has slope two in the U count in an at-least-two regime. This follows because all but a bounded prefix are a repeated append of U to state 2. Closing a special pair or appending the outgoing token label does not change the slope. The two order choices for a single U and E are tested separately. Evaluate any run of U marks in constant time.

If ordinary pairs are present, set each special allocation to its regime minimum and put the remaining U marks on ordinary pairs. In fact increasing the special allocations by a total of t raises their costs by 2t. The ordinary formula can then fall by at most 2t, with output state unchanged. Conversely, if ordinary pairs are absent, the special parts must absorb exactly the full stock: any feasible allocation in the chosen regimes is optimal within them, since the sum of the affine costs is then constant. Starting at the regime minima, place any leftover on one unbounded special part if one exists, and reject the branch otherwise. Negative leftover is always infeasible.

This local minimization needs a constant number of state, order and regime choices, independent of the mark counts. One can reconstruct using the selected regime allocation and the ordinary greedy pairing, then restore all O marks and adjacent E duplicates geometrically. Actual output construction scales with the size of the explicit paths and cycle stock, as expected.

## Checks

The [integration checker](verify_bridge_mark_profiles.js) compares the constant-work local rule with recursive allocation on 10,000 closed and 10,000 outgoing local profiles, checking every outgoing state. It also retains direct exhaustive enumeration and the earlier twelve-profile solver for comparison on all 2,200 generated forests and the fixed-link, two-tail and order-sensitive fixtures. All agreed. The simplification is exact for the supplied bridge-splice scheme; the unrestricted Gallai conjecture remains open.

# Pooled one-interior insertion budget

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). Fix the base cap-two partition, bridge splices and each pending even-bridge-degree U midpoint's allowed final endpoint edges, as in the [one-interior geometry](ONE-INTERIOR-CAPACITY.md). An allowed insertion can be carried out independently of the others: it preserves all old endpoints and splice options, and multiple insertions may use the same edge. The problem here is only to minimize the exact shortage for these supplied choices, not to optimize the base partition. Each mark must have at least one allowed edge, or the instance is infeasible.

Let n count the new U marks, M0 be the old shortage, and q0 count all old U vertices, excluding the pending marks. The desired budget is equivalent to net increase M_new − M0 − n at most q0 − M0. Use the exact endpoint-word formula to assign each mark a default net cost of one and the following discounts. A discount is a slot of capacity one and reward either one or two. An edge of an endpoint path is an insertion location between consecutive vertices; an endpoint cycle also has the wraparound edge.

## Discounts on final components

- On a path with E and at least one old U, create a reward-one left slot only if there is an E before the first U. An allowed insertion edge before the first E qualifies for it. Create the analogous right slot when there is an E after the last U, using edges after the last E. By the [exact increments](ONE-INTERIOR-CAPACITY.md#exact-increments-for-general-endpoint-words), an insertion in either region removes the whole exterior E charge on that side. A slot with no possible edge has no effect.
- On a path with E and no old U, offer the same left and right slots without the old-U condition. As soon as one mark is placed, each side would otherwise pay an exterior charge. Selecting a mark before the first E or after the last E removes that charge. The eligible left and right regions are disjoint.
- On a path with no E but with an old U, there is no discount. On an all-O path, offer a single reward-two slot reachable from every edge: for j>0 marks the net increase is j−2.
- On a cycle with no U and odd E count, offer a reward-one slot reachable from every edge. The old parity charge disappears once any mark is placed, giving net increase j−1 for j>0. All other cycles have no discount.

An untouched component has zero net increase. The cycle rows are valid whenever the supplied geometry permits insertion into those endpoint edges; they do not assert geometric availability.

## Exact optimization by two unweighted matchings

Build a bipartite graph with marks on the left, discount slots on the right, and adjacency whenever a mark has an allowed edge qualifying for a slot. Let v be the maximum matching size in the whole graph and v2 the maximum matching size keeping only reward-two slots. Then the exact minimum net increase is

    n − v − v2.

To prove this, first take any concrete placement. On each used component, match a witness mark to every actual discount earned. There are at most two simultaneous discounts there, and if there are two they are witnessed on disjoint path regions. Since a mark is placed in just one component, the witnesses are a matching. Their total reward equals n minus the actual net increase.

Conversely, for any matching, place matched marks on edges witnessing their assigned discounts and place all other marks on any allowed edge. Each assigned reward is earned. Additional placements cannot undo a selected discount: every qualifying exterior insertion remains a witness and a first-use discount remains earned. Thus the best reward equals the maximum weight of a matching in the discount graph.

A matching's reward equals its size plus the number of reward-two slots it uses, so it is at most v+v2. Start with a maximum matching restricted to reward-two slots and extend by ordinary augmenting paths in the whole graph until it has size v. Augmentation preserves every already matched right vertex, hence preserves all v2 reward-two slots. This proves the formula and gives a placement witness from two unweighted matching steps. In particular the fixed-partition budget passes exactly when v+v2 is at least n+M0−q0. This is also equivalent to the signed min-cost-flow model with unrestricted default placements, unit discounts at cost zero, and the double discount at cost minus one.

## Examples and checks

On O–E–O, insert one U on each side of E. Both exterior charges vanish; the two marks pay their exact shortage of two. One new U on an all-O path has net cost minus one. It can pay for a U on a separate E–E path, whose net cost is one. The earlier per-component capacity test cannot pool that credit.

The [checker](verify_pooled_insertions.py) implements the two matching steps and independently enumerates all allowed assignments in 5,000 generated problems, evaluating the final words directly. All comparisons passed, including 12 negative optima and three forced discount examples. This is a polynomial optimizer for the fixed insertion problem. It does not solve the unrestricted Gallai conjecture.

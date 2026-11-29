# Standalone fallbacks for pooled splices

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). The [pooled optimizer](POOLED-INSERTIONS.md) can admit all individually legal splice options, even when two such options on one host would be incompatible. It suffices that every pending cycle has a distinct, unused dominated fallback vertex.

## Setup and split cost

Fix a cap-two baseline private path partition and its bridge splices. Pending cycles are edge-disjoint from each other and from the baseline paths. Each cycle i has a distinct marked U vertex x_i of even bridge-forest degree with no local baseline endpoint. For each cycle choose a distinct dominated vertex v_i on it, also of even bridge-forest degree and with no local baseline endpoint. Equivalently, find a matching of the cycles to such fallback vertices. The vertices may occur internally on other paths.

Splitting the cycle at x_i and v_i gives two simple paths. Neither end is joined to a bridge path. A U–O or U–E parallel pair has exact shortage two. Its new U mark pays one unit, so the net increase is one per fallback. The distinct vertices make the fallback endpoint pairs isolated from each other and from all splices.

A splice option is recorded on a final baseline endpoint edge when it has a witnessing individually legal local splice on the bridge-glued path represented by that edge. The witnessing mark is absent from its local host, and the splice preserves old endpoint occurrences. In the endpoint graph the operation subdivides that edge at the mark; retaining original bridge splices is justified by the [bridge forest argument](BOUQUET-BRIDGES.md). Multiple options on the same final edge need not be jointly realizable.

## Exact optimization

Construct the [discount graph](POOLED-INSERTIONS.md#discounts-on-final-components) using all individually legal splice options. Let n be the number of pending cycles, v the maximum matching size in the whole discount graph, and v2 the maximum size using only reward-two slots. The best achievable net increase over the baseline in these splices and splits is

    n − v − v2.

For the lower bound, each fallback pays one. Every spliced cycle pays the default net cost of one, apart from discounts actually witnessed. Each attained discount has its witness, and a single cycle cannot witness two discounts: the two exterior slots on a path have disjoint qualifying edge regions. As before, the witnesses form a matching of maximum possible reward v+v2.

For the upper bound, start with a maximum-reward discount matching. Choose one witnessing splice for each matched cycle and use its fallback for every unmatched cycle. **The selected splices use distinct final baseline edges.** Indeed, a component with two eligible slots is a path whose two qualifying edge regions are disjoint. Any other component has at most one slot. Consequently each original bridge-glued path receives at most one splice, even if several of its local hosts were individually available. Different such paths may meet at vertices, which is allowed. Each selected local splice is individually simple, and the bridge-quotient argument preserves simple final paths. This attains the bound with no requirement on how two arbitrary options on the same path would interact. If M0 is old shortage and q0 counts old U vertices, the fixed-scheme budget passes exactly when n−v−v2 is at most q0−M0.

## Shared or incomplete fallback sets

There is also an exact min-cost flow for the restricted scheme of at most one splice per final endpoint edge, with arbitrary eligible fallback lists. Send one unit per cycle through one of its eligible resources. A final baseline edge and a candidate fallback vertex each have capacity one. Charge one for a splice or for a dominated fallback. A final edge can send its unit directly to the sink, or through the unique discount slot for which it qualifies, if any, at the negative of that slot's reward. A slot has capacity one. One may allow an even-bridge U fallback not among the marks and not a baseline endpoint, with cost three instead of one: U–U shortage is four, and only the mark is newly counted in q. Every flow can be reconstructed from its witnessing individual splices and distinct fallback vertices. Every placement in the restricted scheme can claim each earned discount once in the flow. The resulting optimum is exact for that scheme only.

## Forced example

In the [multi-contact obstruction](ONE-CONTACT-ANCHORS.md#strict-example-and-a-boundary), retain a baseline host s–a–j–b–k–c–l–d–t and a parallel endpoint pair from the paths p–s–q and p–t–q. Add cycles b–a–w–u–x–b and v–w–d–c–y–v, with only x and y U. The old obstruction forbids both splices on the host. Take dominated fallbacks u and v. Splice x at a and split the other cycle at y,v, giving

    s–a–b–x
    x–u–w–a–j–b–k–c–l–d–t
    y–v
    y–c–d–w–v
    p–s–q
    p–t–q

The shortage is two, paid by x and y, whereas two fallbacks alone give shortage four. All private edges lie in cycles.

The [checker](verify_splice_fallbacks.py) independently verifies the forced partition and compares the matching formula with exhaustive distinct-edge placement on 3,000 generated problems, including 1,788 with a missing splice option and 109 whose optima require multiple splices. These results apply to the supplied partition, not to the unrestricted Gallai conjecture.

# Review of the logarithmic bound

**12 December 2026.** The [theorem](logarithms.md) gives $h(G)\gg n/(\log n)^{75}$ for every fixed lower bound $0<c<1/2$ on the independence ratio, at all sufficiently large orders. This is a partial result on [#1631](https://github.com/1337isnot1337/solved-conjectures/issues/1631). Even an improvement from a power of a logarithm to a single logarithm would still leave the qualitative question open. There is no independent mathematical review or Lean verification.

## Sources and relation to earlier work

The [source audit](audit.md) gives the exact conjecture and distinguishes it from maximal sets, blockers in special graph classes and random sampling. [Alon's paper, version 2](https://arxiv.org/pdf/2103.05998v2#page=2) contains the square-root examples and the high-density construction used for our first application. Section 1 of [the theorem](logarithms.md) uses his independence number formula and gives its own elementary avoidance argument for a fixed deletion budget. We do not need uniqueness of the extremal Hamming families.

The use of local labels for a global deletion choice builds on the [random sampling construction](https://github.com/1337isnot1337/solved-conjectures/blob/d58b2b51b476eb7950f943cad9083683e5a2cc81/research/afkk-random-induced-subgraphs/proof.md). The new proof replaces the earlier [individual lists and gap comparisons](proof.md#3-certificates-and-sharing-information) by [routes to ordered outputs](routing.md), using [Valiant–Brebner random intermediate addresses](https://doi.org/10.1145/800076.802479). It incorporates the error from every layer into the number of positions deleted in a block. The resulting statement improves both the exponent and the range of independence ratios of the [earlier partial result](buckets.md).

## Mathematical self-review

1. **Input quantifiers.** The table maps are fixed before any pins. The allocation estimate is uniform over all subsets of the object identifiers. The routing estimate first removes bad ends as a function of the forbidden positions alone. After these exclusions it works for every matching, with paths chosen for that matching. No probability is taken over deletions.
2. **Dropped claims.** Omitting a bit of a message can evade an equality check. This never creates a gain in a sender. On a path leaving a full sender, the first such omission makes the relay nonfull. Rule 1 for ports prevents two failed paths from paying at the same relay. In particular, a port alone from a partial relay cannot join two paths into one.
3. **Unit 0.** An incoming port knocks out unit 0 in ordinary mode. If a successful claim could also collect the loss of that same unit, the accounting could fail. The marking rule forbids the incoming port itself whenever unit 0 is actually targeted. In active mode the remaining positive units use a path, so at least one additional active slot is missing whenever a nonempty set of those units is unavailable. The direct graph test below includes a failure example for dropping the extra port prohibition.
4. **Cycles of claims.** A sender cannot name its own ordinary slot. It can name an ordinary unit of any other group. There is no presupposed hierarchy of who pays for whom. The upper bound traces paths through columns, takes just the targets arriving at full outputs and uses a simultaneous count. Even when a path names a unit on a different path this count still holds.
5. **Order and omissions at outputs.** A lowest common ancestor requires the two cut bit strings to agree whenever both outputs are full. There may be arbitrarily many unused addresses between them. For the construction in the other direction one can choose the cut from the used left messages alone, with zero for an empty left side. Sorting is possible because the network can route any matching of allowed ends.
6. **Heterogeneous requests.** The stage bound $K$ counts distinct objects with requests remaining. A single object may have up to $m$ pending requests. All use the same bucket in a stage, with one sender per rank. An unserved object is charged once to the excess in the bucket map or to at least one distinct unusable sender. No factor $m$ is needed in the recurrence for $K$.
7. **Collateral exclusions.** Coincidences in one stage with an unrequested object come from at most one other polynomial, regardless of how many ranks are assigned. The argument points are distinct because $p>Q\ge b$. At most $d(d-1)$ block vertices or unit coordinates are lost to all the stages. A pinned block is discarded in its entirety and all its ranks are requested. Every path used in the lower bound avoids all pinned relays, so its incident units, including the unit 0 at the next port, have a free coordinate.
8. **Cost of robustness.** Only array labels and labels specifying a forwarding destination have a single representative per variant at a sender. The array's disjoint rows and columns let fewer than $L$ pins rule out fewer than $L$ ways to read a prescribed record. For the port the same bound holds for the number of damaged destinations. All other sender labels have $L$ copies per variant. The size estimate charges the square root of the product of record count and replication, with no free assumption of a compressed circuit for a random map.
9. **Scale.** The estimate for the number of extra vertices is uniform in the inner graph. In the first application the inner graph can be extremely large but is fixed as the outer order tends to infinity. In the second it grows with the desired order. The margin between the two density constants absorbs the auxiliary vertices and the padding. Both applications prove a statement for every large order.

## Finite diagnostics

Run in this directory with Python 3.12 and assertions enabled.

```sh
python3 check_network.py
python3 check_assignment.py
```

[The network script](check_network.py) checked 16,380 unit masks, 211 sets of forbidden positions in a four-address network and all 6,643 resulting allowed matchings. It tested 390,625 strings on eight output positions, finding exactly 495 feasible ones by the tree cuts. It also built an 88-vertex graph with two senders and two relays. This small model uses direct target labels and no intermediate columns. Exhaustive branching gave independence number 8 with 712 maximum sets. Each separate removal below raised the independence number to 9.

| Removed rule | Maximum sets in modified graph |
| --- | ---: |
| A targeted unit 0 forbids incoming port labels | 20 |
| Port destinations are unique | 55 |
| Full outputs agree on the cut | 32 |
| An incoming port forbids ordinary slot 0 | 46 |

[The assignment script](check_assignment.py) checked 15,930 stored records, 26,376 small label attacks, 26,208 maps with 84 tail bounds, 4,536 examples with partial block requests, 4,060 inner graph deletion sets and 961 two-stage mark patterns. The exact integer checks included 48 parameter choices with 2,755 stages. These verify local and numerical consequences. The asymptotic probability estimates and the amplification lemma rely on the written proofs.

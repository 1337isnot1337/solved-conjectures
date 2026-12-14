# Pair-gluing obstruction and the stretch barrier

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** This continues [the five-exit routing theorem](EXCEPTIONAL-EAR-EXIT-ROUTING.md) for the exceptional shared eleven-edge scaffold. It is not a resolution or a priority claim. Direct audit; no independent review.

**Pair-gluing theorem.** Every five-path routing in the theorem, after reserving the long rim arc, has total length at least 41, hence at least 18 matched-block visits. This holds for arbitrary graph order. The additional restriction is that every pair of paths has to coexist as actual alternating paths, not merely pass the necessary loss condition in the first theorem.

Number the exterior matching-block visits along a routed odd path of length $s$ from 0 through $(s-3)/2$, leaving no visits when $s=1$. Two simple alternating routes can only intersect at shared exterior matching blocks, as each visit traverses both vertices of its block. Because each route is simple, the identifications between their block lists form a partial bijection. Its gluing always identifies the two input positions with each other and the two output positions with each other, since all routes go from the first color to the second. All other vertices are distinct.

The replay expands each of the two routes to individual vertices for every partial bijection, keeps one matching edge for each shared block, and retains the nonmatching edges separately. If two of those nonmatching edges coincide physically, the gluing is impossible: the original routing was constructed with nonmatching edge capacity one. Otherwise it tests the union of the macro and these two physical paths for simple dyadic cycles. A cycle detected in this union also exists in the full graph. Identifications with a third route cannot collapse it: they cannot identify two different existing blocks of the pair, because each block has at most two visits, and the exact overlaps of the pair are already specified.

Applying [the pair replay](verify_exceptional_ear_pair_gluings.py) to the signatures surviving the first ledger gives the following counts. The last column counts signatures for which **one pair** has no valid gluing at all; the pair may differ by signature.

| Total | Pass the first ledger | Have an impossible pair |
| ---: | ---: | ---: |
| 35 | 5 | 5 |
| 37 | 4 | 4 |
| 39 | 28 | 28 |

There are no remaining signatures below 41. This finite table concerns the fixed interior macro and the short routing budget, not an enumeration of whole graphs up to a chosen order.

**Stretch barrier.** The pair approach cannot on its own exclude all routing signatures. Fix any instance of the entire dyadic-free subcubic exceptional scaffold $B$, including its rim, and pair the ten local ports in any opposite-color bijection. Choose a power of two $Q>|E(B)|+5$ and attach disjoint new paths of odd length $3Q+1$ for the five pairs. This saturates all ten local ports. The enlarged subcubic scaffold is still bipartite and dyadic-free: any new simple cycle traverses each selected new path entirely, and therefore has length
```math
3rQ+(r+b),\qquad 1\le r\le5,\quad 0\le b\le |E(B)|.
```
It lies strictly between consecutive multiples $3rQ$ and $(3r+1)Q$ of $Q$. All powers of two above $Q$ are multiples of $Q$. Cycles avoiding every new path were already in $B$. A matching witnessing conformality of the old rim extends by matching the new internal vertices in pairs, and the new cycles are all longer than the rim. The old scaffold has no shorter four-divisible cycle, as shown in the classification, so the rim retains least conformality.

The new internal vertices have degree two, so this construction is **not** a cubic graph or a counterexample. It shows where the proof must change: it needs to exploit the third edges at those internal vertices or a genuinely global condition on the exterior. Merely improving the local bound by rejecting more lengths cannot finish the argument.

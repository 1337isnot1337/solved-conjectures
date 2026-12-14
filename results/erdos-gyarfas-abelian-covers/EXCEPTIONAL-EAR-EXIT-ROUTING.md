# Uncrossing the five exits of the exceptional eleven-ear

**Erdős–Gyárfás ([tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Structural partial result for a fixed local scaffold inside finite cubic bipartite graphs of arbitrary order. It does not eliminate the exceptional shape, resolve the conjecture, or establish priority. Direct written audit and a bounded local replay; no independent review.

Use the [exceptional shared eleven-ear](ELEVEN-EAR-SHARED-BLOCK-CLASSIFICATION.md) and the labels in [the vacant-port note](EXCEPTIONAL-EAR-VACANT-PORTS.md). The **macro** consists of rim sites from $-2$ through $5$, both short ears $0-A_0-A_1-3$ and $2-B_0-B_1-5$, the three-edge path from $-2$ through $U_0,U_1$ to $A_0$, and the seven-edge path from $A_1$ through $V_0,\ldots,V_5$ to $1$. The twelve macro vertices of macro degree two have exactly one edge outside the macro edge set in any simple cubic completion. Two of those edges continue the long rim arc between $-2$ and $5$. The other ten ports are ordered as
```math
(4,U_1,V_1,V_3,V_5),\qquad (-1,U_0,V_0,V_2,V_4),
```
with the two arrays representing opposite sides of the bipartition.

**Claim.** Let the containing graph be finite simple cubic bipartite and have no power-of-two cycle. Match the consecutive rim pairs starting at $-2$ and keep the exterior matching witnessing conformality, including the matching pairs inside the added ears. There is a routing of the ten ports into five alternating exterior paths, each joining opposite colors, with interior contained outside the macro. Reserve the long rim arc separately. The sum of the five lengths is at least **35** in **every** edge-capacity routing of this kind; equivalently the five paths need at least 15 matched-block visits, counted with multiplicity. The paths need not be mutually vertex-disjoint. A port-to-port chord is allowed as a path of length one.

## 1. Existence and block capacity

The macro is saturated by the described perfect matching: the four consecutive rim pairs and all the matched pairs inside both short ears and the two additional path segments. Outside the macro, contract each matching edge and direct every nonmatching edge from the first color to the second. An exterior block has two inputs on its second-color vertex and two outputs on its first-color vertex. Direct unmatched chords between ports the same way; each port has just one nonmacro edge. The long rim arc is a directed path in the contraction (the reverse physical direction starts at $-2$), so reserve its arcs without leaving an unbalanced exterior block.

Pair incoming and outgoing arcs bijectively at each remaining balanced block. The directed paths from the five sources end at five distinct sinks, because a deterministic successor chain with a predecessor-free start cannot join an already closed directed cycle. A path can revisit a block using another input. Delete any directed loops on it; this keeps endpoints, leaves port arcs intact, and produces simple paths sharing no unmatched edge. Uncontracting turns each exterior visit into a single traversed matching edge. Every block has at most two visits over the resulting paths and the reserved rim path. This step does not prove the two vacant rim ports pair with one another.

## 2. When two routes are forced disjoint

For distinct opposite-color ports $a,b$, use the exact macro-return spectrum: all lengths of simple paths between $a,b$ that use only macro edges. A positive odd integer is *legal* for an exterior route from $a$ to $b$ if it does not form a power of two when added to any macro return. Also forbid length one when $ab$ already belongs to the macro: a second physical edge would violate simplicity. These are necessary conditions, not sufficient ones.

Suppose two routed paths $a\to b$ and $c\to d$ of lengths $s,t>1$ intersect at an exterior matching block. Both visit both vertices of that block and traverse the matching edge in the same direction. At that block exchange the remaining tails. The resulting directed walks go from $a$ to $d$ and from $c$ to $b$. Erase directed closed walks by removing simple directed cycles in the contracted exterior. Each erased cycle lifts to an actual simple alternating cycle because all its matching blocks are distinct. Its length is even, at least six and not dyadic. A directed self-loop would be a second edge joining a matched pair, impossible in a simple graph. The $4$- and $8$-cycles and all higher dyadic lengths are forbidden. Both trimmed paths keep their first and last nonmatching edges, since the trimming takes place outside the macro and no port can occur internally. In particular their lengths are at least three. Their lengths $x,y$ are legal for the crossed pairing, and $s+t-x-y$ is a sum (possibly empty) of the allowed lost cycle lengths. If no such pair $x,y$ exists, the original routes must be internally disjoint. A chord has no exterior interior, and so is disjoint from every other route immediately.

For any set of routes where all pairs are forced disjoint, their endpoints are distinct and their interiors avoid the entire macro. A simple cycle in the macro with these routes treated as weighted edges expands to a simple cycle in the graph. The replay uses exactly this implication. It never substitutes a numerical length for an exterior walk that may intersect a second walk.

## 3. Local certificate

The [standalone replay](verify_exceptional_ear_exit_routing.py) first computes the exact macro-return spectra by depth-first enumeration in this one 20-vertex macro. It then considers all bijections between the two displayed port arrays and all legal positive odd lengths with sum at most 35. Lost lengths are determined by the additive closure from §2, up to the route budget; no loss larger than the budget could enter the test. For each assignment the certificate tests all pairwise forced-disjoint subsets, and rejects it if the macro plus a subset contains a simple dyadic cycle. The code searches for a simple path joining the endpoints of the subset's first route after omitting that route, and adds its length. It loops over every subset, so there is no assumption that a cycle must use every route in a selected subset.

| Total length | Individually legal assignments | Not rejected by the disjoint-route tests |
| ---: | ---: | ---: |
| 25 | 4 | 0 |
| 27 | 2 | 0 |
| 29 | 20 | 0 |
| 31 | 23 | 0 |
| 33 | 66 | 0 |
| 35 | 90 | 5 |

No individually legal assignment has total below 25. For an example of the deletion-length condition, take the otherwise surviving length-31 layout pairing $4$ to $V_4$ with length 7 and $V_5$ to $U_0$ with length 13. After swapping at any shared block the only crossed lengths compatible with the individual returns and total at most 20 are 13 and 5, for a loss of two. This is impossible. The routes are therefore disjoint and close a 32-cycle using two disjoint macro returns: $V_4,V_5$ and $U_0,-2,-1,0,A_0,A_1,3,2,B_0,B_1,5,4$.

The five length-35 assignments merely pass this test and need not be attainable. In particular one cannot infer a cubic counterexample from them. For the global argument the next task is to constrain the allowed route intersections, or replace the choice of the reserved rim arc or the matching to force a shorter route packing. No such upper bound has been shown here.

## Literature boundary

See [Erdős's question](https://doi.org/10.1016/S0012-365X(96)00173-2), [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594) for minimum-counterexample structure and finite bounds, and [Tranquilli](https://arxiv.org/abs/2608.02675) for a certified finite cubic-bipartite search. The currently maintained [Duran Ballester reduction](https://github.com/FragileTech/hypostructure) explicitly leaves six outcome families to exclude, notwithstanding the earlier [Zenodo deposition](https://zenodo.org/records/22019344) whose title claims the full result. The bounded literature check did not locate this exit-routing argument; it gives no priority claim.

# Verification and scope

## What the proof establishes

On 11 December 2026 the [bounds ledger](https://github.com/teorth/optimizationproblems/blob/fe733726072fa00b0a7747bbb186b0a4430e61a1/constants/5b.md) listed a lower bound of 8/15 and an upper bound of 5/9. The [proof](PROOF.md) advances the lower bound for all finite sets in the question. It does not determine the greatest possible constant. The term proportional to the number of points is important. A fixed additive improvement in each connected component alone would not imply a larger constant.

The [prior-art screen](SOURCES.md) records the precise target and sources checked. In particular we used Ouahchi's first theorem as stated in his 1 December manuscript. We have not independently replayed his Lean verification. The underlying problem and the two endpoint proofs are due to the authors and contributors identified there.

## Checks on the argument

This is a self-audit. There is no claim of independent mathematical review, external refereeing or Lean verification. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this publication.

- **Scope of minimality.** All graphs obtained by deleting edges are still in the class. The two-edge incompatibility test adds edges only to a piece missing at least three original edges. The replacements save an edge unless the piece is a single triple, which is handled directly. For three terminals the possible new forbidden configuration is checked explicitly.
- **Touching edges.** One removed edge can contribute multiple exterior incidences. A light component must touch at least two *different* removed edges when the parent's slack is below 21. This is used before passing to a weaker incidence count. A component gets a minimum transversal containing any *one* prescribed point. Simultaneous choices in the same component use separate compatibility arguments.
- **Restoring vertices.** The three deleted claw neighbors are independent. Thus each new isolate sees all three on different edges, and restoring any one of them restores all isolates. A missed component survives as a separate component after restoration. Reversing the order of the other two deletions forces at least two distinct edge contacts from each.
- **Five covering five.** In the exceptional boundary count exactly three components remain and each accounts for two incidences. The point $c$ uses two, even if the label $r$ equals $p$. The choices through $c$ and $r$ therefore use different components. This is the reason the last four-point cover can use both outside points.
- **Radius.** To eliminate an internal triple at a root one uses claw exclusion at the root and its neighbors and cubicity through distance two. A cubic ball of radius three suffices. The [parallel radius-three argument](https://github.com/1337isnot1337/solved-conjectures/blob/f00a030c19058839c156f4f0451b4545971dbadb/research/erdos-757-transversals/RADIUS_THREE.md) eliminates the remaining seven cases at that same radius. The layer estimate uses its [charge to low neighbors](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-7633956751).
- **Four cross pairs.** The seven removed edges have six exterior contacts. Four stay together after deletion. Any other component touches only the third edge through the center and would need slack at least 160. The two-component redundant-edge estimate is below 13, strictly less than the 32 required by the incompatibility test. The checker also tests the last four-component count.

## Reproduction

Run the following command from the repository root with Python 3.12 or later.

```sh
python3 results/erdos-757-sidon-subsets/check_local.py
```

The [checker](check_local.py) uses only the standard library. It starts with three pairs of neighbors, enumerates possible extra edges among them and tests whether three points meet all triples incident to another three. A pair row stands for an edge whose third point is outside the neighborhood. It only tests covers of points with all incident edges specified. Canonicalization uses the 48 permutations preserving the partition into pairs. The separate counting check takes the loose endpoint of the interval for the deletion inequalities and enumerates nonnegative integer component counts. The script is a check on the written proof. It does not decide the exact constant or enumerate all hypergraphs.

Observed output on 11 December 2026 with Python 3.12.3 follows.

```text
176 labelled patterns with an internal triple, five symmetry classes
No internal triple at the root: seven classes, one with only matchings
Deletion, replacement and claw bounds passed
3 covering 3: (edges, components, heavy, isolates) = []
4 covering 4: (edges, components, heavy, isolates) = []
5 covering 5: (edges, components, heavy, isolates) = [(12, 3, 0, 0)]
Four-cross cut bounds and final constant passed
```

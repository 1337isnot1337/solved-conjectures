# Verification of the thirteen-twenty-fourths bound

**Written proof with finite case checks.** See the [theorem and argument](PROOF.md) and [source and scope record](SOURCES.md). The result has had author checks only, with no independent mathematical review, external refereeing or Lean verification. The [owner’s temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission. The exact density in [Erdős 757](https://www.erdosproblems.com/757) remains open.

## Self-audit, 12 December 2026

* **Minimality.** The induction is on edge count for all sparse linear systems excluding the specified five-edge configuration. Every use of the two-edge test is on a piece missing at least three edges. A new edge on unavailable points follows deletion of at least three edges. The last replacement saves at least one edge unless the piece was already a single triple.
* **Component counts.** We drop isolates, keeping the charge of six per isolate. Criticality is used for the stronger requirement of two distinct removed edges per light component only at slack at most two. Availability prescribes just one point. Prescribing two points together needs a separate argument.
* **Leaf classification.** The slack-zero case uses no higher-slack classification. At slack one, a connected deletion of an unavailable degree-two point gives slack zero. The nonsparse repair at deficit two also returns to slack zero. At slack two the application has deficit at least four. The exceptional one-contact split and the case of two unavailable leaves sharing an edge both give two small pieces identified at a point.
* **Two incompatible contacts.** In a nontrivial light piece, three pairwise incompatible points on a single edge would lead to at least three unavailable points at slack at most twelve. At slack two a nonadjacent incompatible leaf and nonleaf can occur. The proof includes the eight-point exception. The separate fork enumeration is used only for nonadjacent contacts of degree at most two.
* **Four contacts.** The four-color test uses only necessary conditions and allows extra vertices and unseen edges. The argument bounding four triple incidences counts all nontrivial components of the remainder. The boundary check tests intersections with the displayed support, so it does not assume a small ambient system.
* **Final count.** Ouahchi’s inequality suffices after the exclusion of adjacent cubic points. The endpoint of the rounding argument with two cubic and six degree-two points is checked directly. We do not rely on an inaccessible proof of the previous lower bound.

## Reproduction

Run the following from the repository root with standard Python 3.12 or later and assertions enabled.

```sh
python3 results/erdos-757-sidon-subsets/check_local.py
python3 results/erdos-757-sidon-subsets/check_leaf.py
python3 results/erdos-757-sidon-subsets/check_twenty_four.py
```

| Check | Output and role |
| --- | --- |
| [Ten-point systems](check_local.py) | 372 admissible completions with disjoint outer edges, 318 with intersecting outer edges. Two types at equality with 32 and 33 minimum covers. |
| [Two or three spokes](check_leaf.py) | 85 and 83 two-spoke extensions, 104 and 98 three-spoke extensions. None passes the corresponding obstruction test. |
| [Four colors](check_leaf.py) | 30 records forcing a tight set and 96 forcing excess boundary. |
| [Forks](check_twenty_four.py) | 11 nonadjacent pairs with a common incompatible point, counted with their originating deletion. In each instance the point is unique and the pair compatible. |
| [Final extensions](check_twenty_four.py) | 52 records per family. The only 48 and 40 choices passing the cover test all create the forbidden configuration. |

The counts are enumeration records, with symmetries retained as described in the [proof](PROOF.md). The first two programs use direct subset enumeration. The last program lists all minimum transversals by branching on a point of the first remaining triple. Its bit sets compare all such covers against the three proposed pairs.

## Additional test

I recomputed the cover sizes of 9,401 [Open Problems Lab records](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/tight/results/near_tight_classes.log.gz). For each reported minimum $t$, a Boolean variable per point and a positive clause per edge were combined with cardinality bounds of $t$ and $t-1$ in separate SAT calls. The former was feasible and the latter infeasible throughout. Applying the new inequality to these checked minima gives 15, 23, 32, 1,177, 699 and 7,455 cases at slacks zero through five respectively. The compressed file had SHA-256 `9ee89fd69e2a18b5d7832453392162145c3e4a7416edb5c637282c6f1f9d010f`. This sample check plays no part in the proof.

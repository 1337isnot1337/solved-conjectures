# Verification and scope

The [proof](PROOF.md) establishes a lower bound for all finite sets in [Erdős 757](https://www.erdosproblems.com/757). It leaves the interval from $7/13$ to $5/9$. The [source record](SOURCES.md) distinguishes inputs, earlier approaches and the new inequality.

## Self-audit, 12 December 2026

There has been no independent mathematical review, external refereeing or Lean verification of this improvement. The [owner’s temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission.

- **Scope of induction.** The induction is on edge count in the sparse linear class excluding the five specified edges on seven points. The two-edge test uses a piece missing at least three edges. The triple on unavailable leaves is added after deleting three edges. A replacement saves at least one edge unless the piece is already a triple.
- **Contacts.** Counting the number of incident points gives a weaker condition than counting the distinct removed edges that meet a light component. The latter condition is used for the perfect matchings. Availability prescribes a single point. Whenever two points in one component are needed, the proof gives a separate compatibility argument.
- **Equality with a leaf.** After removal of the leaf and its neighbors, at least three distinct labels remain. The one-isolate possibility would leave two unavailable points in a system of slack at most five. Deletion of one unavailable point there makes all the others available. For an unavailable point of degree two, both pieces after its deletion must be tight, and a cross arrangement forces them to be single edges.
- **Sparsity repair.** A minimal violating family after the addition through three leaves uses all three units of degree deficit on those leaves. Consequently no other triple meets that family. Removing a cubic point restores sparsity, leaves no isolates and gives a connected smaller counterexample.
- **Final substitutions.** The three-terminal replacement is used only when the opposite terminals do not already span an edge. Every retained terminal has just one spoke. Each of the new triples has at least one chosen point in any transversal. Replacing one such point by a minimum transversal of the removed component costs at most its transversal number minus one.
- **Final count.** When cubic points are pairwise nonadjacent, each degree-two point accounts for at most two of their incidences. The resulting inequality makes Ouahchi’s bound strong enough to exclude strictly negative integer slack. No special geometry beyond the stated reduction is assumed.

## Reproducible finite check

From the repository root run

```sh
python3 results/erdos-757-sidon-subsets/check_local.py
```

The [checker](check_local.py) uses the Python standard library and assertions. It tests finite ranges of the deletion inequalities and checks the ten-point leaf case directly. Fix a leaf on 012 with outer triples 134 and either 256 or 235. These exhaust the label patterns by linearity. Choose the four remaining triples among the 35 triples on the other seven vertices. The checker counts 372 admissible labeled completions in the first case and 318 in the second. For every completion it computes the minimum transversal size by enumeration. After quotienting by relabelings preserving the distinguished leaf, equality occurs in precisely two types, both in the second case. Each has 24 labelings. The two types have 32 and 33 minimum transversals respectively and agree with the [earlier examples](https://github.com/1337isnot1337/solved-conjectures/blob/61439cb182d55a52682addef4c30e231a2d264d7/research/erdos-757-stability/ZERO.md).

As an additional sample check I recomputed the cover sizes in 9,401 [Open Problems Lab records](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/tight/results/near_tight_classes.log.gz). For each record with reported minimum $t$, a Boolean variable per vertex and a positive clause per triple were combined with cardinality bounds of $t$ and $t-1$ in separate SAT calls. The first was feasible and the second infeasible throughout. The counts at slack 0, 1, 2 and 3 were 15, 55, 1,177 and 8,154. The compressed file had SHA-256 `9ee89fd69e2a18b5d7832453392162145c3e4a7416edb5c637282c6f1f9d010f`. This was an auxiliary check of the supplied instances only.

The general argument does not depend on either computation.

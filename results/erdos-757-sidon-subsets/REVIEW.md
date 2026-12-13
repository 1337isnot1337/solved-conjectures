# Verification of the Sidon and transversal bounds

**Written proof with finite case checks.** See the [theorem and argument](PROOF.md) and [source and scope record](SOURCES.md). The result has had author checks only, with no independent mathematical review, external refereeing or Lean verification. The [owner’s temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission. The exact density in [Erdős 757](https://www.erdosproblems.com/757) remains open.

## Self-audit, 12 December 2026

* **Quantifiers.** The 33-coefficient inequality is used only on connected critical systems with an edge. Treat isolates separately. To deduce I11 apply integrality to each critical component before adding back discarded edges. The absence of an arithmetic realization for an abstract system would be irrelevant for a universal lower bound.
* **Matching.** Assign links to components, allowing two prescriptions only when pair compatibility has been proved. The ordinary argument applies to all subgroups and uses criticality of the ambient system. The unavailable-point argument uses one reserved slot and requires every exterior contact to be unavailable. In the two-point separation this applies only after showing both shared points unavailable on the same side.
* **Order of deductions.** Use minimality for nonnegative slack, then induction on edge count for the zero-slack pair property. In the latter induction one can use the weight bound of four per piece off the added edges of a two-edge test. Only after the zero case is complete is the test applied through slack three. All augmentations are smaller than the hypothetical counterexample. The three positive leaf classifications are proved in increasing order of slack. The repair at deficit two uses only the already settled slack-one classification.
* **Deletions.** The counts for one and two points use the union of their incident edge sets. An incompatible pair costs at most one unit of transversal number. A point unavailable in the remainder after the basic leaf removal costs zero there. The discarded links used to make pieces critical are counted in addition to the edges through the deleted points. Isolates are charged eight units. In a two-contact replacement, the local optimum increases by exactly one if both incompatible contacts are prescribed. Considering the same optimization after deleting any exterior edge preserves criticality of those edges.
* **Sparsity.** A new edge on unavailable points can violate sparsity even when no forbidden configuration is created. The proof separates this case before invoking minimality. The tight-set argument uses all four deletions. At a two-point cut its inside after deletion has deficit three, so its slack is one modulo three.
* **Finite lists.** A slack-two piece with a marked incompatible pair need not contain a leaf. The additional list $Z$ accounts for it. The initial list omitted the repeated contact allowed when the two links start at different points. The corrected version includes 32 extra records, giving 128 more 34-point cases and 16,740,336 additional choices of three pairs. The three-ten test treats multiple contacts as freely compatible with a single prescription. This follows from the nonadjacent pair test. When it overestimates free degree on a special point it keeps additional cases. The four-colour test allows all nonempty incident sets of at most three colours per vertex, including the case of five vertices with three colours each.
* **Final count.** Removing a cubic point in the hypothetical counterexample leaves slack at most three. Connected remainders with a leaf are checked by attachment. A disconnected remainder has a terminal triple giving the obstruction to adjacent cubic points. Ouahchi’s inequality applies to this linear connected system avoiding the five triples in the proof.

## General theorem

The [extension](GENERAL.md) changes the domain and adds a sharp component term. It leaves the numerical conclusion for real sets unchanged. No independent review or Lean verification.

* **Where sparsity is used.** The induction for degree and leaf structure can omit branches in which a new edge would only violate sparsity. The eight edges of the all-forbidden four-colour case require a separate incidence check before using the two-point separation argument. The general proof first obtains sparsity for proper subfamilies missing at least two edges of a hypothetical cubic counterexample. Only then does it use sparse I11 for the remainders after deleting a claw or covering a small set.
* **Cuts and claw cases.** All cuts count points on the two edge supports. In a three-point cut in the cubic system, each side has local degree constant on the shared points by the degree sum. The split after claw deletion allows a single triple as one side. The check on fifteen points keeps this case and every permissible distribution of contact multiplicities. An additional direct run without quotienting the 86 labelled lists gave 44,052 extensions with transversal number six and 4,752 with five.
* **Shortest cycle.** The two-link cuts are excluded again for each system in the deletion argument. The remaining slack does not grow. The exterior path check uses incidence graph distances, including a separate choice at length five in the hypergraph.
* **Equality and high degree.** The final minimality argument includes failures of the two-point prescription at equality. It invokes the critical result after the cubic case has been excluded. The two-edge augmentation in the remaining degree-four split uses fewer edges than the system under consideration.

## Degree-three and unrestricted steps

The [degree-three induction](FORTY-TWO.md) is for connected critical systems of maximum degree three with a noncubic point. Its finite prescription test propagates guarantees for arbitrary marked contacts, including the repeated leaf in the split-centre join. The last enumeration checks the two possible join levels on 27 points. It is not a size cutoff for the original problem.

The [transfer](TRANSFER.md) works in class Q of Open Problems Lab. Its leaf replacement has changes $(7,6,3)$ in the point, edge and transversal counts and increases the weight by four. This is why a two-contact piece with weight eleven has to be a ten in the proof with two pieces. In the three-piece case where the edge count can tie, the comparison uses fewer high points. The joint deletion uses an inclusion-maximal set of pairwise nonadjacent high points. Its total cost is bounded from above before equality is deduced. The reduction at the last step uses the degree-three classification specifically at deficit two and slack at most three. The upstream certificate for $Q_8$ was checked by matching all 729 middle choices and evaluating the integer identities coefficient by coefficient.

The [simultaneous bound](CENTRES.md) uses the earlier transfer estimate at zero slack only. At a high point the new weight forces the two pieces to have weights eleven and eight. The replacement by one edge need not preserve linearity. Only criticality, connectivity and the incidences are used after that change. To avoid spending a slot twice, the proof fixes the witnesses for the redundant edges before assigning the three pairs of any centre. The sharper contact bound uses criticality in the other component after deleting that centre. The new argument requires no further computer classification.

## Reproduction

Run from the repository root with standard Python 3.12 or later and assertions enabled.

```sh
python3 results/erdos-757-sidon-subsets/check_local.py
python3 results/erdos-757-sidon-subsets/check_leaf.py
python3 results/erdos-757-sidon-subsets/check_thirty_three.py
python3 results/erdos-757-sidon-subsets/check_general.py
python3 results/erdos-757-sidon-subsets/check_prescriptions.py
python3 results/erdos-757-sidon-subsets/check_forty_two.py
python3 results/erdos-757-sidon-subsets/check_transfer.py
```

| Check | Output and role |
| --- | --- |
| [Ten-point systems](check_local.py) | 372 admissible completions with disjoint outer edges, 318 with intersecting outer edges. Two types at equality with 32 and 33 minimum covers. |
| [Two or three spokes on tens](check_leaf.py) | 85 and 83 two-spoke extensions, 104 and 98 three-spoke extensions. None passes the corresponding obstruction test. |
| [Four colours](check_leaf.py) | 30 records forcing a tight set and 96 forcing excess boundary. |
| [Three tens](check_thirty_three.py) | All 74,838 label patterns fail a necessary condition. |
| [Two spokes and common incompatible points](check_thirty_three.py) | 68,743 choices with no additional unavailable noncubic point and 184 with one. All 59 common incompatibility cases satisfy the uniqueness and compatibility tests. |
| [Generated pieces](check_thirty_three.py) | 16 records each for $X,Y$ and 48 for $Z$. Only $X,Y$ are needed directly in the final extension. |
| [Final extensions](check_thirty_three.py) | 103,880,481 ways to attach three pairs over 904 generated pieces. Of these, 88 lack a minimum transversal hitting all three pairs. All fail the structural test. |
| [Claw attachments](check_general.py) | Two five-point supports in each of 32 connected cases, 225 two-leaf extensions examined, 1,116 extensions with a single triple covered by six points. |
| [Triangle-free deletion](check_general.py) | Three remaining assignments have enough incidences and none satisfies the strict matching rule. |
| [Sharpness](check_general.py) | The two order-nine examples each have 27 minimum covers. The order-thirteen example has 104. Each admits every pair. |
| [Prescriptions](check_prescriptions.py) | The closure for six ordinary points retains 55, 29 and 56 records at that size in the three types. |
| [Degree-three attachments](check_forty_two.py) | Six four-colour patterns, 721,754 and 36,960 three-link records, and 4,984 final inputs. Of the latter, 416 have four missed ordered choices each. All 1,664 choices fail the structural tests. |
| [Transfer](check_transfer.py) | 914 completions, 76 labelled lists after the two exclusions, and 864 missed choices. Every corresponding two-edge extension creates a forbidden configuration. |

Counts are labelled generation records, with symmetries retained as in the [proof](PROOF.md). The three-pair attachment program uses integer bit sets and exact minimum cover recursion. It checks a sample of witnesses before falling back on exact enumeration of the eight possible prescriptions for any remaining attachment. Sampling cannot accept an unverified attachment.

## Additional test

The 9,401 [Open Problems Lab records](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos757/tight/results/near_tight_classes.log.gz) had their cover sizes checked separately. For each reported minimum $t$, a Boolean variable per point and a positive clause per edge were combined with cardinality bounds of $t$ and $t-1$ in separate SAT calls. The former was feasible and the latter infeasible throughout. In this sample the I11 slack $3n+2m-11\tau$ has 38, 1,908 and 7,455 records at values zero, one and two respectively. The compressed file had SHA-256 `9ee89fd69e2a18b5d7832453392162145c3e4a7416edb5c637282c6f1f9d010f`. This sample plays no part in the proof.

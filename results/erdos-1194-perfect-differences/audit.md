# Audit and finite checks

## Scope

The statement concerns the **larger endpoint of a prescribed difference**. [Erdős, 1980, printed p. 100](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=12) asks how fast the ratio of that endpoint to the difference must grow. The [bound proved here](proof.md) uses one infinite set and every positive integer difference. It lowers the uniform upper exponent from three to $`2.9999`$. It leaves the optimal exponent, and a fortiori the precise growth envelopes, open.

The separate [counting argument](density.md) answers the R1 existence question in [Schulze’s exponent-gap notes, version 2.2, Section 17, Question 16](https://github.com/schulzee/erdos1194-upper-bound/blob/842f739b928382850cbef7a839b9e4196d307247/notes/exponent-gap.md#17-open-questions). This is a consequence within the same partial result.

## Mathematical checks

These were direct checks of the written argument. There has been no independent review or external refereeing. The endpoint bound has since been [proved in Lean](FORMALIZATION.md).

1. **Identifying the stages.** The high digits are small even at a marker position. The bound on the four lower tails works for signed low parts. The marker encoding includes zero, so an equality between four endpoints detects multiplicities even if fewer than four are in that block. An older marker hidden among the low digits has endpoints too small to realize a cross difference of the latest stage.
2. **Signs and carries.** After the identifier comparison one may have to move terms to compare two endpoints with the same identifier. The signs in the low parts belong to the endpoints and survive this rearrangement. Parity removes the possible carry $`\pm p`$ when four balanced digits are combined. The omitted zero residue vector is essential to the argument distinguishing two opposite signs. The odd modulus $`q`$ need not be prime.
3. **Fields.** A tag is appended before applying a linear isomorphism. Different fields never have to be identified. Zero of an input implies zero of both its ordinary projection and its tag, which explains how the prefix implication can be used across fields. The two inputs to a product have independent isomorphisms. Their shared field allows the product identity.
4. **Conditioning.** In the intermediate range the older data below the new high part contain no field output. Thus the low congruence can be used before sampling the global projections. In the wide range that assertion would fail. The proof instead fixes the older data and uses the kernel size of a surjective projection. A shared field comparison exposes the older tag image before the newer one. The good-level indicator is used before the exceptional-pair probabilities are averaged.
5. **Replacements.** Deletion is always charged to the larger level. The local count for the replacements includes all unconstrained future primary levels. The greedy step avoids only previous and future *cross differences* and short distances, with repeated row labels dealt with in final stage order. Small labels assigned to a single later replacement stage affect only a finite constant.
6. **Counting the set.** The lower bound for the counting function requires a bound on how many designated rows are actually omitted. The proof uses a separate spacing count for each type of stage. It does not infer the number of retained rows from the number of proposals.

## Reproduction

Run the [checker](check.py) in this directory with

```sh
python3 -I -O -B check.py
```

The finite model uses balanced base seven, residue modulus three and all three levels of lengths one through three. It checks the defining polynomial for the field of order $`7^4`$, uses explicit projections and isomorphisms, and enumerates all directed differences between distinct indexed endpoints. Comparing field differences directly permits at least as many matches as comparing their individual integer digits.

| Digit length | Included rows | Omitted rows | Directed differences |
| --- | ---: | ---: | ---: |
| 1 | 2 | 1 | 12 |
| 2 | 18 | 3 | 1,260 |
| 3 | 138 | 9 | 75,900 |

All directed differences within each level were distinct using the three tests. Every choice of two shared tests separated the three levels. The checker also compares the exponent margins using rational arithmetic. The finite model does not certify the asymptotic field scheduling, random estimates or infinite construction.

## Prior-resolution check

The [landing page](README.md) records the main sources. Follow-up screening on 11 December 2026 included the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1194.lean), the [November upper bound](https://github.com/schulzee/erdos1194-upper-bound/tree/842f739b928382850cbef7a839b9e4196d307247), its notes on the exponent gap, and the [related numerical investigations](https://github.com/memoatwit/erdos_1194). The [May](https://zenodo.org/records/23095132) and [October](https://zenodo.org/records/23098021) manuscripts by Sayantan Roy concern lower bounds. So do the [window count](https://doi.org/10.5281/zenodo.24717377), [local abundance](https://doi.org/10.5281/zenodo.24731914) and [reciprocal mass](https://doi.org/10.5281/zenodo.24752777) records from December. No claim here relies on the correctness of those manuscripts.

The checks of both permanent branches and the tracker found finite cyclic extension questions, a Sidon-set spacing problem and a limsup question for the counting function. They have different assertions. The second search for the subcubic exponent and the R1 class used the named authors, the problem number, perfect difference bases, representation tops, uniform endpoints and the exponent gap. That search missed [Henriksson’s 8 December draft](https://zenodo.org/records/24988481/files/Erdos-1194-power-saving.pdf#page=1), which claims a stronger endpoint bound with exponent 2.997. See the correction on the result page. The searches are bounded and cannot certify priority.

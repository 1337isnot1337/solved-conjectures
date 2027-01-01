# Proof and verification record for the restricted cases at orders 33 and 34

The [statement](README.md) concerns minimum proper colourings at the two orders, with a specified singleton except where explicitly chosen. This is a computer-assisted partial result. It leaves open the possibility that an unrestricted colouring has no winning partition. No independent human review or priority claim is implied.

The [rooted hexagon supplement](root-hexagons.md#reproduction-and-sources) has a separate kernel replay and independent cycle checks of both examples. It does not change the inputs to the 310-triple result.

## Earlier work

The target is [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed as #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). Starting points were [@aadrianvv on large orders](https://github.com/1337isnot1337/solved-conjectures/pull/245), the [subdivision method](../subdivision/subdivision.md) and [Cinna Davis’s order-39 result](https://github.com/1337isnot1337/solved-conjectures/commit/a3d9a7d34a3ed34090223c9eeb43b651f25488ae). The checker adapts [the order-39 calculation](../order-39/audit.md), including its changes of basis and weighted sums of constraints.

We use Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37), including work credited there to @joint_wild. Specific inputs are the [blocker catalogue](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/blocker-catalog.md), the [parity obstruction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/exterior-nine.md) and the use of [rooted support after redrawing Steiner colours at orders 51 and 52](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/steiner-redraws.md). The earlier [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) at order 33 permits one failed colour. The [three-colour paths](../three-colours.md) also leave a failure. Here the estimates force **zero** failures under the stated restrictions.

Searches by the authors, wild number, one-factorizations, orders 33 and 34, Steiner redraws and alternating four-cycles supplemented the [earlier search](../subdivision/audit.md#attribution-and-search). They included both repository branches, the pinned wild-number sources and the neighbouring PRs. The 309 threshold is from [#3976](https://github.com/1337isnot1337/solved-conjectures/pull/3976). The [extension to 310](dense-pairs.md) reuses its certificate unchanged and treats the geometry of the tight graph separately. The proof cites Brouwer's tripartite criterion for context and proves the needed finite cases directly. The earlier [incidence calculation](../avoidance.md) and [sharp graph transfer](../WildExchangeSharp.lean) are reused, as are the [distinct-start estimates](../repair-density.md). Clear1nsight used OpenAI Codex to develop this extension.

## Exact arithmetic

From this directory, with Git, tar, a C++20 compiler supporting the indicated sanitizers and Python 3.10 or later, run

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 -B verify_33.py wild-number
python3 -B check_profiles.py
python3 -B tight_pairs.py
python3 -B near_pairs.py
python3 -B steiner_redraws.py
```

An existing Git checkout containing `94729409d8ef452d4998e4e6e83ae3c95839bf37` also works. [The driver](verify_33.py) extracts the pinned blocker enumerator and its decoder in temporary storage. The C++ run uses signed-overflow and bounds sanitizers. The remaining programs use the standard library and the repository's [projection formulas](../subdivision/levels.py). The SHA-256 of [bounds.json.gz](bounds.json.gz) is `7925cc44e457032cfd4f0d19f9d229dc65b7baecabf9192836fee96699e9cf4a`. This compressed JSON holds integer multipliers and rows, with scale $`10^{15}`$.

* The [frame proof](frames.md) and [subdivisions](bands.md) justify the rows. The driver checked 6,428 leaves, 508 identities, 11,826 inequalities, 264 matrices and 176 rooted types. [The exact expansion](receipt.py) gave the lower bounds 321.3326 and 365.5553 after rounding down and a winning multiplier at most 137281. The numerical search for weights used Clarabel. Its approximate termination status plays no part in the proof.
* The cycle walk was also compared locally against the [two-colour transfers](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py) and [shared subdivision evaluator](../subdivision/pairs.py) applied to 33 points. The frequencies agreed for all 176 types and ordinary set sizes divisible by three, as did the two extrema separated by the root-square indicator.
* The [subdivision check](check_profiles.py) derives both parity tables and checks 128 four-part and 32,768 five-part labelled patterns. They give 22 and 527 profiles. The [component check](tight_pairs.py) found 4, 24 and 96 possibilities on six, ten and fourteen points with the first two matchings fixed. The [Bose example](steiner_redraws.py) checks a ten-colour redraw with 336 distinct triples. The [new check](near_pairs.py) recomputes the seven cut sizes, six cutoffs for each neighbourhood size, rounding of the two counts, and a 310-triple example with one tight pair. It compares the matching table with the entries used by Lean. For each of two starts it verifies that all 495 single exchanges fail and that the two named exchanges win in either order. The geometric proof checks small scalar inequalities in Lean without enumerating factorizations.

## Lean scope

From the repository's `lean/` directory use its pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
lake env bash ../research/wild-number-complete-graphs/verify_support.sh
```

[The script](../verify_support.sh) builds the 95 modules in a fresh temporary directory with warnings as errors. It checks 23 explicit statements, inspects the axioms of 464 public theorems and lemmas, and replays the modules with `leanchecker`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

* Chris R introduced the [factorization definition](../WildFourDefs.lean) in [#2961](https://github.com/1337isnot1337/solved-conjectures/pull/2961) and the [root definitions](../WildRootDefs.lean) in [#3128](https://github.com/1337isnot1337/solved-conjectures/pull/3128). Searches for wild number, rooted triples, Steiner triples, alternating squares, matching collisions and intersection moments found the existing [root identities](../WildRootBasic.lean), [collision count](../WildFiveCollision.lean) and finite-set lemmas in Mathlib. The argument retains the matching labels and the distinguished deleted vertex. It uses the existing collision count by exposing `pairs` and `pairs_count`.
* Lean proves the [label counts](../WildSupport.lean), [square identities and choice of root](../WildSupportSquares.lean), [overlap counts](../WildSupportMoments.lean), [incidence bound](../WildSupportDegree.lean), [four flag counts](../WildSupportFlags.lean), [Steiner characterization](../WildSupportSteiner.lean) and [partition count](../WildSupportCount.lean). The [earlier ten-set argument](../WildTightFinish.lean) now applies to whole cliques. The [new bounds](../WildNearBound.lean) of 358 tight pairs and 3526 squares hold for every factorization. The [redraw proofs](steiner-redraws.md#choosing-the-colours) use ordinary square counts. These facts do not assume a certificate.
* [WildNearApply](../WildNearApply.lean), [WildSupportApply](../WildSupportApply.lean) and [WildSupportRedraw](../WildSupportRedraw.lean) derive the numerical consequences from `Estimate`, which states the two inequalities on the actual counts. The sharp graph conclusion and the two-exchange statement follow from positive winning count. The frame argument, correspondence with the expanded rows, arithmetic certificate and conversion of ordinary squares to Pasches are outside Lean.
* For the [310-triple example](dense-pairs.md#an-example-at-310), [WildNearPalette](../WildNearPalette.lean) follows the table construction in [WildExchangeExample](../WildExchangeExample.lean). [WildNearLabels](../WildNearLabels.lean) proves the exact support size and multiplicities. [WildNearWitness](../WildNearWitness.lean) proves the two graph values and two explicit instances of exchange distance two. These use the [cut test](../WildExchangeCuts.lean) and [obstruction by isolated triples](../WildRepairWitness.lean) without assuming `Estimate`.

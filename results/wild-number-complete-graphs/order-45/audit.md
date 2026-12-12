# Order-45 proof record

**Scope, 12 December 2026 UTC.** The [theorem](README.md) gives wild number 30 at orders 45 and 46 and a uniform bound on the proportion of successful triple partitions at 45. Any root can be used at 46. It is a partial result under [issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155). The full target is [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).

## Attribution and search

The repository's [large-order proof](https://github.com/1337isnot1337/solved-conjectures/pull/245) is due to @aadrianvv. See also the [later account of external results](https://github.com/1337isnot1337/solved-conjectures/pull/1102). The starting points here include Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37), with additional contributions credited there to `joint_wild`. In particular we use the rooted-triple counts, the [six-set incidence argument](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts), the enumeration of [alternating cycle types](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/cut_transfer.py) and [cyclic binary strings](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py). The previous results on three equal teams impose restrictions on the colouring. The general one-extra bound permits 31 edges at these orders.

The new estimate couples seven successive distinguished sets. It uses indicator and multiplicity functions on the same frame, the three-way joint distribution when one triple is removed, and the Gram differences for the failed children. The projection on subset functions is proved in the [argument](subdivision.md). All multipliers are given. This yields the bound for arbitrary minimum proper colourings.

The search used the source number `2610.22142`, the author names, `wild number`, `minimum proper colouring`, `colour-connecting` and spelling variants together with the individual orders, matchings and one-factorizations. Both catalogue branches, issue 155, open and closed GitHub issues, submissions and the pinned project were checked for the exact statement. Further sources checked included the authors' public material, arXiv, DataCite including Zenodo and figshare records, Semantic Scholar, the Omega tracker, Principia Math, Lee Marshall's releases and results, the formal-conjectures repository, Mathlib, personal proof repositories, Open Math Agents, Hexagon, Palomar and AFTD. The OpenAlex citation request returned HTTP 429 and the latest Hexagon request returned HTTP 500. Neither failure was treated as a negative search result. The original arXiv PDF and the pinned upstream head were unchanged on the December 12 refresh.

* [Omega issue 20098](https://github.com/the-omega-institute/trureturing/issues/20098) concerns the gap for the greedy algorithm, a different question.
* [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-28-op-306-2/) gives large-order results. [Jan Woldstad](https://github.com/JanWoldstad/works/tree/68f1478d9fcf/proofs/wild-number-13-14) and [ariavitt](https://github.com/ariavitt/wild-number-complete-graphs/tree/f15b53a62f81) treat smaller orders.
* [arian-yn](https://github.com/arian-yn/wild-numbers-kn/tree/21b5aeb49c46) gives a universal upper bound one above the conjectured value and exact results at 13 and 14.

This bounded search included orders 39, 45 and 46 and the statement for every order from 41 onward. It found no earlier result covering every colouring at 45 or 46. It cannot exclude unindexed work.

## Reproduction

With Python 3.12 or newer, Git and tar, from a fresh directory containing this package run

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 verify_45.py wild-number
```

The [driver](verify_45.py) extracts the upstream Git object `94729409d8ef452d4998e4e6e83ae3c95839bf37` into a temporary directory. The [certificate calculation](levels.py) reassembles the [multipliers and square vectors](prices24.json.gz) and the [pair calculation](pairs.py) evaluates the resulting form. The SHA-256 of the compressed file is `443b6174354137cbbdd5620d138e0e805a7efe6bb5c761fede58a970f51a4d0e`. Numerical optimization with Clarabel was used to find coefficients. Reproduction uses integer and rational arithmetic and needs no numerical solver.

The standalone replay on homelab gave

```text
51 identities, 1632 inequalities, 135 Gram matrices
Coefficient of success = 3592752611789977/20000000000000, residual cost <= 14254137 in units of 10^-12
Checked 792 rooted cycle types.
Root square False: (3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2), cost <= 446228923469
Root square True: (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3), cost <= 622196208789
Checked 661 counts. Minimum at m=920
474188534913 - 464906374533 = 9282160380 in units of 10^-12
```

For a separate internal cross-check I generated all partitions of 23 into parts of size at least two with one distinguished part. I assigned a bit to every edge of each alternating cycle, recording both side sizes and their intersection by counting at each ordinary vertex the two incident bits and their product. The closing vertex in the distinguished cycle was omitted. Each type gave $2^{46}$ bit assignments. Weighting the 1,876 relevant size and intersection entries gave exactly the verifier's integer contribution for every one of the 792 types.

This computer-assisted proof by the repository research agent has no independent mathematical review under [the owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No Lean verification was performed.

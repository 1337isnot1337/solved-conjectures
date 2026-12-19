# Subdivision proof record

**Scope, 12 December 2026 UTC.** The [theorem](README.md) gives wild numbers 13, 17, 21 and 30 at the pairs of orders 19–20, 25–26, 31–32 and 45–46 respectively. The uniform lower bounds on the proportion of successful partitions concern the odd orders. At even orders the root is arbitrary. It is a partial result under [issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155). The full target is [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).

## Attribution and search

The repository's [large-order proof](https://github.com/1337isnot1337/solved-conjectures/pull/245) is due to @aadrianvv. See also the [later account of external results](https://github.com/1337isnot1337/solved-conjectures/pull/1102). The starting points here include Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37), with additional contributions credited there to `joint_wild`. In particular we use the rooted-triple counts, the [six-set incidence argument](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts), the enumeration of [alternating cycle types](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/cut_transfer.py) and [cyclic binary strings](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py). The previous results on [halves of ten](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k20/invariant-halves), [five teams](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k25/five-teams), [four teams](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k32/four-teams) and three equal teams impose restrictions on the colouring. The [general one-extra bound](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/one-extra) allows another edge.

The new estimate couples four, five or seven successive distinguished sets. It uses indicator and multiplicity functions on the same frame, the three-way joint distribution when one triple is removed, and the Gram differences for the failed children. The projection on subset functions is proved in the [argument](subdivision.md). All multipliers are given. This yields the bound for arbitrary minimum proper colourings.

The search used the source number `2610.22142`, the author names, `wild number`, `minimum proper colouring`, `colour-connecting` and spelling variants together with the individual orders, matchings and one-factorizations. Both catalogue branches, issue 155, open and closed GitHub issues, submissions and the pinned project were checked for the exact statement. Further sources checked included the authors' public material, arXiv, DataCite including Zenodo and figshare records, Semantic Scholar, the Omega tracker, Principia Math, Lee Marshall's releases and results, the formal-conjectures repository, Mathlib, personal proof repositories, Open Math Agents, Hexagon, Palomar and AFTD. The OpenAlex citation request returned HTTP 429 and the latest Hexagon request returned HTTP 500. Neither failure was treated as a negative search result. The original arXiv PDF and the pinned upstream head were unchanged on the December 12 refresh.

* [Omega issue 20098](https://github.com/the-omega-institute/trureturing/issues/20098) concerns the gap for the greedy algorithm, a different question.
* [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-28-op-306-2/) gives large-order results. [Jan Woldstad](https://github.com/JanWoldstad/works/tree/68f1478d9fcf/proofs/wild-number-13-14) and [ariavitt](https://github.com/ariavitt/wild-number-complete-graphs/tree/f15b53a62f81) treat smaller orders.
* [arian-yn](https://github.com/arian-yn/wild-numbers-kn/tree/21b5aeb49c46) gives a universal upper bound one above the conjectured value and exact results at 13 and 14.

This bounded search included both orders in each pair, the matching problem with a prescribed root and the statement for every order from 41 onward. It found no earlier result covering every colouring at any of these eight orders. It cannot exclude unindexed work.

## Reproduction

With Python 3.12 or newer, Git and tar, from a fresh directory containing this package run

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 verify.py wild-number
```

The [driver](verify.py) extracts the upstream Git object `94729409d8ef452d4998e4e6e83ae3c95839bf37` into a temporary directory. The [certificate calculation](levels.py) reassembles the multipliers and square vectors and the [pair calculation](pairs.py) evaluates the resulting form. Numerical optimization with Clarabel was used to find coefficients. Reproduction uses integer and rational arithmetic and needs no numerical solver.

## Certificates

Each row links the compressed integer data. The final column is the exact coefficient of the success probability.

| Order | Identities | Inequalities | Gram matrices | Cycle types | Coefficient |
| --- | --- | --- | --- | --- | --- |
| [19](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/subdivision/prices19.json.gz) | 30 | 1,097 | 64 | 22 | 1791358808577259/50000000000000 |
| [25](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/subdivision/prices25.json.gz) | 45 | 2,125 | 92 | 56 | 1008941351940699/50000000000000 |
| [31](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/subdivision/prices31.json.gz) | 45 | 2,125 | 92 | 135 | 610530330476947/50000000000000 |
| [45](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/subdivision/prices45.json.gz) | 51 | 1,632 | 135 | 792 | 3592752611789977/20000000000000 |

All costs here are rounded up in units of $10^{-12}$. The first three numeric columns bound the two cycle-type maxima before the residual allowance, and the allowance itself. The last column gives the minimum difference after rounding both bounds outwards.

| Order | No root square | Root square | Residual | Minimum difference |
| --- | --- | --- | --- | --- |
| 19 | 805,221,249,491 | 922,868,308,209 | 33,766,070 | 18,274,396,203 |
| 25 | 653,955,075,332 | 827,868,120,589 | 103,120,027 | 54,016,337,024 |
| 31 | 361,951,166,963 | 541,578,113,670 | 5,160,613,953 | 94,657,334,527 |
| 45 | 446,228,923,469 | 622,196,208,789 | 14,254,137 | 9,282,160,380 |

The standalone replay on homelab checked 1,288 counts across these four orders. For a separate internal cross-check I generated the partitions of $(n+1)/2$ into parts of size at least two with one distinguished part. I assigned a bit to every edge of each alternating cycle, recording both side sizes and their intersection by counting at each ordinary vertex the two incident bits and their product. The closing vertex in the distinguished cycle was omitted. Each type gave $2^{n+1}$ bit assignments. Weighting the relevant size and intersection entries gave exactly the verifier's integer contribution for every one of the 1,005 types.

This computer-assisted proof by the repository research agent has no independent mathematical review under [the owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No Lean verification was performed.

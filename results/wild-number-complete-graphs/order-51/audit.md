# Source and verification record for orders 51 and 52

**Scope, 12 December 2026 UTC.** The [theorem](README.md) proves the sharp value 34 for every minimum proper edge colouring at orders 51 and 52. It is a partial result under [issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155). The [source, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) asks for every order from three onward. With the previous results for orders 47 through 50 and all orders from 53 on, this proves the formula at every order from 47. The smaller orders are outside this theorem.

## Attribution and novelty check

The original catalogue proof for $`n\ge155`$ is [@aadrianvv's contribution](https://github.com/1337isnot1337/solved-conjectures/pull/245). The [merged external-results note](https://github.com/1337isnot1337/solved-conjectures/pull/1102) records later advances. Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and the [pinned wild-number repository](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37) are the principal antecedents. The latter already proves order 51 through [1,050 distinct rooted triples](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/grouped-socket-regions.md) and at [1,275](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/maximal-root.md) and [1,274](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-root-square.md). It also treats special factorization classes and proves a [mixed-cycle condition](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/mixed-cycles.md). These include important special cases in the interval tested here.

The frame inequalities, blocking census, forest sieve, marked components, matching profile estimates, cycle transfer, conditional cell bounds and their implementations come from that project, including work credited there to `joint_wild`. The new calculation combines these bounds, retains the overlap credit, and supplies new price vectors on narrower intervals and a checked cover without the earlier restrictions. The [estimate for the number of winning partitions](../surviving-subdivisions.md) strengthens a positive answer into a quantitative bound for the covered interval.

The search used the source number `2610.22142`, the author names, `wild number`, `minimum proper colouring`, `colour-connecting` and spelling variants together with the individual orders, matchings and one-factorizations. Both catalogue branches, issue 155, open and closed GitHub issues, submissions and the pinned project were checked for the exact statement. Further sources checked included the authors' public material, arXiv, DataCite including Zenodo and figshare records, Semantic Scholar, the Omega tracker, Principia Math, Lee Marshall's releases and results, the formal-conjectures repository, Mathlib, personal proof repositories, Open Math Agents, Hexagon, Palomar and AFTD. The OpenAlex citation request returned HTTP 429. The original arXiv PDF and the pinned upstream head were unchanged on the December 12 refresh.

* [Omega issue 20098](https://github.com/the-omega-institute/trureturing/issues/20098) concerns the gap for the greedy algorithm, a different question.
* [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-28-op-306-2/) gives large-order results. [Jan Woldstad](https://github.com/JanWoldstad/works/tree/68f1478d9fcf/proofs/wild-number-13-14) and [ariavitt](https://github.com/ariavitt/wild-number-complete-graphs/tree/f15b53a62f81) treat smaller orders.
* [arian-yn](https://github.com/arian-yn/wild-numbers-kn/tree/21b5aeb49c46) gives a universal upper bound one above the conjectured value and exact results at 13 and 14.

This bounded search found no earlier result covering all colourings at 51 or at 52. It cannot exclude unindexed work.

## Replay and review

The [checker](verify_51.py) extracts the cited Git object and executes its counting routines as a dependency. The [proof](README.md) identifies each numerical input and its role. The finite blocking census and the results at smaller rooted-triple counts are used as published lemmas. They are outside this replay.

The discovery pass used an optimizer to propose new dual prices. The verification uses exact rational price tests and outward rounding. A clean archive replay used Python 3.14 and a C++20 build with the undefined-behaviour sanitizer. It checked all 187 rows in the 12 intervals and the entire integer cover from 1,051 to 1,275. The minimum difference between the two bounds was 1,909,240 units of $10^{-12}$. See the [replay command](README.md#reproduction-and-limits).

The replay read each interval's price data separately. All three combined inputs matched the previously committed digests. Replaying those intervals through the checker gave exactly the recorded bounds. Omitting the first, middle or last rectangle in separate negative checks caused the cover test to report the missing interval each time.

The SHA-256 digests of the three verification inputs are

```text
18d202173c45e86c7342e9048499029af0ccb2eb4f92b27f938497ed2050a835  boxes.txt
9497b8d848a4f94ab68b820e5cd798b937ec2e5f379a82ac9c7957fc1b260d91  planes.json.gz
793beaf7d09350c9c9c231029722a6e278276a0947e87860d7311c96c3ac9ea0  verify_51.py
```

This is a computer-assisted argument by the repository's research agent. It has received no independent mathematical review or Lean verification. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) is in effect for this publication.

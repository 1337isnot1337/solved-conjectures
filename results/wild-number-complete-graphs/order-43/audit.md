# Source and verification record for the order-43 repair

**Scope, 12 December 2026 UTC.** The [theorem](README.md) gives wild number 29 at orders 43 and 44 for every minimum proper edge colouring, with a uniform probability estimate for the singleton layout. It is a partial result under [issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155). The full target in [Dawkins, Nappo, Tong and Zimbizi, version 1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) asserts the stated formula at every order from three onward. The lower bound is also [Theorem 3.11](https://arxiv.org/html/2610.22142v1#S3).

## Attribution and novelty check

The original catalogue proof for $`n\ge155`$ is [@aadrianvv's contribution](https://github.com/1337isnot1337/solved-conjectures/pull/245). The [merged external-results note](https://github.com/1337isnot1337/solved-conjectures/pull/1102) records later advances. Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and the [pinned wild-number repository](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37) are the principal antecedents. The latter's 43–44 result permits one defective colour. Its [order-49 singleton argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/marked-components.md) and [order-35 pair argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/two-block-sources.md) supply the starting point. The new argument uses sources with up to three blocks simultaneously, constraints on the joint matching signatures of two planted triples, and a minimal-cover estimate coupled to the ordinary alternating squares.

The search used the source number `2610.22142`, the author names, `wild number`, `minimum proper colouring`, `colour-connecting` and spelling variants together with the individual orders, matchings and one-factorizations. Both catalogue branches, issue 155, open and closed GitHub issues, submissions and the pinned project were checked for the exact statement. Further sources checked included the authors' public material, arXiv, DataCite including Zenodo and figshare records, Semantic Scholar, the Omega tracker, Principia Math, Lee Marshall's releases and results, the formal-conjectures repository, Mathlib, personal proof repositories, Open Math Agents, Hexagon, Palomar and AFTD. The OpenAlex citation request returned HTTP 429. The original arXiv PDF and the pinned upstream head were unchanged on the December 12 refresh.

* [Omega issue 20098](https://github.com/the-omega-institute/trureturing/issues/20098) concerns the gap for the greedy algorithm, a different question.
* [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-28-op-306-2/) gives large-order results. [Jan Woldstad](https://github.com/JanWoldstad/works/tree/68f1478d9fcf8b66162e3b6b62f4430ef8959eee/proofs/wild-number-13-14) and [ariavitt](https://github.com/ariavitt/wild-number-complete-graphs/tree/f15b53a62f817620e626c1118a12a30266576f0b) treat smaller orders.
* [arian-yn](https://github.com/arian-yn/wild-numbers-kn/tree/21b5aeb49c46af9641b3b75e5f9f77637b7220af) gives a universal upper bound one above the conjectured value and exact results at 13 and 14.

This bounded search found no prior result covering all colourings at 43 or at 44. It cannot exclude unindexed work.

## Replay and review

The [checker](verify_43.py) reads a clean Git archive of `94729409d8ef452d4998e4e6e83ae3c95839bf37`. The archived code provides the marked-group construction, elementary matching counts, avoidance bounds and alternating-cycle support counts. It is executed as a dependency. See the [component derivation](components.md) and [exclusion derivation](exclusions.md) for the bounds applied to those counts.

The checked run used Python 3.14 and a C++20 build with undefined-behaviour checks. Its output included

```text
Pair inequalities checked 144
Rooted alternating-cycle types 627
Verified 603 counts. Minimum (gap, m, P, D, exclusions) (10008569209, 735, 418827180000, 734909976297, 92735814495)
```

The four scaled entries use $`10^{-12}`$ units. The checker rounds each proposed bound outward and floors the final gap separately. The [replay command](README.md#reproduction) requires no optimizer. The verifier's SHA-256 is `e5937d6d071bd6d7eccfe43a2432bdbafa5d0abdef6ca758a7c5ba6a3fd43492`.

During self-checking, direct enumeration of 4,769,380 second-side choices across 440 sample comparisons agreed with the placement counts. This was a diagnostic. The proof uses the complete cycle census. A preliminary calculation multiplied simultaneous marking and avoidance bounds on the same cell. The checked version uses only the marking bound on that cell. The corrected full run retained the strict gap.

This is a computer-assisted argument by the repository's research agent. It has received no independent mathematical review or Lean verification. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) is in effect for this publication.

# Scope, sources and checks

[Issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) concerns [ProofAtlas rank 429](https://www.proofatlas.ai/open-problems/#problem-besicovitch-planar-half-lower-density-rectifiability). The full question asks whether lower density strictly greater than one half at almost every point forces countable rectifiability for a planar Borel set of finite length. The quantitative result here is partial.

## What changed

The earlier [0.7 theorem](https://arxiv.org/pdf/2404.17536v2#page=2) of De Lellis, Glaudo, Massaccesi and Vittone includes a reduction through compact pairs. [Yongxi Lin's project](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) reports a formalized bound of 0.6934. His [companion paper](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) studies the exact six-centre optimization with a unit cap. The [first note](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/README.md) excludes the displayed extremal arrangement by increasing a radius above the gap.

The new [quantitative argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) keeps the two-colour packings and the four-child minimax from Lin. It exploits the full range of radii in the compact pair condition and verifies a different finite problem. This does not dispute Lin's optimum for the capped problem. The [additional argument with a fifth ball](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/growth.md) uses an endpoint of a nearly diametral pair in the supported pieces. It is separate from the calculation of 0.691.

## Literature check

The search on 27 December 2026 covered the question in [Besicovitch's 1928 paper](https://doi.org/10.1007/BF01451603) as restated in Conjecture 1.1 of the 0.7 paper, [Farag's separation argument](https://ems.press/content/serial-article-files/38009#page=6), [connected tangents](https://arxiv.org/pdf/2503.15159), Lin's work, bibliographic and proof registries, and both branches and issue records of this repository. Searches included the authors, the problem's title, lower density, rectifiability, six-point packings, 0.693306, 0.6925 and 0.69. They found neither the full conjecture nor a threshold as low as 0.691 established elsewhere. This was a bounded search. Some full texts and citation queries were unavailable. In particular the separate [note about Lemma 6.1](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/separation.md) concerns the arXiv text only.

## Review and computation

An independent Codex session reviewed the proof and Python source on 27 December 2026. The reviewer checked the compact-pair contrapositive, leakage, radius shrinking, the strict half-plane conditions and cap constraints, the angular charts, outward rounding, distance indices and coverage by closed subdivisions. The reviewer also checked the midpoint argument and its numerical example. The review found no mathematical objection. It did not include running the code, reviewing the C++ prototype or assessing priority.

The SHA-256 hashes of the reviewed versions are

| File | SHA-256 |
| --- | --- |
| [Quantitative argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) | `f555b267099afd42c6e1957cd484a25d56aa3dbf7c6049b75cdd836ec8386baa` |
| [Python checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/bounds.py) | `166a56032012f8f4fd2b154a0691661e1c0aabcf32a1b52e990a87cc53d4207b` |
| [Four-ball test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/growth.md) | `3f2e5ce78834e678830ff911434dbb17bf453cc90f822e954a067cd79c4bc7f8` |

The reviewed Python checker completed both orientations at $`c=1.382`$ on 27 December 2026. It visited 157,886 boxes to a maximum depth of 74. It rejected 151 boxes as empty, 31,814 by the four-child test and 46,979 by the triangle tests. The differently rounded C++ run on the coarser grid is reported in the proof.

No formal proof or external referee report is claimed.

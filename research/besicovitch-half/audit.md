# Scope, sources and checks

[Issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) concerns [ProofAtlas rank 429](https://www.proofatlas.ai/open-problems/#problem-besicovitch-planar-half-lower-density-rectifiability). The full question asks whether lower density strictly greater than one half at almost every point forces countable rectifiability for a planar Borel set of finite length. The quantitative result here is partial.

## What changed

The earlier [0.7 theorem](https://arxiv.org/pdf/2404.17536v2#page=2) of De Lellis, Glaudo, Massaccesi and Vittone includes a reduction through compact pairs. [Yongxi Lin's project](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) reports a formalized bound of 0.6934. His [companion paper](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) studies the exact six-centre optimization with a unit cap.

The [first note](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/README.md) excludes the displayed extremal arrangement by increasing a radius above the gap. The [0.691 version](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md) uses this idea with the two-colour packings and four-child minimax from Lin. The [0.69 argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) also restricts the portion of the support accessible to a ball. This changes the diameter estimate in a second packing. Neither argument assumes or disputes Lin's optimum for the capped problem.

The [additional argument with a fifth ball](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/growth.md) uses an endpoint of a nearly diametral pair in the supported pieces. It is separate from the calculation of 0.69.

## Literature check

The search on 27 December 2026 covered the question in [Besicovitch's 1928 paper](https://doi.org/10.1007/BF01451603) as restated in Conjecture 1.1 of the 0.7 paper, [Farag's separation argument](https://ems.press/content/serial-article-files/38009#page=6), [connected tangents](https://arxiv.org/pdf/2503.15159), Lin's work, bibliographic and proof registries, and both branches and issue records of this repository. The scope and access limits are recorded with the [0.691 audit](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md). Searches included 0.69, 0.693306 and the paper's one-stable optimization. They found neither the full conjecture nor a threshold as low as 0.69 established elsewhere. This was a bounded search.

## Review and computation

The [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md) gives the hashes and scope of an independent Codex review of the baseline proof and checker on 27 December 2026. The same reviewer then examined the new support argument, the corresponding changes to the integer checker and the inherited inequalities at the lower constant. The reviewer found no objection to the additional subsequence, the use of the two packing tests, the directions of the interval bounds or the midpoint estimates. The reviewer did not run the code, review the C++ prototype or assess priority.

The SHA-256 of the [reviewed Python version](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/bounds.py) is `d7d6443f702a17618569bf0bc0cd698f8e0792b6071fd5616e14fb13e8f53452`. The additional argument before integration into the proof had SHA-256 `5498f6e33b1016947bc2d246518269c20b8d42719e674e33214603edfde469d8`.

The reviewed Python checker exhausted both orientations in 37,114 boxes to a maximum depth of 44. It discarded 183 empty boxes and ruled out 5,959 boxes by the four-child test, 10,016 by the triangle tests and 2,400 by restricting the supported pieces.

The [four-point note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/cycle.md) concerns the model problem on page 4 of the 0.7 paper. Its SHA-256 is `6003b23358e24633a77d925e6fb7a495ff0d75c8859be74d6cd6bcf5239605b6`. The independent reader separately checked both packings, the coarse bounds, the cubic, equality and the compactness argument. This covers four points or a qualifying four-cycle through the origin in a larger configuration. A proof for arbitrary one-stable sets would require more. No formal proof or external referee report is claimed.

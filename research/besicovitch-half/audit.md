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

## Further geometric arguments

Other Codex readers checked the following drafts on 27 December 2026. The review covered the arguments as written. It included no independent literature search or formal proof.

* The reader of the triod argument checked the balancing, triangle estimate and mass comparison and suggested subtracting the last part of the arc from a prefix mass bound in the separate endpoint argument. The same reader checked the resulting endpoint proof at $`c>8/7`$.
* A different reader checked the inversion and length estimates for arc interiors, then the component argument assuming the two cited geometric results and Alberti and Ottolini's Proposition 3.4. The conclusion about singleton components concerns their cardinality only.
* The one-stable reviews covered the local two-packing argument near the trapezoid, the additional distinguished point and five-point reduction, the six-point geometric estimate and the infinite induced cycle argument. The last result uses a larger edge threshold than the one in the original witness condition.

The reviewed files have the following SHA-256 digests.

```text
1427543fe034fe01994459c1a341e1084ac2710a77ce25a34dc63eaae0bf49af  cloud.md
b15d2f79c58ac0f48968f0285eb524b0d5801d984e6a2ebbd446e20f38e04175  hole.md
2bee2ca5d0ed7de5354076801ada43c7e49c3757d65d39a1d78743f65363d11b  prism.md
efdaf60b94ce80b00d6e07ec2d72f68e86dec1e3c17baea62206fa0457ffcb2a  quad-plus.md
46d6e4d0ee8cef01daf9705222b2b12e521d9d071076a47c10d15f4b25af58ae  components.md
4988ba138951042d5308232d773f54f53d7723b2799c83617b538fcf93fe3a8a  line.md
4515de705a18e831bd642f5ec319ab2c567d3b5f419e1995033d41b6f31530b3  triod.md
27584173decc97d95ee6ab47537180eaf4304acd928715e20db0b3b8bffa8831  end8.md
```

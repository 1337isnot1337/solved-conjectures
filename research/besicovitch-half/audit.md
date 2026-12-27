# Scope, sources and checks

[Issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) concerns [ProofAtlas rank 429](https://www.proofatlas.ai/open-problems/#problem-besicovitch-planar-half-lower-density-rectifiability). The full question asks whether lower density strictly greater than one half at almost every point forces countable rectifiability for a planar Borel set of finite length. The quantitative result here is partial.

## What changed

The earlier [0.7 theorem](https://arxiv.org/pdf/2404.17536v2#page=2) of De Lellis, Glaudo, Massaccesi and Vittone includes a reduction through compact pairs. [Yongxi Lin's project](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) reports a formalized bound of 0.6934. His [companion paper](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) studies the exact six-centre optimization with a unit cap.

The [first note](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/README.md) excludes the displayed extremal arrangement by increasing a radius above the gap. The [0.691 version](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md) uses this idea with the two-colour packings and four-child minimax from Lin. The [0.69 argument](https://github.com/1337isnot1337/solved-conjectures/blob/ae1a57885507d06070f7c1ceba21000a86b5044d/research/besicovitch-half/threshold.md) also restricts the portion of the support accessible to a ball. This changes the diameter estimate in a second packing. Neither argument assumes or disputes Lin's optimum for the capped problem.

The [additional argument with a fifth ball](https://github.com/1337isnot1337/solved-conjectures/blob/ae1a57885507d06070f7c1ceba21000a86b5044d/research/besicovitch-half/growth.md) uses an endpoint of a nearly diametral pair in the supported pieces. It is separate from the calculation of 0.69.

The [0.685 argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) uses the placement of a nearly diametral pair, and the lower bounds on distances from an endpoint which follow when only one proposed cross pair can attain the diameter. This allows a new support point in the second packing.

## Literature check

The search on 27 December 2026 covered the question in [Besicovitch's 1928 paper](https://doi.org/10.1007/BF01451603) as restated in Conjecture 1.1 of the 0.7 paper, [Farag's separation argument](https://ems.press/content/serial-article-files/38009#page=6), [connected tangents](https://arxiv.org/pdf/2503.15159), Lin's work, bibliographic and proof registries, and both branches and issue records of this repository. The scope and access limits are recorded with the [0.691 audit](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md). Searches included 0.69, 0.693306 and the paper's one-stable optimization. They found neither the full conjecture nor a threshold as low as 0.69 established elsewhere. This was a bounded search.

A further search on 27 December covered lower-density bounds 0.685 and 0.68, the [author's research page](https://coolrmal.github.io/repositories/), and the one-stable optimization with five points and the pentagon. I did not find a prior proof of the two results below. The literature on general rectifiability criteria is extensive. This is a bounded search only.

## Review and computation

The [previous audit](https://github.com/1337isnot1337/solved-conjectures/blob/ae1a57885507d06070f7c1ceba21000a86b5044d/research/besicovitch-half/audit.md) records earlier independent source reviews. On 27 December 2026 a separate Codex reader examined the two new endpoint arguments and the corresponding Python changes, including the rounding in the weighted-mean bound, the choice of the specified cross pair, and the two additional packings. A second review covered the [integrated 0.685 argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) and [Python checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/bounds.py) at the digests below. It included the compact-pair limit and leakage estimates under the cited pair condition, the Helly cases, the geometric and rounding bounds, and the coverage of both orientations. Neither review included execution, a citation audit, a formal proof or external refereeing.

In the specified-pair test the fixed lower bound $`D`$ used to estimate a new distance need not itself exceed the actual far term $`|f-y_j|+L-s`$. The grid step and monotonicity show that $`D_*`$ strictly exceeds that term. A sufficiently close choice of the blue radii then forces the pair and yields the stated bound by $`D`$.

The Python checker at scale $`10^8`$ exhausted 35,802 boxes, maximum depth 48. It discarded 311 empty boxes, 2,410 by the four-child test, 3,994 by the triangle tests, 7,316 by endpoint splitting and 3,871 by the specified-pair tests. An exploratory C++ implementation of the same method exhausted both orientations in 35,426 visits, maximum depth 48. Only Python is needed to check the 0.685 result.

## Five points and the mass bound

An independent Codex reader reviewed the [pentagon proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/pentagon.md) and [C++17 source](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/pentagon.cpp) assuming the earlier four-point and fifth-point arguments. This covered the convexity and shortest-edge bounds, four-centre test, assignment duality, radial cost, permutation pruning, directed interval bounds, integer ranges and branching. The program passed in 90,835 calls, maximum depth 50, both in an optimized build and with undefined-behaviour checks. A control run with the radial and four-point assignment tests disabled stopped with an undecided box. No conclusion about the diameter test alone is inferred. The result relies on being allowed to take one of the vertices as the origin.

Another reader checked the [mass versus gap argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/layers.md), including the gaps after subdivision, disjointness of the four balls, and the quadratic bound on the infimum. Neither reader ran the code or assessed priority.

```text
5a8fc8c66c88a5ea716b19d80c526bb9ec47228129e9f9f020bf5ac99de4a772  threshold.md
3ee07f8b2c8ceaefa89d02c020ee238dad15f483a79f47c6999a4bca2043c3ca  bounds.py
f4bade6e9198753be52d03d455f37c059c5f8f2c1442c33dce4abced52974297  pentagon.md
822aaa9eef36a24001ab59ff14ff762ffe8823ad35bc1347602d773e341780ef  pentagon.cpp
29351a7e562a7e236c68f2ca7cb1e01c9c7b596160586037bd4412aeabba642c  layers.md
```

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

## The published bound and subsequent work

The [published package](https://github.com/1337isnot1337/solved-conjectures/tree/718ee3f30f088f2b516750fc74ff1367caced4ae/results/besicovitch-half) records the sufficient threshold 0.685. The [hosted verifier](https://github.com/1337isnot1337/solved-conjectures/actions/runs/52057198906/job/160961648655) reproduced 35,802 boxes at depth 48. The [publication receipt](https://github.com/1337isnot1337/solved-conjectures/issues/3041#issuecomment-8112088769) includes the website check.

Two further notes received separate written mathematical checks by other Codex readers on 27 December 2026.

* For the passage to a model with an extremal piece, the reader checked the semicontinuity directions, approximation of compact pieces, and the chain and net bounds in the second compactness argument. This uses the component result and the cited compact-pair criterion. It does not assert that such a separated model exists.
* For the two-chain argument, the reader checked the joint update of the two reaches, the numerical margins and synchronization, and the clique separator argument from the earlier induced cycle note. The average packing inequality has margin $`7/10000`$ at $`h=23`$. This is an obstruction to widely separated chains in the one-stable problem. It does not resolve that problem.

Reviewed SHA-256 digests

```text
620e00a5b82d40d6adbdcbb36596a5c60e23dd40a51a3f3a509b63eb7358861e  transfer.md
dd1eea52e92fc21d7d6eca10fd2ae281ef9eae5a6c53e2809b002e0bf478fc4f  bands.md
```

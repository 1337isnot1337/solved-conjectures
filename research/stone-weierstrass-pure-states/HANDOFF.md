# Noncommutative Stone–Weierstrass problem

**Update, 29 December 2026.** [Matthew Kennedy’s preprint](https://hexagonmath.org/pdf/2612.06411v1#page=1) of 23 December announces a counterexample. His proper unital inclusion of nonseparable simple nuclear C*-algebras gives a bijection on pure states by restriction. Injectivity separates distinct pure states, and evaluation on the common unit separates each of them from zero. This is a negative answer to the target below if the argument holds. We checked the statement only.

**Source review, 14 December 2026 UTC.** Worker 13, batch afeee1e96e. [Issue 2500](https://github.com/1337isnot1337/solved-conjectures/issues/2500) tracks [ProofAtlas importance rank 440](https://www.proofatlas.ai/open-problems/#problem-noncommutative-stone-weierstrass-pure-states-zero), v36 correction 5. No new theorem, counterexample, independent review or Lean verification.

## Exact target

Let A be an arbitrary complex C*-algebra and B a norm-closed self-adjoint subalgebra. Suppose that for every two distinct functionals in the union of the pure states of A and the zero functional, some element of B distinguishes them. Must B equal A? There is no common-unit or separability hypothesis. See [Hida, Problem 2.1](https://www.refaad.com/Files/GLM/GLM-14-1-1.pdf) and [Peterson, O.12](https://math.vanderbilt.edu/peters10/problems.html).

## Findings and limits

[Teng Zhang, On the Stone–Weierstrass problem, version 1, 28 November 2026](https://hexagonmath.org/2611.01252v1) reports an affirmative answer when either B or the Banach quotient A/B is separable. The remaining case has both nonseparable. The [registry entry](https://clopen.solutions/OP-00962/) also records partial resolution. I checked the statement and the reflection argument in the final section against the [source archive](https://hexagonmath.org/src/2611.01252v1). The SHA-256 of its v1.tex is `e2e1adc9bb612de9641f2b8473f80dd067bb14e0225e695f9b97cd2c48c19f0e`. I did not audit the full paper.

The [Ansari](https://arxiv.org/abs/1212.6192) and [Teleman](https://arxiv.org/abs/1111.2980) claims were withdrawn. The bounded screen in the issue covered both repository branches, issues and PRs, literature and external registries. I found no unrestricted resolution. OpenAlex throttled the forward citation requests, so this part of the search is incomplete.

## Gap and next step

Zhang uses separability of the quotient to choose countably many unitaries and quotient representatives. On the central support of the absolute values of the self-adjoint functionals annihilating B, this gives weak-star density for the selected separable subalgebra. That density lets the argument lift purity of a Jordan part. A separable subalgebra containing one element outside B need not provide that density. Preserving distance to B by adding countably many near-best approximants alone does not justify lifting purity.

The next question is whether a norm-preserving extension of a difference of two pure states agreeing on the intersection with B can be chosen so that its positive Jordan part remains pure. A possible route is to seek density just on the support needed for that functional, while ensuring the choice works for the states of the final subalgebra. No such selection or reflection lemma was established.

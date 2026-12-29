# Tight six-speed sets and seven-coordinate critical subtori

**Prior work.** The classification of tight six-speed sets was already public in Lee Marshall's [ai-math-results](https://github.com/LeeMarshall1113/ai-math-results/tree/a43cb0b9e0b6f762118b2acb8ee62cd31bdcbc89/results/lonely-runner-tight-6-7), Theorem B1, released 29 October 2026. Cite that work for the classification. This page records a later derivation first committed on 18 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**External formalization.** [Vico Bonfioli’s Lean source](https://github.com/ElVec1o/lonely-runner-near-tight-lean/blob/57de6d5a7d999ddb7e19bf270b09af28ffcb184d/lean/LRSpectrumFull/Sext6/K313/Final.lean#L12-L17) assembles the exhaustive six-speed result as `TheoremA_unconditional`. The [statement guide](https://github.com/ElVec1o/lonely-runner-near-tight-lean/blob/57de6d5a7d999ddb7e19bf270b09af28ffcb184d/README.md#L57) identifies the consecutive speeds up to permutation and scaling. The project’s own Lean files check a smaller part.

**Seven coordinates.** [Vico Bonfioli’s Corollary 5](https://github.com/ElVec1o/lonely-runner-root-torus/blob/6213bf2d8dc4b67215519cfd431d3b1ef9ab7fec/README.md#L9-L14) excludes equality at $`1/7`$ when each of the seven forms has coprime coefficients. Theorem 2 here also treats lists with nonprimitive forms, including the displayed example with multiples of one coordinate.

[Marshall’s Theorem B2](https://github.com/LeeMarshall1113/ai-math-results/blob/a43cb0b9e0b6f762118b2acb8ee62cd31bdcbc89/results/lonely-runner-tight-6-7/PROOF.md) classifies seven-speed tuples at loneliness at most $`1/8`$. The plane statement at $`1/7`$ appears in [our 18 November text](https://github.com/1337isnot1337/solved-conjectures/blob/56b5895f522ed30bd92b8e629a9326db672f73fc/results/tight-six-speeds/PROOF.md). On 1 December, [Yi, Gill and Bu, version 2, Theorem 15.2](https://arxiv.org/pdf/2610.40694v2#page=76) proved that the product of the consecutive six-speed circle with a free circle is the only two-dimensional subtorus with no identically zero coordinate and loneliness below $`5/33`$, up to signed coordinate permutations. Its loneliness is $`1/7`$. Their [Corollary 15.3(i)](https://arxiv.org/pdf/2610.40694v2#page=77) also gives the seven-speed conclusion below $`1/7`$ with the smaller norm threshold $`5{,}145{,}525`$.

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

The consecutive set is the unique primitive six-speed equality case. The seven-coordinate critical plane is unique up to signs and permutations.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/tight-six-speeds/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Partial formalization. The general pair-sum maximum theorem and the displayed finite examples have checked global loneliness values. The [exhaustive formalization by Bonfioli](https://github.com/ElVec1o/lonely-runner-near-tight-lean/blob/57de6d5a7d999ddb7e19bf270b09af28ffcb184d/lean/LRSpectrumFull/Sext6/K313/Final.lean#L12-L17) is in a separate repository. See [the status report](../../docs/lean-status.md) for exact scope.

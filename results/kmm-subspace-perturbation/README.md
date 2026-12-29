# Kostrykin–Makarov–Motovilov subspace perturbation conjectures

**Related work.** The Open Problems in Numerical Linear Algebra catalogue records the project’s 12 December proposal and Ezzeri Esa’s 15 December Lean proofs for [the half-gap threshold](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/340d261da9607b99d0bdf60c9ffa1289cd3c5f52/eigenvalues-and-inverse-problems/SP-01) and [the off-diagonal threshold](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/340d261da9607b99d0bdf60c9ffa1289cd3c5f52/eigenvalues-and-inverse-problems/SP-02). Esa also gives a uniform angle bound in the off-diagonal case.

**Half-gap chronology.** The [project proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1665#issuecomment-7641086077) was public at 01:19 UTC on 12 December. [Esa’s AI referee report](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/340d261da9607b99d0bdf60c9ffa1289cd3c5f52/references/esa-sp01-2026-12-15/reviews/2026-12-12-independent-ai-referee.md#L1-L23) dates the written argument and an expansion of the unbounded-operator case to the same day. The [paper commit](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/commit/ff6d63f1236e291092fb75721d24e435705ffe70) is dated 13 December. The report gives no time of day, so these dates cannot order the discoveries.

**Pointwise bound for the general case.** In a [20 December manuscript](https://github.com/budleigh/qmath/commit/b15fc5e71f65b64072b1fdd36ca8d5e1811c3750), Gemini Neon [credits the Davis and Esa threshold results](https://github.com/budleigh/qmath/blob/ae1d096e186a6b66dcd4eb1e4dee204a2cd7527c/papers/001-nonlinear-bohr-favard/README.md#L24-L28). Theorem 1.4 reports the sharp bound $`\lVert P-Q\rVert\le\sin(\pi\lVert V\rVert/(2d))<1/\sqrt{2}`$ for $`\lVert V\rVert<d/2`$. Its [reported Lean scope](https://github.com/budleigh/qmath/blob/ae1d096e186a6b66dcd4eb1e4dee204a2cd7527c/papers/001-nonlinear-bohr-favard/README.md#L54-L58) for this theorem covers the finite-dimensional upper bound. The paper’s off-diagonal corollary uses a smaller perturbation range than the one here.

**Both sharp thresholds, verified in Lean.** Let $`A`$ be self-adjoint,
possibly unbounded, with spectrum split into two nonempty closed sets
$`\sigma`$ and $`\Sigma`$ at distance $`d>0`$. Put $`P=E_A(\sigma)`$
and let $`V`$ be bounded and self-adjoint. Then
```math
\|P-E_{A+V}(O_{d/2}(\sigma))\|<1
```
under either of the following hypotheses.

| Perturbation | Sufficient bound |
|---|---|
| Arbitrary bounded self-adjoint $`V`$ | $`\lVert V\rVert\lt d/2`$ |
| Off-diagonal, $`PVP=(I-P)V(I-P)=0`$ | $`\lVert V\rVert\lt\sqrt3\,d/2`$ |

Here $`O_{d/2}`$ is the open neighborhood of radius $`d/2`$.
There is no assumption on the order of the two spectral sets, on
multiplicity, or on the rank of the perturbation.

Thus in both problems the sharp condition keeping the two spectral
parts apart also keeps the maximal angle between the corresponding
subspaces strictly below a right angle. Two-dimensional examples establish
sharpness of the thresholds. The pointwise estimate cited above
concerns the size of the angle below the threshold.

[Theorem and common proof](proof.md) · [General case](generic.md)
· [Off-diagonal case](local.md) · [Sources and audit](REVIEW.md)

## Idea

For bounded $`A`$, split the selected spectral part into intervals
separated by the other part. Projection to the original selected
space could lose information either within a perturbed interval or
by cancellation across different intervals. Each local lemma treats
both risks together. It bounds the opposite projection and controls
the amount sent from one interval to the others by a weighted quadratic
inequality. The reciprocal weights telescope when summed over
intervals. This gives a bound independent of their number and widths,
so it passes to the unbounded case.

## Original questions

- **Generic half-gap conjecture.** [Kostrykin, Makarov and Motovilov, *On a subspace perturbation problem*](https://arxiv.org/abs/math/0203240v3),
  question after Hypothesis 1. See [Seelmann, problem (i)](https://arxiv.org/abs/1310.4360),
  [SP-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/SP-01)
  and [tracking issue #1665](https://github.com/1337isnot1337/solved-conjectures/issues/1665).
- **Off-diagonal conjecture.** [Kostrykin, Makarov and Motovilov, *Perturbation of spectra and spectral subspaces*](https://arxiv.org/abs/math/0306025v2),
  introduction, Case I, question (ii) and the conjecture immediately
  following. See [Seelmann (1.1)–(1.4)](https://arxiv.org/abs/1412.6294v2),
  [SP-02](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/SP-02)
  and [tracking issue #1657](https://github.com/1337isnot1337/solved-conjectures/issues/1657).

## Verification

Lean proves [both theorems](../../lean/Conjectures/KMMResult.lean) as stated
above. An unbounded operator is a partially defined linear map, and
self-adjoint means equal to its adjoint. The [spectral projection](../../lean/Conjectures/KMMUnboundedDefs.lean)
of an operator for a set is defined as the orthogonal projection that
reduces the operator and splits its spectrum into the parts inside
and outside the set. Lean proves that this projection exists and is
unique for $`A`$ and $`\sigma`$, and for $`A+V`$ and $`O_{d/2}(\sigma)`$.
The projection from the spectral theorem has these properties, because
each set is separated from the rest of the spectrum. It is therefore
the same one. This last remark is not part of the Lean proof.
The [two examples](../../lean/Conjectures/KMMSharp.lean) have $`d=1`$ and
$`\|P-E_{A+V}(O_{1/2}(\sigma))\|=1`$ at each threshold.

The formal proof differs from the written one in two places. Its
off-diagonal estimate uses an explicit positive margin in place of
approximate norm-attaining vectors. It truncates $`A`$ and leaves $`V`$
and $`P`$ unchanged, so the off-diagonal condition is the same for
every truncation.

There has been no independent mathematical review. The two scripts
below are optional checks of the written proof. From this directory run

```sh
python3 -I -B check_identities.py
python3 -I -B stress.py
```

The [symbolic and rational checks](check_identities.py) use SymPy.
The [optional numerical tests](stress.py) use NumPy. See the
[audit](REVIEW.md) for versions, what was checked and what remains
outside those tests.

Developed by OpenAI Codex for Cinna Davis's research project,
12 December 2026.

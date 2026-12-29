# Kostrykin–Makarov–Motovilov subspace perturbation conjectures

**Source update, 29 December 2026.** The [published account](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kmm-subspace-perturbation/README.md) now links Lean proofs of both thresholds and compares Ezzeri Esa’s 15 December work on [the half-gap case](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/340d261da9607b99d0bdf60c9ffa1289cd3c5f52/eigenvalues-and-inverse-problems/SP-01) and [off-diagonal case](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/340d261da9607b99d0bdf60c9ffa1289cd3c5f52/eigenvalues-and-inverse-problems/SP-02). A [20 December preprint, Theorem 1.4](https://doi.org/10.5281/zenodo.25464911) reports a sharp pointwise bound in the general half-gap regime.

**Proposed proofs of both sharp thresholds.** Let $`A`$ be self-adjoint,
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
subspaces strictly below a right angle. Two-dimensional examples give
sharpness. The optimal pointwise bound on the angle is a separate
question.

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

The 12 December draft had written proofs and author checks. The published version links the formalization and records its scope. Neither script is
needed for the argument. From this directory run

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

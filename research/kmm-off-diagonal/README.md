# Kostrykin–Makarov–Motovilov off-diagonal conjecture

**Proposed proof of the full conjecture.** Let $`A`$ be self-adjoint,
possibly unbounded, with spectrum split into two nonempty closed sets
$`\sigma`$ and $`\Sigma`$ at distance $`d>0`$. Let $`P=E_A(\sigma)`$.
For a bounded self-adjoint $`V`$ with
$`PVP=(I-P)V(I-P)=0`$, the conclusion is
```math
\|V\|<\frac{\sqrt3}{2}d
\quad\Longrightarrow\quad
\|P-E_{A+V}(O_{d/2}(\sigma))\|<1.
```
Here $`O_{d/2}`$ denotes the open neighborhood of radius $`d/2`$.
There is no assumption on the order of the two spectral sets, on
multiplicity, or on the rank of the perturbation.

This says that the sharp condition keeping the two spectral parts
apart also keeps the maximal angle between the corresponding subspaces
strictly below a right angle. A two-dimensional example gives sharpness.

[Proof](proof.md) · [Local lemma](local.md) · [Sources and audit](REVIEW.md)
· [Tracking issue #1657](https://github.com/1337isnot1337/solved-conjectures/issues/1657)

## Idea

For bounded $`A`$, split the selected spectral part into intervals
separated by the other part. Projection to the original selected
space could lose information either within a perturbed interval or
by cancellation across different intervals. The local lemma treats
both risks together. It bounds the opposite projection and controls
the amount sent from one interval to the others by a weighted quadratic
inequality. The reciprocal weights telescope when summed over
intervals. This gives a bound independent of their number and widths,
so it passes to the unbounded case.

## Original question

- [Kostrykin, Makarov and Motovilov, *Perturbation of spectra and spectral subspaces*](https://arxiv.org/abs/math/0306025),
  introduction, Case I, question (ii) and the conjecture immediately
  following. [Journal version](https://doi.org/10.1090/S0002-9947-06-03930-4).
- [Seelmann, *Notes on the subspace perturbation problem for off-diagonal perturbations*](https://arxiv.org/abs/1412.6294v2),
  equations (1.1)–(1.4), states the version for possibly unbounded
  self-adjoint operators. [Journal version](https://doi.org/10.1090/proc/13118).
- [Open Problems in Numerical Linear Algebra, SP-02](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/SP-02)
  includes an earlier proof for a rank-one coupling.

The sharp threshold for general perturbations is a different question.

## Verification

The proof is written and self-checked. It is not formalized in Lean
and has had no independent mathematical review. Neither script is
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

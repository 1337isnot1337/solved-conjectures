# Quantum Schrijver and Bethe inequalities

How much of the Bethe approximation to a permanent survives when the input matrices need not commute? **Both proposed lower inequalities hold. The proposed upper estimate can fail by an unbounded factor, even for two positive definite matrices of order two.**

[Proof](bounds.md) · [Source and proof audit](AUDIT.md) · [Exact arithmetic checks](check_bounds.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1706)

## Two lower inequalities

Let $`D(A)`$ be the coefficient of $`z_1\cdots z_n`$ in $`\det(\sum_i z_i A_i)`$. When the matrices are diagonal, it is the permanent of the array of their diagonals. Let $`\mathcal Q_n`$ consist of $`n`$ Hermitian positive semidefinite matrices of order $`n`$ with individual traces one and sum $`I`$.

For every $`n\ge2`$ and $`A\in\mathcal Q_n`$,
```math
 \begin{aligned}
 D\big((A_i(I-A_i))_i\big)&\ge\prod_i\det(I-A_i),
 \\ D(A)&\ge\exp\left(\sum_i\mathrm{tr}[(I-A_i)\log(I-A_i)]\right).
 \end{aligned}
```

This proves [Eriksson's Quantum Schrijver and Quantum Bethe–Schrijver Conjectures, (7) and (8)](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=3). The proof assigns a variable to each eigenvector and applies the [polynomial pairing theorem of Anari and Oveis Gharan](https://arxiv.org/pdf/1702.02937#page=3). The eigenbases may be different for every matrix.

In order three the first bound improves by the sharp factor $`7/4`$. The [supplement](sharp-three.md) answers the first part of Problem 8.2 by controlling a cyclic trace of three scaled adjugates. [Exact checks](check_sharp_three.py) · [Issue 1708](https://github.com/1337isnot1337/solved-conjectures/issues/1708).

In large orders the factor one is asymptotically sharp, even for positive definite real inputs. The [cyclic construction](principal-minors.md) answers the second part of Problem 8.2. For a zero-diagonal matrix $`V`$ with unit columns and strongly connected support, the sum of the squared absolute values of all principal minors, including the empty minor, can tend to one. Real matrices with at most three nonzero entries per column suffice. [Exact checks](check_cycle.py)

## What changes for the free energy

For arbitrary positive definite inputs define
```math
 M(A)=\max_{Q\in\mathcal Q_n}\sum_i\mathrm{tr}
 \left[Q_i(\log A_i-\log Q_i)+(I-Q_i)\log(I-Q_i)\right],
```
with the continuous convention at zero. The [questions on page 19](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=19) concern the lower and upper bounds.

* **Lower bound.** $`\exp M(A)\le D(A)`$. The proof shows more. Maximize $`M`$ after a common congruence of determinant one. The optimum is exactly the minimum over such congruences of the sum of the separate maxima obtained by dropping $`\sum_i Q_i=I`$. This value still lower bounds $`\log D`$, with a dimension-only bound on the gap.
* **Upper bound.** Problem 8.3 asks whether $`D(A)\le2^{n/2}\exp M(A)`$. Take two matrices with eigenvalues $`1,1/256`$ and top eigenspaces at angle $`\pi/6`$. The proposed upper bound is $`1/8`$, yet $`D(A)=67073/262144`$. The ratio is unbounded in every fixed dimension at least two. The example addresses the positive definite inputs of the question. It does not settle a restriction to balanced tuples.

This is a written proof with an author audit. There has been no independent review.

**Lean status:** partial. [`QuantumSchrijver.lean`](../../lean/Conjectures/QuantumSchrijver.lean) proves the order-two counterexample with no extra hypothesis, and both lower inequalities in every order assuming the published Anari–Oveis Gharan pairing theorem as an explicit hypothesis. See the [formalization scope](FORMALIZATION.md).

Run `python3 -I -B check_bounds.py`, `python3 -I -B check_sharp_three.py` and `python3 -I -B check_cycle.py` in this directory to reproduce the finite checks. They are supplementary to the proof.

## Prove2Me submissions

The sharp factor 7/4 is proved for the order-three lower bound. The two lower bounds in arbitrary dimension remain separate.

- [The sharp quantum Schrijver factor in order three](../../integrations/prove2me/missions/quantum-schrijver/goal.lean) · [@1-13rm0d](https://prove2.me/submissions/523f1e23-8e10-40a8-ad77-fa5ec0b64c02) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/quantum-schrijver.lean)

  For three positive semidefinite complex matrices Aᵢ of order three with trace one and sum I, the mixed discriminant of Aᵢ(I − Aᵢ) is at least 7/4 times the product of det(I − Aᵢ), and no larger factor works. OpenAI Codex and Cinna Davis proved the sharp bound in the first part of Eriksson’s Problem 8.2. @1-13rm0d submitted the Lean proof of the bound and its sharpness. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/9c0f5a44ed41ce469b1f960bc87703a2b70ae440/results/quantum-schrijver/sharp-three.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

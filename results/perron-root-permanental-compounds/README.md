# Perron root of permanental compounds

A general fully polynomial randomized approximation scheme for the Perron root of a permanental compound of a nonnegative rational matrix.

## Statement

For every nonnegative rational matrix $`A\in\mathbb Q_{\ge0}^{n\times n}`$, every $`0\le k\le n`$, and rational accuracy and failure parameters in $(0,1)$, the algorithm returns a rational $R$ with

```math
\Pr\!\left[
 (1-\varepsilon)\rho(P_k(A))
 \le R\le
 (1+\varepsilon)\rho(P_k(A))
\right]\ge1-\delta.
```

The running time is polynomial in the binary input length, $1/\varepsilon$, and $\log(1/\delta)$. A zero root is detected exactly in polynomial time. The theorem covers all compound degrees, reducible inputs, zero diagonal entries and periodic compounds. It does not form the exponentially large compound matrix.

## Mathematical argument

The central estimate, valid for every integer $t\ge1$, is

```math
\frac{n!}{n^n}\max_{0\le j\le n}\rho(P_j(A))^t
\le
\sum_{j=0}^n\mathop{\mathrm{tr}}(P_j(A)^t)
\le
2^n\max_{0\le j\le n}\rho(P_j(A))^t.
```

The lower bound follows by applying Gurvits's coefficient-capacity theorem to the stable symbol of an iterated transfer operator. The sum of traces is the permanent of a cyclic layered matrix. Log-concavity across compound degrees allows one degree to be selected by a rational scaling parameter. A finite grid and the Jerrum–Sinclair–Vigoda permanent FPRAS then give the claimed accuracy and running time.

The [proof](proof.md) includes stability preservation, the trace estimate, the counting identity, zero detection, an explicit rational grid, all error constants, and bit-complexity bounds.

## Scope and review

**Two definitions of the compound.** The entry of $`P_k(A)`$ here is the permanent of the submatrix on the chosen rows and columns. A [fixed-rank study of Pate’s compound](https://zenodo.org/records/24551928/files/higher-permanental-compounds-fixed-rank-0.1.0-candidate.pdf#page=1) multiplies this by the permanent on the complementary rows and columns. That study estimates eigenvalue ratios for Gram matrices. The present algorithm approximates the Perron root for nonnegative rational matrices.

This answers the general randomized approximation formulation of [Minc Problem 18](https://yair-lavi.com/mincs-list/problem-18/index.html). The historical wording asks for an algorithm without specifying a complexity threshold. The theorem does not assert exact polynomial-time computation of an algebraic eigenvalue or of the permanent. It does not solve Minc Problem 17 on characteristic polynomials.

Two independent internal reviews found no remaining gap after a correction to the positive-support argument. The [source audit](source-audit.md) found no previous full-domain FPRAS under permanental-compound, zeon, transfer-matrix or stable-operator terminology; that search does not certify priority. Known ingredients are credited explicitly.

[Yair Lavi’s Problem 18 page](https://yair-lavi.com/mincs-list/problem-18/index.html) credits Cinna Davis and GPT-6.2 Astra for the general algorithm and reports an independent check of the proof. It also describes Lavi’s earlier approximation algorithms for matrices with positive diagonal and for symmetric or diagonally symmetrizable matrices. The project’s result removes those restrictions.

- [Independent mathematical review](review-sign-matrices.md)
- [Independent inequality and complexity review](review-inequalities.md)
- [Coordination and review discussion](https://github.com/1337isnot1337/solved-conjectures/issues/140)

## Reproducible checks

Run from the repository root with ordinary Python 3.10 or later:

```sh
python3 results/perron-root-permanental-compounds/verify.py
```

The standard-library verifier checks 126 exact cyclic trace identities, 81 Newton inequalities and 2,048 exact support/degree cases. The checks test the finite reductions. The Python verifier omits the sampler. The [Lean implementation](#lean-verification) includes it.

## Lean verification

The [Lean proof of the trace bounds](../../lean/Conjectures/CompoundTraceEstimate.lean) uses weighted matchings. It applies to all nonnegative real matrices and all positive powers. Lean also checks [log-concavity in the degree](../../lean/Conjectures/CompoundTraceConcavity.lean), the [assignment test for a zero root](../../lean/Conjectures/CompoundTraceAssignment.lean) and the [rational matrices used for the permanent calls](../../lean/Conjectures/CompoundTraceQuery.lean).

The [complete algorithm](../../lean/Conjectures/CompoundTraceFpras.lean) uses a finite tape of fair bits. It works for every degree from zero to the order of the matrix. It solves the [assignment problem](../../lean/Conjectures/CompoundTraceAssignRun.lean) and computes an exact [zero flag](../../lean/Conjectures/CompoundTraceAssignWork.lean). The [earlier reduction](../../lean/Conjectures/CompoundTraceMain.lean) assumed accuracy of the permanent calls.

The [integer permanent sampler](../../lean/Conjectures/CompoundTraceJSVPackets.lean) supplies these calls. For any nonnegative integer matrix, the [estimate](../../lean/Conjectures/CompoundTraceJSVPositive.lean) lies between three quarters and five quarters of the permanent with probability at least three quarters. The argument uses a [matching walk](../../lean/Conjectures/CompoundTraceJSVPoincare.lean) and [adaptive estimates](../../lean/Conjectures/CompoundTraceJSVUpdate.lean). Repetition and a median give the requested confidence for the final answer.

**What the cost bound counts.** The input supplies an enumeration of the indices, the matrix order and the binary field widths. The proof charges binary arithmetic and random bits. It treats indexed reads, writes and control operations as primitives. In particular, the walk [computes the two integer weights](../../lean/Conjectures/CompoundTraceJSVWeightCost.lean) and [compares a random word with the acceptance threshold](../../lean/Conjectures/CompoundTraceJSVTestCost.lean) on each move. A single polynomial bounds the work on every tape, including runs that miss the accuracy target. The parameter includes the matrix order, the largest entry width, the two precision field lengths, the ceiling of the reciprocal accuracy and the bit length of the ceiling of the reciprocal failure probability. This is a bound in the stated computation model. It gives no timing guarantee for Lean’s evaluator.

The [verification record](https://github.com/1337isnot1337/solved-conjectures/issues/140#issuecomment-7883193756) covers strict Lean compilation and the axiom audit for all declarations across 181 project modules. Only the standard axioms were allowed.

### Trace estimate verified by Prove2Me

On 27 December 2026, Prove2Me verified [@Nickrobbins95’s proof](https://prove2.me/submissions/02db3665-ee94-4322-ad67-3effa4a09c72) of equation (1) for every nonnegative real matrix of positive order and every positive integer power. The estimate bounds the sum of the traces in terms of the largest compound spectral radius. The algorithm above has its own proof.

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/permanental-compound-trace-bound/goal.lean) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/permanental-compound-trace-bound.lean) · [Theorem graph](https://prove2.me/theorems/fea95757-257e-5024-9b42-f39e7d42d24f?view=graph)

## Files

| File | Contents |
| --- | --- |
| [proof.md](proof.md) | Complete mathematical proof and explicit algorithm |
| [source-audit.md](source-audit.md) | Prior-art search, overlaps and access limits |
| [verify.py](verify.py) | Exact finite checks for the reductions |
| [permanent_helpers.py](permanent_helpers.py) | Exact small-matrix permanent and compound routines |
| [review-sign-matrices.md](review-sign-matrices.md) | Independent proof review and additional prior-art checks |
| [review-inequalities.md](review-inequalities.md) | Independent review of the main estimate, edge cases and complexity |


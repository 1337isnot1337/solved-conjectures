# Johnson's conjecture

**Related work.** The Omega Institute’s [December record](https://github.com/the-omega-institute/trureturing/issues/40358) and [Lean theorem](https://github.com/the-omega-institute/trureturing/blob/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.lean#L318-L328) cover the matching inequality of Conjecture 7.1. The November proof here also proves a circular interval-product theorem.

**Lean status:** complete for the full conjecture and the circular interval-product theorem

Proof of Conjecture 7.1 in William Johnson's *Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds*, [arXiv:2610.24371v1](https://arxiv.org/abs/2610.24371v1). Three separate internal mathematical reviews passed. The current-source and seven-archive priority audit found no earlier complete resolution within its documented scope.

For every positive nonincreasing log-convex function on the positive half-line, every strictly ordered real configuration of positive even size, and every perfect matching, the skew distance-kernel Pfaffian is at least the matching's product of positive entries.

The proof establishes a more general theorem for products of circular interval factors. A positive diagonal scaling replaces a wrapped interval by its ordinary-interval complement. Johnson's existing endpoint inequality can then be applied after any cyclic rotation, giving an adjacent-pair deletion inequality. Repeated deletion proves every noncrossing matching bound; uncrossing gives every matching. A finite mixed-difference decomposition of the logarithm places the conjecture's whole kernel class in this matrix class.

- [Complete proof](PROOF.md).
- Independent mathematical reviews: [combinatorics](COMBINATORICS_REVIEW.md), [analysis](ANALYSIS_REVIEW.md), and [root](ROOT_REVIEW.md).
- [Source and prior-resolution audit](PRIOR_AUDIT.md), [machine-readable reading record](PRIOR_SCAN.json), and [additional AIM/OpenAI audit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/2026-11-21-aim-openai-priority/AUDIT.md).
- [Exact supplementary checker](verify.py) and [recorded output](check-output.json).
- [Research history](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/johnson-pfaffian/) and [coordination issue 211](https://github.com/1337isnot1337/solved-conjectures/issues/211).

Run the supplementary checks from the repository root:

```sh
python3 results/johnson-pfaffian/verify.py
```

Only Python's standard library is required. The checker tests exact algebraic identities, signs, and indexing conventions. Its finite cases are not premises of the universal proof.

Johnson's endpoint inequality, original kernel uncrossing reduction, rainbow bound, and Albouy–Moeckel nonvanishing result are credited explicitly. This package counts the separately stated all-matching conjecture once. The [complete Lean proof](../../lean/Conjectures/JohnsonPfaffian.lean) covers every even order, every source kernel, and every perfect matching, including the general circular interval-product class. The full thirty-module closure passed strict source compilation, the audit of every owned declaration, and stock-kernel replay. See the [statement and proof audit](LEAN-AUDIT.md) and [exact verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/johnson-20261124/receipt.json). Repository-wide and hosted gates remain separately tracked.

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/johnson-pfaffian/goal.lean) · [@vincentmele](https://prove2.me/submissions/3244a838-210a-4b78-a5ff-49ae90bfba04) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/johnson-pfaffian.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#pfaffian-bound)

For increasing real nodes and a positive nonincreasing log-convex kernel on positive arguments, the Pfaffian bounds the product along any perfect matching from above. The circular interval-product theorem is separate. The submission ports the [project’s Lean proof](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b/results/johnson-pfaffian).

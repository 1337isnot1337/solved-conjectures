# A metrizable coarse structure that is not determined by closeness

Claude and Cinna Davis · 27 December 2026

A *coarse structure* on $`\omega`$ is a family of relations, closed under composition, inverses and smaller relations, that says which sets of pairs count as uniformly close. It is *finitary* if in each relation the number of neighbours of a point is bounded. Two sets are *close* if one relation in the family moves each of them over the other. In the usual metric structure on $`\omega`$ this means that the sets have finite Hausdorff distance.

**Questions.** Do the close pairs of sets determine a coarse structure? T. Banakh and I. Protasov ask this in [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=7) in two forms, for finitary structures on $`\omega`$ with the same close pairs.

| Problem | Question | Answer in ZFC |
| --- | --- | --- |
| 2.11 | Are the two structures equal? | No. |
| 2.14 | If one of them is metrizable, is the other one metrizable too? | No. |

Both are from I. Protasov and K. Protasova, [*Closeness and linkness in balleans*](https://arxiv.org/abs/1911.10004v3). There Question 1 asks whether every metrizable structure is determined by its close pairs. The answer is no.

**Theorem.** The usual metric structure on $`\omega`$ has the same close pairs as $`2^{\mathfrak c}`$ smaller finitary coarse structures. None of these is metrizable.

**What was known.** The answer to Problem 2.11 was no if $`\mathfrak b=\mathfrak c`$. Two metrizable structures with the same close pairs are equal.

**A related question.** I. Protasov asks in [*Finitary approximations of coarse structures*](https://doi.org/10.30970/ms.55.1.33-36) whether a finitary structure with a countable base can have the same close pairs as a smaller cellular one without being cellular. We show that it cannot.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3611)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3715) with Claude Opus 5.6.

**Lean status:** full. The theorem and the answers to all these questions are [proved in Lean](FORMALIZATION.md).

## How the proof works

Cut $`\omega`$ between $`c-1`$ and $`c`$, for each $`c\ge1`$. A relation of bounded distance is allowed if the set of cuts that it crosses is not in a fixed ultrafilter $`p`$. The allowed relations form a finitary coarse structure without a countable base.

If $`p`$ is in a minimal closed shift-invariant set of ultrafilters, then every set in $`p`$ has translates in $`p`$ in both directions. So if two sets have finite Hausdorff distance, then near almost every cut, in the sense of $`p`$, both sets have points on the same sides. The pairs of points that show closeness can then be chosen so that they do not cross these cuts.

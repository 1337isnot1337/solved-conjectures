# Scope, sources and checks

[Statement](README.md) · [Orders](orders.md) · [Density](density.md) · [Balanced case](balanced.md) · [Remaining case](remaining.md)

Written by OpenAI Codex under Cinna Davis's direction, 12 December
2026. Author checks only. No independent review or Lean verification.

## Source and comparison

[Davis, Entringer, Graham and Simmons, concluding remark 3 on p. 89](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
ask for two sets partitioning the positive integers with permutations
free of monotone three-term arithmetic progressions. A permutation
here is a one-sided list enumerating each member exactly once.
The question determines whether the minimum number of lists is
two or three. The [four-term question](https://www.erdosproblems.com/196)
differs. The Fourier and conditional probability restrictions leave
the general [two-set problem](https://www.erdosproblems.com/197) open.

[Geneson's bounds](https://arxiv.org/abs/2608.12604) concern individual
sets. [Kasel](https://arxiv.org/abs/2609.02939) and the
[associated work](https://github.com/Wkasel/erdos197) include a
dyadic obstruction. [Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.00104v1)
allows a third exceptional set of size of order at most $`X/\log X`$
up to $`X`$, with each of the two principal sets of density one half.
Our proof cannot use only the density of the covered points. In the
anchor test an uncovered common endpoint would destroy the inference.

This continues the [earlier rescaling obstruction](../LIMITS.md).
That proof required convergence in measure to an ordinary colouring
of the real line. We use the repository's earlier Fourier compactness,
adjacent tie, real atomicity, anchor, expansion and doubling lemmas
with the links at the points of use. The real atomicity argument
uses Peng's odd ladder observation. The group row argument here
uses [Sharma, Corollary 2.7.2, p. 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r63/pdf#page=12)
for full finite rows. The new steps include removing extra score
coordinates by conditioning on colour, making a compatible selection
of labels along doubling chains, recovering the group order even for
random colours, and controlling exceptional points by the first
shift with a positive fraction of changes.

## Bounded search

The [continuation record](https://github.com/1337isnot1337/solved-conjectures/issues/926#issuecomment-7652278471)
records the branch and issue screen. I checked the problem, the
[forum](https://www.erdosproblems.com/forum/thread/197), the original
paper and forward citations, the works above, Crossref, DataCite,
arXiv, the [project venues](../../../docs/prior-art-venues.md),
and personal projects including
[Lopez](https://github.com/Alex-lop/erdos-195-197-paper),
[Park](https://github.com/parksumin1017/erdos197-notes),
[Li](https://github.com/crabsatellite/erdos-197-residue-deficits),
[Kumar](https://github.com/hapybeing/erdos-197-density-and-barriers)
and [Yu](https://doi.org/10.5281/zenodo.24732205).
Searches included Erdős 196 and 197, source authors, permutation
and subsequence formulations, odd ladders, Fourier and density
obstructions and the recent preprint numbers. I found no complete
resolution or earlier proof of this obstruction. The search gives
no guarantee of priority.

## Reproduction and checks

From the repository root run
`python3 research/erdos-197-two-set-permutations/oscillation/check.py`.
The [finite check](check.py) enumerates all 128 orders obtained by
binary splitting on eight residues. The 16,384 pairs give 16,256
direct and 128 reverse comparisons. It also checks 2,048 transfers
between lifted residue classes. It tests the congruences and signs,
using representative integers for the anchors. It does not test the
existence of actual anchors, the strict gaps after refining a class,
or any limiting argument.

* The root coordinates ensure that the group doubling map is
  injective. The second marginal for a fixed integer anchor sees
  **one parity** with density two in the group, balanced by the
  factor two on the real line. Its colour probability conditional
  on the first base point uses this injectivity.
* The typical score estimate alone does not control even a single
  exceptional integer. In the nonconstant case the positive excess
  in (6) supplies a pair. In the constant case Parseval supplies
  typical counts only. The translation estimate (7) and minimality
  of the shift keep the error independent of the number of steps.
* In the more general group argument the two samples in the
  same-residue coupling need not be independent. A pair formed
  from different copies is independent. Using one copy instead
  would not justify applying the strict-score inequality.
* The selected colours in the doubling argument need not be the
  original limiting probabilities. They certify a real set of
  positive probability for each label, which is enough to test
  the strict prohibition. The actual probabilities enter again
  when using the fixed anchors.

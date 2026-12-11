# Scope and source check, 11 December 2026

[Tracking discussion, Minc 9](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7635167527). This is a written research candidate for the internally orthogonal case of Marcus's permanent inequality. The general case remains open in this work.

## Statement and overlap

The historical source is [Marcus and Minc (1965)](https://doi.org/10.1080/00029890.1965.11970575). I used the statement in the [Cheon–Wanless survey](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf) and [Lavi's Minc list, Conjecture 9](https://yair-lavi.com/mincs-list/conjecture-9/index.html). I have not checked the original 1965 text directly. Our additional hypothesis is that the vectors in each group are pairwise orthogonal. We allow arbitrary cross blocks compatible with positivity. The right side uses the entrywise absolute values of the smaller permanent matrix. No positivity of that absolute matrix is assumed.

* [Tubbenhauer, Theorem 1A.1](https://arxiv.org/pdf/2611.22058v1) gives cases including at most four groups, five groups with block size at least three, and a size condition depending on the number of groups. These allow general diagonal blocks.
* [McBee's five-pair work](https://doi.org/10.5281/zenodo.25104282) and [the low-rank five-quadratic work](https://doi.org/10.5281/zenodo.24585845) concern a different restriction. See also the subgroup results of [Wu](https://doi.org/10.5281/zenodo.25080256) and [Peng](https://doi.org/10.5281/zenodo.25080811).
* The repository's [unbounded orthonormal packet result](https://github.com/1337isnot1337/solved-conjectures/blob/00ba74407/research/minc/orbit-bounds/unbounded_orthonormal_packets.md) already treats large block size, starting at 218. The present argument works down to size two, with no bound on the number of groups or on the ambient rank.
* The Gaussian comparison is from [Teng Zhang, v1](https://arxiv.org/pdf/2612.07595v1), on Chollet's problem. We reproduce that input and give separate arguments for the cross-block scaling, conditional entropy losses and the scalar comparison. Neither a full Chollet claim nor the disputed general indicator inequality of Pate is needed. See [the indicator counterexample, Section 7](https://doi.org/10.5281/zenodo.24509057).

Searches covered Marcus, Minc 9, block permanents, wreath products and related formulations across papers, preprints and repositories, including arXiv, DataCite, GitHub, the two project branches and the issue discussion. Bibliographic and formal-library searches had incomplete coverage, including rate limits and truncated trees. No matching all-size result was located. This is a bounded search and gives no guarantee of priority.

## Verification and handoff

The [integer check](scalar.py) supports only the [scalar step](scalar.md). It uses no floating point decisions. The [proof](README.md), [scaling](scaling.md), [Gaussian argument](gaussian.md) and [entropy calculation](entropy.md) need mathematical review. No independent review or Lean verification is claimed.

To extend the result, one would need to control the normalized pair permanent and cross-block scaling when the diagonal blocks are general Gram matrices. A unitary change of vectors within each group does not in general preserve the symmetric tensor. This prevents a direct reduction to the theorem here.

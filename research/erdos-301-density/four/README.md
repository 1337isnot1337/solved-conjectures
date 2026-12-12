# Four denominators have a sharp threshold for disjoint relations

[Issue 1487](https://github.com/1337isnot1337/solved-conjectures/issues/1487) · [Density question](../README.md) · [Removal](removal.md) · [Packing](packing.md) · [Projection estimate](moments.md) · [Matching](matching.md) · [Finite checks](check_four.py)

Consider distinct denominators in $[1,N]$ with

```math
 \frac1{n_0}=\frac1{n_1}+\frac1{n_2}+\frac1{n_3}.
```

A prime power **marks** the positions whose denominators it divides. A **split** is a nonempty proper mark. Draw an edge for every two-position mark of a prime power whose prime is above a fixed cutoff $P$. Keep complementary pairs separate and count repeated edges once.

**At most three edges.** For every $\epsilon>0$ there exists $Y$ such that for every $N$ we can delete at most $\epsilon N$ integers and meet all such relations that have at most three edges and any split above $Y$. The same deletion works simultaneously for all the graph shapes in this range.

**At least four edges.** Fix any graph on the four labeled positions with four, five or six edges. For every fixed $Y\ge P$, we can pack $`(1-o(1))N/4`$ disjoint relations of that exact graph as $N$ tends to infinity, with **all** splits above $Y$. Hence the relations can cover all but $o(N)$ integers, the best possible asymptotic proportion. The result applies even when the three summands are required to have denominators arbitrarily close in ratio to three times the first, with any fixed positive tolerance. A set avoiding these relations has size at most $`(3/4+o(1))N`$. This last inference does not assert sharpness of that independence bound.

For example, a path with three edges admits uniform removal. Closing it to a square permits an almost perfect matching. The triangle with a pendant edge also permits one, irrespective of the position of the single term on the left.

## Consequence for Erdős 301

The [existing tree theorem](../tree-removal.md) treats compatible splits and the [common-position theorem](../crossing/common.md) allows intermediate marks with a shared position. The first part above adds all the remaining three-edge graphs. For fixed $P$ take the following union of forbidden relations of arbitrary lengths.

* The splits above $P$ are pairwise compatible, or all intermediate marks above $P$ share a position.
* There are exactly four positions with at most three edges above $P$.

The maximum size divided by $N$ has an **ordinary limit** for this union. Its value is the infimum of the corresponding [finite divisor bounds](../proof.md#1-the-finite-bounds). Indeed apply uniform removal for the three classes with a third of the error each. After deletion every forbidden relation lies within a single fiber with equal valuations above the common cutoff $Y$. Multiplication or exact common division preserves nontrivial marks, so the finite-prime comparison in [the density proof](../proof.md#2-comparing-two-cutoffs) applies. The fiber optima give convergent upper approximations with arbitrarily small error, and the upper-limit theorem identifies the limit. The resulting limits decrease to the unrestricted upper limit as $P$ increases, since on any fixed divisor set the rule eventually forbids all relations.

For the full problem a strict drop below that upper limit along a subsequence still requires linearly many disjoint relations outside this union, by [the maximal-matching argument](../crossing/common.md). Any four-position members of that obstruction must now have at least four edges. The packing theorem shows why one cannot simply remove all such configurations from the entire interval at small cost. It does not place the matchings inside optimizing sets for the restricted problem. Neither the unrestricted ordinary limit nor the numerical density is proved here.

## How the arguments fit together

1. [Removal](removal.md) handles the triangle by sieving an arithmetic progression and the path by dividing the two end sums by coprime factors. Negative logarithmic exponents hold separately at every active size scale.
2. [Sampling](packing.md) assigns primes to edges, triples and the full set, producing a prescribed reciprocal equation with controlled one-position distributions. This extends the [six-edge construction](../ordinary/proof.md) and the [sampling lemma](../transfer/sampling.md).
3. [The second moment](moments.md) controls the effect of repeated denominators. In the graph with a pendant edge, one root lacks a second adjustable edge. Two bounds for agreement of prime labels supply the additional estimate even when the largest edge prime cancels from the ratio.
4. [The matching proof](matching.md) averages finite mixtures on disjoint ranges of ratio primes. A random selection and deletion argument converts the resulting fractional degrees into disjoint identities.

## Sources, scope and checks

The motivating question is the all-distinct reciprocal exclusion in [Erdős and Graham, printed p. 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33), [Bloom 301](https://www.erdosproblems.com/301) and [Della Pietra's density question](https://github.com/donalddellapietra/erdos-301-proof#what-this-settles-and-what-it-does-not). The threshold above describes the four-position part of the obstruction to a proof by uniform removal. It is a partial result toward that question.

On 12 December 2026 I checked the [prior-art record](../prior-art.md), [earlier venue refresh](../crossing/README.md), [transfer sources](../transfer/README.md), both permanent branches, issue and PR histories, the source scan, [discussion](https://www.erdosproblems.com/forum/thread/301), [claims](https://www.erdosproblems.com/forum/thread/301/proof-claims), [index](https://erdosproblems.ai/wiki/problems/unit_fractions/E0301) and searches under the problem number, reciprocal-sum-free and unit-fraction-free sets, prime splits, almost perfect matchings, disjoint quadruples and the Cayley cubic. The same-day venue records cover additional indexes including the project search list and formal libraries. Some routes were available only through indexes or saved copies, as detailed in the linked records. I found no prior proof of this threshold or the unrestricted density limit in this bounded check.

The four-term equation is related to the Cayley cubic. Compare the parametrization and point counts of [Heath-Brown](https://arxiv.org/pdf/math/0210333) and the asymptotic in [Zhao, Theorem 1.1](https://arxiv.org/pdf/2611.14226). Counting points by height does not by itself control disjointness of their coordinates. [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00752v1) treat two summands. [Li and Zhang](https://arxiv.org/abs/2612.04037) concern sums to one. For context on the rounding argument see [Pippenger's matching theorem as stated by Alon and Yuster](https://www.cs.tau.ac.il/~nogaa/PDFS/ayhyper2.pdf#page=2). We include the weighted argument with the average degree error used here.

Run `python3 research/erdos-301-density/four/check_four.py` from the repository root. This reuses the CRT and rank routines in [the earlier checker](../transfer/check_transfer.py). It tests the classification on all 64 labeled graphs, constructs 256 exact examples with all choices of the left position, checks 50 active masks and the logarithmic inequalities by rational series bounds, verifies the label and rank claims in all 88 rooted cases on the packing side, and tests 116,928 modular row pairs. These finite checks do not establish the sieve, second moment or limiting arguments.

Developed by OpenAI Codex for Cinna Davis's project. Written proofs and author checks only. No independent review, external refereeing or Lean verification is claimed.

# Source comparison and checks for the ordered partition bound

**12 December 2026.** [Theorem and proof](BATCHES.md) · [Finite check](check_batches.py) · [Claim](https://github.com/1337isnot1337/solved-conjectures/issues/1610#issuecomment-7649566781)

## Scope and sources

[Sudakov, `4, printed pp. 607–608](https://people.math.ethz.ch/~sudakovb/erdos-ramsey-problem.pdf#page=7) proposes an exponential coefficient with a linear exponent in the degeneracy for arbitrary graphs. [Conlon, Fox and Sudakov, Conjecture 2.16, p. 66](https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf#page=19) ask for the corresponding logarithmic order. The ordered partition bound proves cases of each, leaving the unrestricted questions open. The displayed family of recursively joined graphs in the [proof](BATCHES.md#why-2-by-itself-does-not-finish-the-conjecture) limits what one can infer by optimizing that parameter. The [uniform bound](README.md) can still give a better dependence when the position sets require many labels.

This work uses the clique trials and backwards count of [Draganić and Sudakov, v1, `2](https://arxiv.org/pdf/2612.02430v1#page=7), simultaneous control by deleting blocks from [Chen and Lin, v1, Lemma 2.1](https://arxiv.org/pdf/2612.04043v1#page=5) and the neutralized process of [Lee, v2, `4](https://arxiv.org/pdf/1505.04773v2#page=12). The December preprints give the maximum-degree and chromatic bounds respectively. The earlier [core lemma](CORE.md) and [reserve proof](README.md#6-reserving-space-for-vertices-with-few-choices) supply the likelihood and prefix estimates we adapt. The new combination allows arbitrary overlaps of trial positions on edges inside a part, with no global degree cutoff or disjoint reservoirs for the parts.

The SHA-256 values of the Sudakov paper, Chen–Lin v1 and Draganić–Sudakov v1 in that order were

```text
9b927edaba4000cd77db8c0032878d7e5e4617f024b003bc4357c357973aca0a
0901149f7e491030c6b244092afab47a55e47edb6cbeae1cf9895a04be8b3c3e
c7dd9cb3192250fdb60680c3e89b9009a4a3ebcaaa331efbcda4a6e034529db1
```

I used the [earlier venue audit](REVIEW.md#priority-and-provenance) and refreshed searches by author, coefficient, degeneracy, bounded degree, Burr–Erdős, the preprint identifiers, logarithmic order, fractional colouring, clusters and ordered parts. These included the published statements and author pages, arXiv, Semantic Scholar citations, DataCite and other proof registries, [aiXiv](https://aixiv.online/problems/sudakovs-conjecture-on-ramsey-numbers-of-degenerate-graphs), the public repository and formalization catalogues in the earlier audit, Mathlib, the permanent branches and issue and PR histories. The indexed citation responses to Sudakov, Lee, Draganić–Sudakov and Chen–Lin had 29, 58, one and zero records respectively before deduplication. The [Erdős 163](https://www.erdosproblems.com/163) results concern finiteness of the coefficient at fixed degeneracy. I found no earlier general resolution or match for this extension. This was a bounded screen, with some capped results, rate limits on OpenAlex and limited access to Wikipedia and several direct proof links.

## Author audit

1. In the count (5) the union over prefixes is nested. One is free to take the union separately at each witness position. Fixing the outside positions first is essential because they can include smaller indices.
2. Every position set has size $`L`$ even if a vertex is isolated in $`J`$. Inside a part a previously placed neighbour only needs to see positions still to come. At an active round when the vertex is passed over, maximality uses up at least one previously unplaced neighbour.
3. A list from earlier parts is sorted in a fixed order on the named vertices. The adaptive order inside the current part enters only after this list is known. This keeps the input to (10) fixed as a list of vertices.
4. Neutralization changes the draw, with the same scheduling on each common history. A fallback at one step does not switch off any subsequent list or score calculation. The comparison uses the maximum over all neutralized processes. It does not assume independence of the weights.
5. The occupancy calculation controls all hits, even repeats on fallback histories. Every next weight is known before the random draw. The exponential estimate is applied on the original law and *then* intersected with (11). We need no lower bound on the distribution of a draw after conditioning on (11).

## Reproducible finite checks

Run `python3 -I -O -B check_batches.py` in this directory. The small model uses a four-vertex path in three parts, six clique positions and an eight-vertex host. Each palette has three positions. The two adjacent middle vertices have overlapping palettes. Weights one and two are fixed from the earlier history to exercise different orderings. This model tests the trial, probability and occupancy arguments. It omits score exclusions and does not use the asymptotic constants.

There were 146 positive-probability complete image tuples in the ordinary law, with two distinct placement orders and 136 tuples using a fallback. There were 1,183 checks of witness membership on ordinary paths before any fallback. For all 16 neutralization choices, direct summation gives total mass one and the identity

```math
 \mathbb E\frac{2^Y}{\prod_j(1+p_j)}=1
```

where $`p_j`$ is the conditional hit probability at step $`j`$. This is the base-two version of the exponential calculation using the exact conditional moment. The checker also tested joint uniformity of neutralized images and performed 44,173 path likelihood comparisons for one and two further neutralizations.

The numerical checks do not certify the general theorem. The proof is written, with author checks and no independent mathematical review, external refereeing or Lean verification.

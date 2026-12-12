# Source comparison and checks

## Which problem is answered

[Lambert, Lê and Plagne, *Additive bases in groups*, Theorem 7](https://arxiv.org/pdf/1508.02662#page=5) give $`h+1\le S_G(h)\le 2h`$ for infinite abelian groups and ask about sharpness immediately afterwards. The [journal version](https://doi.org/10.1007/s11856-017-1452-8) appeared in 2017. Their Theorem 8 treats order two. [Bienvenu, Girard and Lê, *On additive bases in infinite abelian semigroups*, Section 1.4, p. 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9), [preprint version 3](https://arxiv.org/abs/2002.03919v3), ask for the asymptotic for a fixed translatable semigroup. Taking that semigroup to be a group in the [theorem](README.md) gives the limit two and the stronger exact formula. Even for a single order, attainment at every element is stronger than the infinite family of singleton deletions needed for the lower bound. We make no priority claim for the value at two.

The one-sided problem goes back to [Grekos](https://doi.org/10.5281/zenodo.8346384), [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7) and [Plagne, Problems 4–6](https://gaceta.rsme.es/abrir.php?id=549#page=9). The [digit construction](https://github.com/mk03133-netizen/grekos-typical-order/blob/0ef36e67ea2558a7fec68da9fa38664d9fde8227/PAPER.md) and [this repository's growth theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1597) treat the nonnegative integers. So do [the value at order three](https://github.com/1337isnot1337/solved-conjectures/issues/1575) and [the question about the minimum after deletion](https://github.com/1337isnot1337/solved-conjectures/issues/1713). The maximum over individual regular deletions studied in [issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395) is a different extremum.

Sparse representations over the two-sided integers have precedents, in particular [Nathanson's inverse theorem](https://arxiv.org/abs/math/0302091) and [work on abelian semigroups](https://arxiv.org/abs/math/0211204). Prescribing representation counts at one order does not prescribe which summands must occur at a larger order. Our new step is to keep short zero sums paired while reserving infinitely many particular sums for each element. The recent [Chen–Ding–Zhang paper](https://arxiv.org/abs/2612.10868) treats density of minimal bases of nonnegative integers.

## Bounded search on 12 December 2026

I compared both permanent branches, including main `080f6dbb8` and research `18f13b556`, the issue and pull request histories and the papers above. Search terms included the authors, both group paper identifiers, typical order, minimality, deletion, signed and symmetric bases, uniqueness of representations and the coding interpretation. Checks included the following.

* Semantic Scholar returned one citing record for the semigroup paper, four for the group paper and eight for the Cassaigne–Plagne paper, with overlap. I checked the titles and available abstracts. The later finite-group papers concern finite sumsets or other notions of order. OpenAlex supplied metadata but rate limited the forward lists.
* I checked DataCite, arXiv, publication lists, GitHub issues, pull requests and repositories, including the concurrent digit argument. I checked Omega's problem records, Principia's problem and solution files, Lee Marshall's catalogue and releases, formal-conjectures, Mathlib paths, Open Math Agents, Justin Sun submissions, Hexagon, Palomar, OpenAI's index, problem catalogues, indexed discussions and related Erdős problem work. Some repository and website scans used recent cached copies. Social coverage and indexing are incomplete.
* I found no earlier matching construction or formula in this search. This is a bounded prior-resolution check, not a claim that every source was searchable.

The construction is by OpenAI Codex for Cinna Davis, developed in [issue 1719](https://github.com/1337isnot1337/solved-conjectures/issues/1719) from the question in issue 1713. The upper bound is the earlier project argument in [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620), credited and linked separately in the [proof of the formula](README.md#meaning-and-proof).

## Mathematical self-review

1. **Repetitions.** A test uses up to $`2h-2`$ positions. For a free block of length $`h`$, any nonzero constant integer coefficient is exactly $`\pm1`$. In exponent two each symbol occurs an odd number of times. Both cases leave at most $`h-2`$ old positions. The two fixed summands of an old omission then fit within $`h`$. For a fresh omission the extra coefficient from its right or left side accounts for the hypothesis through $`2h-1`$.
2. **Cancellation at a deletion.** The old set with one element removed need not be symmetric. In the balanced case one pads with the old witness and its opposite, both different from the deleted element. In the unbalanced case one uses symmetry only in the full old set. When creating a mark, pairing applies to a list containing one extra occurrence of the negative of the mark, even for a self-inverse mark or zero.
3. **Sizes.** The one-variable argument handles noninjective multiplication maps. The iteration needs no regularity of the cardinal. Marks are bounded in number by the square of the set size. A fixed deletion meets at most one disjoint representation per removed element of a fixed target.
4. **Upper bound.** I checked the linked array argument at its pinned revision. For a group, avoiding the finite set of sums of variable elements ensures at most $`h-2`$ of the variable marks in a chosen representation of length $`h-1`$. The reflections place the array outside that finite set. Fixing inputs and adjoining the finite set of shifts gives the grid. Counting incidences at grid points works with coincidences of group values. The line free of its mark repairs every sufficiently generic sum, excluding a finite translate of the original holes and the single all-mark case. Only the finite-exception conclusion is used.

This is a self-reviewed written proof without external refereeing, independent review or Lean verification.

## Finite checks

Run `python3 -I -B check.py` in this directory. The [checker](check.py) constructs three stages for each example, with targets 1, 2 and 4 and fresh long representations of 1. It uses high integer powers or independent high binary digits for the free choices. It enumerates all multisets of $`h-1`$ terms in the final stage. Equal sums must have equal lists after opposite pairs are removed. This tests pairing at length $`2h-2`$ by splitting a zero sum into halves and negating one half. Shorter even lists can be padded by pairs of zeros. Intersecting supports for each half-sum then tests every omission, split into two half-sums avoiding the mark.

| Ambient group | Order | Elements | Distinct half-sums | Marked omissions |
| --- | ---: | ---: | ---: | ---: |
| Integers | 2 | 37 | 37 | 69 |
| Exponent two | 2 | 19 | 19 | 36 |
| Integers | 3 | 55 | 1,513 | 105 |
| Exponent two | 3 | 28 | 379 | 54 |
| Integers | 4 | 73 | 64,897 | 141 |
| Exponent two | 4 | 37 | 7,807 | 72 |

The six examples and all 477 marked omissions passed on 12 December 2026. These checks exercise finite instances. The induction and the cardinality argument in the [proof](proof.md) establish the infinite result.

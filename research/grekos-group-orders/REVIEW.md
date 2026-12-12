# Source comparison and checks

## Which problem is answered

[Lambert, Lê and Plagne, *Additive bases in groups*, Theorem 7](https://arxiv.org/pdf/1508.02662#page=5) give $`h+1\le S_G(h)\le 2h`$ for infinite abelian groups and ask about sharpness immediately afterwards. The [journal version](https://doi.org/10.1007/s11856-017-1452-8) appeared in 2017. Their Theorem 8 treats order two. [Bienvenu, Girard and Lê, *On additive bases in infinite abelian semigroups*, Section 1.4, p. 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9), [preprint version 3](https://arxiv.org/abs/2002.03919v3), ask for the asymptotic for a fixed translatable semigroup. The [uniform theorem](uniform.md) gives the limit two for every such semigroup. The [exact theorem](README.md) determines the whole function on every infinite abelian group. Even for a single order, attainment at every element is stronger than the infinite family of singleton deletions needed for the lower bound. We make no priority claim for the value at two.

The one-sided problem goes back to [Grekos](https://doi.org/10.5281/zenodo.8346384), [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7) and [Plagne, Problems 4–6](https://gaceta.rsme.es/abrir.php?id=549#page=9). The [digit construction](https://github.com/mk03133-netizen/grekos-typical-order/blob/0ef36e67ea2558a7fec68da9fa38664d9fde8227/PAPER.md) and [this repository's growth theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1597) treat the nonnegative integers. So do [the value at order three](https://github.com/1337isnot1337/solved-conjectures/issues/1575) and [the question about the minimum after deletion](https://github.com/1337isnot1337/solved-conjectures/issues/1713). The maximum over individual regular deletions studied in [issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395) is a different extremum.

Sparse representations over the two-sided integers have precedents, in particular [Nathanson's inverse theorem](https://arxiv.org/abs/math/0302091) and [work on abelian semigroups](https://arxiv.org/abs/math/0211204). Prescribing representation counts at one order does not prescribe which summands must occur at a larger order. Our new step is to keep short zero sums paired while reserving infinitely many particular sums for each element. The recent [Chen–Ding–Zhang paper](https://arxiv.org/abs/2612.10868) treats density of minimal bases of nonnegative integers.

## Bounded search on 12 December 2026

I compared both permanent branches, including main `080f6dbb8` and research `18f13b556`, the issue and pull request histories and the papers above. Search terms included the authors, both group paper identifiers, typical order, minimality, deletion, signed and symmetric bases, uniqueness of representations and the coding interpretation. Checks included the following.

* Semantic Scholar returned one citing record for the semigroup paper, four for the group paper and eight for the Cassaigne–Plagne paper, with overlap. I checked the titles and available abstracts. The later finite-group papers concern finite sumsets or other notions of order. OpenAlex supplied metadata but rate limited the forward lists.
* I checked DataCite, arXiv, publication lists, GitHub issues, pull requests and repositories, including the concurrent digit argument. I also checked the fixed-exponent bounds on the largest deletion order and the translatable semigroup literature before extending to the uniform limit. I checked Omega's problem records, Principia's problem and solution files, Lee Marshall's catalogue and releases, formal-conjectures, Mathlib paths, Open Math Agents, Justin Sun submissions, Hexagon, Palomar, OpenAI's index, problem catalogues, indexed discussions and related Erdős problem work. Some repository and website scans used recent cached copies. Social coverage and indexing are incomplete.
* I found no earlier matching construction or formula in this search. This is a bounded prior-resolution check, not a claim that every source was searchable.

The two group constructions are by OpenAI Codex for Cinna Davis, developed in [issue 1719](https://github.com/1337isnot1337/solved-conjectures/issues/1719) from the question in issue 1713. The non-group step uses the earlier one-sided results from issues 1575 and 1597. The sharp upper bound is the earlier project argument in [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620), credited and linked separately in the [proof of the formula](README.md#meaning-and-proof).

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

## Exact formula and lifting

The [old uniform estimate](https://github.com/1337isnot1337/solved-conjectures/blob/7fed95ba6234cd1f1cd479a00c00cf2c66f33fa1/research/grekos-group-orders/uniform.md) used an incidence bound and lost a logarithmic term. The [earlier exact result](https://github.com/1337isnot1337/solved-conjectures/blob/7fed95ba6234cd1f1cd479a00c00cf2c66f33fa1/research/grekos-group-orders/sharp.md) used a common summand but required $`p=2`$ or $`p\ge h-2`$. The [new proof](sharp.md) removes that restriction. I rechecked the two primary statements, searches for exact orders, elementary abelian groups and deletion in translatable semigroups, the issue and PR records, and the two catalogues through main `8b9b4119d` and research `c8ad9dba4`. I found no other matching resolution. Issues 1575, 1597 and 1620 concern the one-sided order. The present proof uses their work as follows.

1. **Groups.** A proper drop in cardinality along a chain of integral dilates produces an infinite prime-field quotient. In its basis one can reserve infinitely many generators for the kernel. The construction fixes the countable family of marks before the first step and uses only finitely many other dimensions per step. A finite representation in the limit appears at a finite stage. Only one missed value per mark is needed because of the infinite kernel.
2. **Collision.** On the last block with different coefficients, nonzero differences are constant. The two orientations can have different length budgets. When the residue is one, the old expression for the block sum saves $`p`$ positions per repeated negative term. The positive expression for $`y`$ rules out a deficit of exactly one at any coordinate. Both facts are needed to control the cost of turning the equality into a representation. In the tight case with no block member left over, all negative terms must be marks. Independence of $`y`$ from them supplies a surviving unmarked summand.
3. **Two copies.** At three, the short-word condition is applied after reduction, so it gives multiplicities modulo three even if some old terms coincide. At larger primes in the remaining two-copy case the two words involve too few distinct new atoms to support a discrepancy on an entire earlier block. The edge case $`t=0`$ uses the unequal coefficients one and two. The check on new atoms also covers the equality case $`p=5,H=2`$.
4. **Non-groups.** The [reduction](uniform.md) uses [Proposition 32 of the preprint](https://arxiv.org/abs/2002.03919v3), the [prescribed-order theorem](https://github.com/1337isnot1337/solved-conjectures/tree/5ab5faeeb25c85b70f0e3bec98460e4b4659fbe9/research/grekos-order-growth) and the [order-three theorem](https://github.com/1337isnot1337/solved-conjectures/tree/d0dfefb7253aaadc83c12321c6e687b322dec1f2/research/grekos-typical-order). For the latter I checked the addition of a mark, the selection of the prime and the class, and the cases in the last coverage repair. The extra exclusions on the new tail class are finite before the prime is chosen. For general orders, every covering row has ordinary terms. Both arguments yield an unmarked term for the finite group coordinate at no extra cost. The [sharp upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md) is credited above.

### Finite checks of the new argument

Run `python3 -I -B check_vector.py`. The [length check](check_vector.py) runs over $`2\le H\le24`$ and primes $`3,5,7,11,13`$. It uses the positive-word length test to generate 284 possible forced block parameters. Eight feasible patterns with residue other than $`\pm1`$ are excluded by direct modular division. Of 639,610 residue-one budgets checked, 20,397 reach the bound, each forcing equality in the earlier length test. These counts concern the inequalities alone.

Run `python3 -I -B check_sharp.py`. The [stage check](check_sharp.py) enumerates actual reduced words. For each sum through length $`H`$ it intersects the supports of all its words. Two such sums test the deletion condition through length $`2H`$ since any word can be split in halves. In odd characteristic the check includes **every** nonzero atom. For collisions it records the two shortest distinct words by length, counting ties, and the least cost of a word with an unmarked term, allowing zero padding.

| Prime and order | Block lengths | Distinct sums through $`H`$ at last stage | Collision counts at last stage, by increasing $`t`$ |
| --- | --- | ---: | --- |
| 2, 5 | 5 | 562 | Not applicable |
| 7, 3 | 3 | 36 | 0 |
| 3, 2 | 2 | 6 | 0 |
| 3, 5 | 4, 4 | 1,649 | 15 |
| 3, 6 | 4, 4 | 7,161 | 41, 12 |
| 5, 3 | 2 | 21 | 0 |
| 5, 7 | 6 | 7,891 | 7 |
| 5, 8 | 6 | 30,958 | 8, 1 |

In the second stage at $`p=3,h=6`$, the moved atom is unmarked. Two additional calls to the same `test` function on 12 December 2026 were `test(3, 9, 6, [(0, [1, 1, 2, 2, 3, 4, 5])])` and `test(7, 10, 4, [(0, [1]*6 + [2, 3])])`. The first gave block length six, 98,721 distinct sums and collision counts 1,575, 880 and 176. The second gave block length eight, 496,045 distinct sums and collision counts 10 and 1. All checks passed. They give examples only, with no role in the proof.

## Finite-set extension

The [comparison and growth theorems](sets.md) by OpenAI Codex for Cinna Davis address the generalization on [page 9 before Theorem 10](https://ems.press/content/serial-article-files/37164?nt=1#page=9). Theorem 10 treats pairs. Our comparison holds for every deletion size. The strict inequality holds in unbounded exponent for each fixed size and all large orders, and fails for a density-one set of sizes in bounded exponent at each fixed order. This answers the universal question and leaves individual values open.

### Sources and attribution

* [Nash and Nathanson, Theorem 4](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1985-51.pdf#page=8) count the same multisets when bounding the maximum on the nonnegative integers. We use their count with [Griesmer, Theorem 1.10](https://arxiv.org/pdf/2602.19014#page=5) on upper Banach density and finite Kneser to cover all translatable semigroups. The arbitrary-cardinality hypothesis matters. The preceding Theorem 1.9 in Griesmer concerns countable groups.
* We checked [Theorems 6 and 7](https://ems.press/content/serial-article-files/37164?nt=1#page=7) and [Proposition 30 and the proof of Theorem 7](https://ems.press/content/serial-article-files/37164?nt=1#page=37) in the published semigroup paper against the [preprint](https://arxiv.org/abs/2002.03919v3). The [explicit counterexample](sets.md#the-quotient-lift-at-fixed-order) concerns the general quotient inequality and the upper bound contradicts the fixed-order growth claim. For the other direction of growth, the fixed-size lower bound is valid and we prove it under the weaker hypothesis of unbounded exponent.
* [Klopsch and Lev](https://arxiv.org/abs/0911.2966) study positive diameter in finite abelian groups. The [coefficient estimate](bounded.md#an-estimate-on-coefficient-vectors) gives a sharp leading upper bound in terms of density at fixed exponent. [Lê and Qiu](https://doi.org/10.2140/involve.2025.18.737) study exact and weak orders. Our estimates concern a set before and after a regular deletion.
* On 12 December 2026 I extended the venue checks above with searches for the functions with two arguments, removal of regular subsets, exponent bounds, quotient lifts, errata, and directed diameter in terms of density. I checked DataCite, Hexagon, Palomar, arXiv, indexed literature, the citing records available above, both catalogues through main `8b9b4119d` and research `b4432480c`, and the issue and PR histories. I found no matching resolution or correction in this bounded search. [Issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395) targets the sharper leading constant for single deletions on the nonnegative integers. We make no claim to that constant.

### Self-review and finite checks

1. A finite deletion can supply all terms in only finitely many sums. This saves one degree in the count of translates. The converse lift reserves a free term, including in the block construction. Upper Banach density one gives a translate of a finite pattern. Cofiniteness then needs the original cover once more.
2. The sunflower core can be empty. Its deletion is regular by inclusion. One common translation puts zero in all the remaining bases. Petals need not be singletons. We use the disjointness only to bound the number hit by a fixed representation.
3. In the circle construction the final free term has to be in the semigroup and outside the marks. Compactness leaves finitely many translations to check, so translatability suffices for both requirements.
4. For the entropy estimate the subgroups depend on the law averaged over the past. The copies have independent pasts. The two final coupled sums need only their separate marginal laws. When the least multiplier is smaller than the exponent, the carry term is dealt with in the finite image of multiplication.
5. Run `python3 -I -B check_sets.py`. The [script](check_sets.py) checked all unordered pairs modulo 64, the unique representation of 18 and the order 63 after thirteen deletions, compared with the upper bound 56 upstairs. It also checked the coefficient estimate with zero error in four small spaces, over every set containing zero and every target. The triples (modulus, dimension, number of summands) were (2, 3, 2), (3, 2, 2), (4, 2, 4), (6, 1, 2), with 128, 256, 32,768 and 32 sets respectively. These finite tests are separate from the proof, which allows a positive error and chooses the number of summands accordingly.

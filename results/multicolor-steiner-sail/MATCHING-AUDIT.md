# Audit of the matching and labeling bounds for monochromatic sails

[Result overview](README.md) · [Audit of the first construction](MIXED-AUDIT.md) · [Issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852)

## Scope and prior work

[Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf#page=3) ask for one monochromatic sail in every sufficiently large Steiner triple system, for each fixed number of block colors. See [Sárközy, Problem 1.3](https://real.mtak.hu/162638/1/98.pdf#page=2) and [Gyárfás and Sárközy, Theorem 1.9](https://arxiv.org/pdf/2011.13678). The [two-color theorem](../steiner-triple-system-sail/PROOF.md) and [typical-host theorem](random-systems.md) have different quantifiers. The 45-color examples bound how many copies can be forced over all hosts. The labeling results below require a common labeling or a restriction on the matching labels. The arbitrary-host question for all fixed numbers of colors remains open.

The [earlier audit](MIXED-AUDIT.md) identifies the literature and the matching criterion. A supplementary 12 December 2026 search checked sail, fan, block Ramsey and configuration terminology, the authors, the original papers and the statement numbers, both permanent branches and the issue and pull request history. Searches for fixed-sum and fixed-difference matchings, induced matching products and matching vector constructions turned up related results on different hypotheses. We found no full answer or matching earlier proof of these bounds. The search included Mathlib, formal-conjectures, Principia, the Omega Institute, Lee Marshall's archive, open-math-agents, DataCite, Hexagon, Palomar, the Justin Sun Prize and indexed searches of the other [listed venues](../../docs/prior-art-venues.md). It is a bounded search. Indexing can be incomplete and some citation queries were rate limited.

## Construction and reduction

- [Matching criterion](matchings.md). The forward step puts one pair in each opposite point's matching, counted separately by color. If a point sees both ends in that color and occurs in the matching, linearity supplies three different spokes. In the converse, the cyclic offsets exclude using a cross pair in both directions. Every helper is assigned at most one matching per source group. Every within-group pair has already been used when the final triangle decomposition is applied. The palette can increase in this direction, which is why the equivalence quantifies over *all* fixed palettes.
- [Growing modulus](large-modulus.md). The code distance interval gives a lower bound $`12/25`$ on the circular norm of a second difference. Three failed tests would give a strict upper bound of $`4(3/25)`$. No dyadic score hits an internal endpoint with denominator nine. For the symmetric color, two small terms with the same sign cannot cancel one small term of opposite sign. Two terms from the central interval sum to within $`1/9`$ of one, too close to be offset by a small term. The other cases stay away from integers by the stated endpoint inequalities.
- The extra bit puts both matched scores in the same half of the unsimplified range. This justifies the average on the circle without a division in a ring of even characteristic. The matching retains the particular interval even for the disconnected color. Its extra information is charged in the cost of 30 labels per choice of the two sums. The asymptotic cost stays below the capacity of 32 helper groups. The [earlier completion](mixed-fields.md#from-pairs-to-blocks-at-every-large-admissible-order) applies without requiring the cells to have identical sizes.

## Lower bounds and their limitations

- [Common abelian labels](common-labels.md). The four-step walks are counted for one fixed pair per difference. Each ordered value tuple determines its alternating difference, which bounds the difference set even when the labels lie in an infinite group. The shifts in the density Hales–Jewett application are bounded sums of differences independently of the word length. For a fixed line one free increment is recovered with coefficient one. In the subsequent induction, the first differing position has coefficient of absolute value one, including for sums. Keeping the earlier thresholds fixed makes the final substitution valid even if the bounds at later positions are very large.
- [Tuple records](tuple-records.md). The tuple extension records the matching of every earlier pair. The second tuple's last vertex recovers its other vertices and also belongs to the matchings on its earlier pairs. Appending it is injective before deleting exceptional outputs. The exponent loss in the collision count is smaller than each deletion exponent. The formula $`(x^{-1}y)^{-1}(x^{-1}z)=y^{-1}z`$ needs no commutativity. Grouping the surviving pairs by opposite point, color and unoriented difference costs at most $tW$ matchings. Deleting blocks meeting a maximal packing loses at most a constant times $`n^{2-\epsilon}`$ pairs under the small-packing hypothesis.
- [Induced products](induced-products.md). A transversal gives at most three bad pairs with its center. Each retained pair of centers has a color in the chosen palette. Testing the coordinate of that color excludes an edge on the other matching's endpoint set. The conditional bound on induced matchings is an open hypothesis. Sublinear degrees alone cannot justify deleting a color while retaining a polynomial-size set of centers.

The power bound allows superlinear matching cost but requires few triangle values and a polynomially small missing fraction. The common abelian theorem instead permits both arithmetic types and any vanishing missing fraction at linear cost. The exceptional-host construction changes labelings with the selected test. The conclusions are compatible.

## Reproduction and credit

Run the three additional scripts from the repository root.

```sh
python3 -I -B results/multicolor-steiner-sail/check_modulus.py
python3 -I -B results/multicolor-steiner-sail/check_common_labels.py
python3 -I -B results/multicolor-steiner-sail/check_products.py
```

[Moduli](check_modulus.py) tests the score intervals, bit rule, translations and a small matching partition. [Common labels](check_common_labels.py) tests the substitutions and antichains. [Products](check_products.py) tests 12,144 ordered triples of distinct elements in the permutation group on four symbols, 380 eligible Fano colorings with palettes, a bipartite product and two tuple enumerations. These finite checks do not establish the asymptotic estimates.

The [matching reduction](https://github.com/1337isnot1337/solved-conjectures/blob/f5ba79097851bae9175beb08f7ac5ca2fc93abed/research/multicolor-steiner-sail/matchings.md) and [new bounds and checks](https://github.com/1337isnot1337/solved-conjectures/tree/8374322c9294539ec37dbcfcd839f6bc67de326a/research/multicolor-steiner-sail) originated on research. Cinna Davis with OpenAI Codex. Author checks under the [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent mathematical review, refereeing or Lean verification claimed.

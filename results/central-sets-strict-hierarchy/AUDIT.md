# Scope and checks for the four central sets conclusions

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3308

## Exact questions

Dibyendu De, Neil Hindman and Dona Strauss, [*A new and stronger central sets theorem*](https://doi.org/10.4064/fm199-2-5), Fundamenta Mathematicae 199 (2008), 155–175. Their [Question 2.9](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=11) asks whether the three conclusions below can differ in a commutative semigroup. Their [Question 4.5](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=20) asks for a separation in a countable semigroup. The numbers in the first column are the conditions of our theorem.

| Choice of sequences | Commutative version | General semigroup version |
| --- | --- | --- |
| 1. One fixed column from a finite list | [Theorem 2.4](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=7) | [Theorem 4.1](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=18) |
| 2. A varying column from a finite list | [Theorem 1.4](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=2) | [Theorem 4.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=18) |
| 3. Any of the first $`n`$ columns at step $`n`$ | [Theorem 1.6](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=3) | [Theorem 3.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=11) |
| 4. Choices on all finite sets of sequences at once | [Theorem 2.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=5) | [Corollary 3.10](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=17) |

Question 2.9 concerns rows 2–4. Row 1 is also relevant to Question 4.5. In additive notation the general versions allow a shift split into pieces and several ordered blocks at a step. We can add the pieces and take the union of the blocks. Our witnesses also work in the other direction, since one block with two positive shift pieces suffices. The [earlier separation on the reals](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=10) concerns rows 1 and 2. The [free semigroup constructions](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=18) use uncountable alphabets.

Sayan Goswami, Lorenzo Luperi Baglini and Sourav Kanti Patra, [*Polynomial extension of the Stronger Central Sets Theorem*](https://doi.org/10.37236/11556), Electronic Journal of Combinatorics 30(4) (2023), P4.36. [Question 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=12) compares the [Polynomial Central Sets Theorem on page 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=3) with [Theorem 11 on page 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=7). These are the polynomial versions of rows 1 and 4 on the positive integers. Each polynomial acts once on the sum over the chosen steps. The question concerns the strength of the conclusions as properties of a subset. All four conclusions hold for central sets. The [preprint, Theorem 1.6](https://arxiv.org/pdf/2209.10253#page=3) uses a different formulation involving licit R-families. We answer the published comparison without asserting a separation for arbitrary R-families.

## Checks on the constructions

For each separation a subset of the positive integers passes the weaker condition for arbitrary integer inputs and integer polynomials with constant term zero. Failure of the next condition uses positive sequences and the identity polynomial even if shifts are arbitrary integers. There is no reliance on whether the polynomial convention includes the zero polynomial.

* In the first two examples, nonequalities between expressions at zero are preserved by taking a finite sum in the unused tail of the array. The alternating sum uses one more disjoint block than the degree of a product polynomial. Successive intervals are disjoint and ordered, with gaps allowed. Equality after adding a row therefore forces equality of the corresponding earlier outputs. The labels allow only a bounded number of new values above a fixed earlier output.
* For a putative mixed finite list in the first set, varying one letter forces the entire word cube into one interval. The first step size bounds the possible tree numbers by divisibility. Thus the number of colors in Hales–Jewett is independent of the length of the words. In the second set, van der Waerden's theorem turns the bounds per label into a bound per tree. Fixing one nonzero overlap distance again leaves only finitely many trees, apart from finitely many points.
* In the countable construction the polynomial index is bounded by the minimum selected row. This keeps every nonempty initial truncation valid. A large new difference can obstruct at most one binary prefix of a specified length. A sufficiently large power of four ensures that all other differences are inherited or fall in gaps between allowed sums.
* For simultaneous choices, a chain extending any prescribed finite set of representations gives arbitrarily far translates by a multiple of any modulus. An infinite sequence of distinct ancestors at fixed depth gives an impossible number of residues. After fixing a path, factorial divisibility recovers every single output as an actual integer on the path. Its forbidden differences contradict the two-column test.

## Independent internal readings

One Codex reader checked both proofs and the statements in both journal papers. This included the polynomial nonequalities, bounded label counts, the two progression arguments, truncation, prefix exclusions, the common path and recovery from congruences. A Claude reader independently checked the complete countable construction against the four conditions as stated, including the case that the translating node itself has the specified depth.

The first proof has SHA-256 `c7ed20a750a1bfcfe60c083b46229ed9057ecf80994f1b56f8e4f66d2f375a64`. Both readers checked the original countable proof, SHA-256 `544f9dafe39fac1fee2cf8b50d5ef3c5e3e9a5e22f0f9077fce78b0e289e74de`, and confirmed the final version, SHA-256 `22310a2b21b1a216294625d916c4e7aab5155933efe8d84590abf9f18ef52ec5`. The two changes make explicit the positive J-set shift and the passage to distinct ancestors.

Another Claude reader independently checked the entire first proof, the three questions, and Theorems 1.4, 1.6 and 2.2 of De, Hindman and Strauss. This included the correction for signed columns, both label bounds, the simultaneous enumeration and both uses of divisibility.

These internal mathematical readings on 27 December 2026 found no gap. There is no computer calculation in either proof. No external referee report is claimed. A [Lean proof](FORMALIZATION.md) was added later.

## Search for prior work

We checked both question papers, the authors' earlier or preprint versions, and follow-up literature. [Hindman and Strauss on sets satisfying the theorem](https://doi.org/10.1007/s00233-009-9179-4) study smallness in terms of density. Their [characterization of C-sets](https://nyjm.albany.edu/j/2009/15-21.pdf) concerns the simultaneous conclusion. [Debnath](https://arxiv.org/abs/2602.03736) gives a combinatorial approach to the stronger theorem. [Goswami and Patra](https://arxiv.org/abs/2405.07296) give multidimensional results, and [Debnath, Goswami and Liu](https://arxiv.org/abs/2506.00369) study addition and multiplication. These are different from distinguishing the strengths on arbitrary sets under addition alone.

We searched by author, title, DOI, arXiv identifier, question numbers and combinations of *central sets theorem*, *strongly rich*, *rich sets*, *countable semigroup*, *commutative*, *stronger*, *equivalence*, *strictness* and *polynomial extension*. We checked the two repository branches, active work, open and closed issues and pull requests, other public repositories, web and arXiv searches, and citation records in Semantic Scholar, OpenCitations, Crossref and OpenAlex. We also checked the OpenAI manuscript index, Hexagon, Palomar and catalogues in the [prior work guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including the formalization libraries. Formal equivalences between formulations of the simultaneous conclusion concern the same row of the table.

Some citation queries were rate limited, a DataCite query timed out and the Conjectures.io results page was inaccessible directly. No earlier resolution emerged from the sources checked on 27 December 2026. This search does not establish priority.

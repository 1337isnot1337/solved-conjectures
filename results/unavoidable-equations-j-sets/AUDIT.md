# Sources and checks for the equation criterion

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3331

## Questions and conventions

Sayan Goswami, Lorenzo Luperi Baglini and Sourav Kanti Patra, [*Polynomial extension of the Stronger Central Sets Theorem*](https://doi.org/10.37236/11556), Electronic Journal of Combinatorics 30(4) (2023), P4.36. We use the journal numbering.

| Journal | [Preprint](https://arxiv.org/abs/2209.10253) | Question | Answer |
| --- | --- | --- | --- |
| [20](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=11) | 4.4 | Can a J-set fail to be a polynomial J-set? | Yes, even a combinatorially rich C-set can. |
| [21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=11) | 4.5 | Are all J-sets PP-rich? | No, the same example misses a three-polynomial test. |
| [22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=12) | 4.6 | Are PP-rich sets polynomial J-sets? | No, a PP-rich set can fail a linear test with two columns. |

[Pages 2 and 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=2) specify the polynomials, [Definition 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=4) uses arbitrary sequences, and [Definition 18](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10) requires a translated polynomial progression for each finite test. The coefficients are nonnegative integers and the constant term is zero. Since the maps go from positive integers to positive integers, our proof works with the zero polynomial omitted. It also proves the conclusions if the zero polynomial is included. The positive implication uses a common polynomial added to every entry of the test. The avoiding construction handles even signed coefficients and inputs.

The assertion following [Definition 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=6) includes all C-sets among polynomial C-sets. Its C-set part is false. The idempotent in Section 7 of the proof, for the parabola and degree one, consists entirely of J-sets. One of its members fails to be PP-rich. It cannot belong to any ultrafilter consisting entirely of polynomial J-sets. The reverse inclusion follows directly by taking the identity polynomial. The assertion for central sets is unaffected.

## The older example

The question paper cites [Hindman and Johnson, Lemma 4.3](https://math.colgate.edu/~integers/a2intproc11/a2intproc11.pdf#page=16) for a set containing arbitrarily long arithmetic progressions while failing the J-set condition. That example itself fails to be PP-rich. The set consists of disjoint blocks
```math
 B_n=\{2^{2n}+m2^n+1:1\le m\lt n\}.
```
PP-richness would give progressions $`b,b+t,b+2t`$ and $`b,b+t^2,b+2t^2`$ with $`t\ge1`$. Use the test $`X,2X,3X,X+X^2,X+2X^2`$. By [their Lemma 4.2](https://math.colgate.edu/~integers/a2intproc11/a2intproc11.pdf#page=15), both progressions would lie in the block containing $`b`$. Then $`t\ge2^n`$, whereas the block has diameter less than $`2^{2n}`$. The second progression cannot fit.

## Proof checks

* The curve condition concerns tuples with at least two distinct entries. It allows coincidences among the remaining coordinates. We make no classification of solutions with every coordinate distinct.
* In Lemma 1 the labels stay fixed on a finite family of unions. The alternating difference recovers the value at zero. Equality of two successive spaces of translates then gives invariance under one translation. Its singleton block certifies a nonzero polynomial tuple.
* Lemma 2 applies [Bergelson, Johnson and Moreira, Definition 2.8 and Theorem 2.11](https://arxiv.org/pdf/1501.02408#page=8) to countable groups of formal expressions. The number of rows is bounded before any array is supplied. Distinct expressions that evaluate to the same integer receive the same color.
* The modulus controls mixed tuples from two stages. The simultaneous test in Section 6 works even when different color classes fail at different tests. For the second example, the gap used for a given polynomial family is chosen after its degrees and coefficients are fixed. We use [Theorem 19](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10) for finite colorings of PP-rich sets.

Two other Codex readers independently checked the entire proof and compared the journal statements and the finite polynomial theorem with the cited sources. They read SHA-256 `76f268ccbb3859cfa5f4cb4d7d8055c967b87338236be38a20decf707beae0ff`. The revision specifies the zero polynomial convention, clarifies the disjoint subintervals in Section 6 and adjusts mathematical typesetting. Both readers compared the revision and confirmed their verdict for SHA-256 `0232059e6ae38efe8cb796645e198690748ba3f3c1d02d30f1d5b70457136009`. Neither found a mathematical gap. These were internal readings. They involved no computation, Lean verification or external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## Prior work

The [partition questions](https://github.com/1337isnot1337/solved-conjectures/issues/3272) address finite colorings and decompositions of a polynomial J-set. The [four central sets conclusions](https://github.com/1337isnot1337/solved-conjectures/issues/3308) vary the allowed choices of input sequences. Neither asks which equations are unavoidable. The same applies to [Zhang's questions on infinite partitions](https://arxiv.org/abs/2501.11334). Related work on [several variables](https://arxiv.org/abs/2405.07296), [products of CR sets](https://doi.org/10.1007/s00233-024-10449-3) and [partial semigroups](https://arxiv.org/abs/2307.01096) concerns different implications.

We searched by title, author names, DOI, preprint identifier, both sets of question numbers and combinations of *PP-rich*, *J-set*, *combinatorially rich*, *polynomial progressions*, *C-set*, *counterexample*, *avoidance* and *translation-invariant equations*. We checked the two branches, issues and pull requests, public repositories, web and arXiv results, DataCite, Crossref, OpenAlex, OpenCitations and Semantic Scholar. We also checked the [prior work venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including the public theorem and formalization catalogues, the OpenAI manuscript index, Hexagon and Palomar.

Some citation searches were rate limited, and Conjectures.io was inaccessible directly. A retry of the DataCite and GitHub code searches succeeded. No previous answer to these comparisons was found as of 27 December 2026. This search cannot establish priority.

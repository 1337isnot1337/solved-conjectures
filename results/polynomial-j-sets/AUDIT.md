# Scope and checks for partitions of polynomial J-sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3272

## Exact questions

Sayan Goswami, Lorenzo Luperi Baglini and Sourav Kanti Patra, [*Polynomial extension of the Stronger Central Sets Theorem*](https://doi.org/10.37236/11556), Electronic Journal of Combinatorics 30(4) (2023), P4.36. See the [coefficient convention on pages 2–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=3), [Definition 3 on page 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=4) and [Question 17 on page 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10). The [preprint](https://arxiv.org/abs/2209.10253) numbers the question 4.1.

Strong partition regularity asks for a $`J_p`$ cell in every finite coloring of every $`J_p`$-set. For the ambient positive integers alone the conclusion follows from [Corollary 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=5), since some cell has positive upper Banach density. Theorem 19 concerns PP-rich sets, where the argument of the polynomials can be chosen freely. Question 17 prescribes finite sums of given sequences. In both conventions each polynomial is univariate, evaluated separately on each input. Allowing arbitrary polynomials jointly in several sums would change the question.

Teng Zhang, [*On partition and almost disjoint properties of combinatorial notions*](https://arxiv.org/abs/2501.11334), [Question 5.10](https://arxiv.org/pdf/2501.11334#page=16). The [assumptions on page 11](https://arxiv.org/pdf/2501.11334#page=11) exclude zero from the commutative cancellative semigroup $`S`$ and require its difference group $`D`$ to be an integral domain under a given multiplication. [Definition 4.4](https://arxiv.org/pdf/2501.11334#page=12) uses polynomials in $`D[X]`$ vanishing at zero. In particular, for $`S=\mathbb N`$ the coefficients may be signed. Zhang uses the term partition regularity for the coloring property on every member of the family. The other two properties are the disjoint and almost disjoint conclusions of the preceding results, with [almost disjointness as on page 2](https://arxiv.org/pdf/2501.11334#page=2).

The proof in the positive integers builds a set passing the signed tests, while its two cells fail even a nonnegative test. The uncountable example rules out both general transfers. Each $`J_p`$-subset there has cardinality $`\aleph_2`$ because it meets all the pairwise disjoint $`D_\xi`$. No assumption on the continuum is needed. The countable conclusion is positive and gives the maximum possible number of almost disjoint subsets.

## Mathematical checks

The [finite unions theorem, Baumgartner, Theorem 2](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1), is applied only to finite colorings of nonempty finite index sets. Taking sums over disjoint blocks preserves all test identities. The stable-span argument minimizes degree over all tails, so taking a difference in one block direction still gives a polynomial covered by the minimum. Linear forms are coordinates on this span. All identifications of equal labels persist on it.

In the splitting proof, Lemma 3 of the coloring proof is applied to the first three values on each side. The cubic fourth value is then a polynomial in the same linear form. The two projected steps use disjoint subfamilies of the same sparse finite-sums set. They cannot use a common direction. For the type comparison, any unused variables, including those that cancel when the outer polynomial is evaluated, can be given fresh names. The critical values depend only on the two coefficient lists and their finite matching. The argument works in characteristic zero, as required for the particular counterexample.

The countable proof uses [Zhang, Theorem 4.3](https://arxiv.org/pdf/2501.11334#page=12) for piecewise syndetic sets. For completeness, every finite coloring of a commutative semigroup has a piecewise syndetic cell. Start with a thick union of cells. If a cell $`C`$ in the union is not piecewise syndetic, for every nonempty finite $`F\subseteq S`$ the set $`\bigcup_{f\in F}(-f+C)`$ is not thick, where $`-f+C=\{x:f+x\in C\}`$. There is then a finite nonempty $`G`$ no translate of which lies in that union. First translate $`F+G`$ into the thick union of cells. Some member of the translated $`G`$ avoids $`\bigcup_{f\in F}(-f+C)`$, and adding it to $`F`$ avoids $`C`$. Thus removing $`C`$ leaves a thick union. Repeat until a piecewise syndetic cell is found.

## Independent internal readings

A Codex reader checked the full coloring proof, SHA-256 `832bf2eaaa1b8aae4f2d3135b4f35201b245af29e58db46e0be5d9377fb412ab`, against both versions of the coloring question. This included the tail argument, the degree cases, the sparse sequence, the gluing at zero and the two ordinary J-set conclusions.

A different Codex reader and a Claude reader independently checked the entire splitting proof, SHA-256 `c85864fe80d9bc548559ec52ca193100d8ded004e5143367e8bb9dba458d6483`, and Lemmas 1–3 of the coloring proof. Both checked the source conventions, matching of variables, count of critical values, support bound, scalar extension, derivative argument, cardinal obstruction and countable construction.

To keep GitHub from duplicating a backslash, we joined two lines of display (2) in the splitting proof. The published file has SHA-256 `ecdbea77486ebd6880ff582c48f940a2ff3b6d8be794154a75dcdb1b023f0a34`. Restoring that one newline recovers the independently checked file byte for byte.

These readings on 27 December 2026 found no mathematical gap. The arguments use no computer calculation. No external refereeing is claimed. The [Lean formalization](FORMALIZATION.md) was added later.

## Search for earlier solutions

The journal paper and preprint above, Zhang's paper and its references distinguish polynomial J-sets from ordinary J-sets, polynomial C-sets and PP-rich sets. We checked for follow-ups via OpenCitations, Semantic Scholar, Crossref, OpenAlex metadata, DataCite, web searches and the arXiv literature index. Related records include [multidimensional central sets](https://doi.org/10.2298/FIL2506091P), [central sets near zero](https://arxiv.org/abs/2403.03892), [Cartesian products of CR sets](https://doi.org/10.1007/s00233-024-10449-3) and [Zhang's later work on ordinary C-sets and J-sets in noncommutative semigroups](https://doi.org/10.1007/s00233-025-10596-1). For the last of these we checked bibliographic and citation records, including its reference to the preprint posing Question 5.10. We could not inspect its full published text.

We searched by author, title, DOI, arXiv number, question number and combinations of *polynomial J-set*, *Jp-set*, *PP-rich*, *strong partition regularity*, *central sets*, *almost disjoint* and *uncountable*. On 27 December 2026 we checked the two repository branches, open and closed issues and pull requests, active work, public repositories, Hexagon, Palomar, the OpenAI manuscript index and public catalogues in the [prior work guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md). These included Omega, Principia Math, Mathlib, Formal Conjectures, Open Math Agents and the Justin Sun Prize. Some direct citation searches were rate limited, and the Conjectures.io results page did not load directly. We found no earlier answer in the material checked. This search does not establish priority.

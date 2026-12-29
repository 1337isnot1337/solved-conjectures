# Sources and checks for matrix preimages of large sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3218

## What was asked

Neil Hindman and Dona Strauss, [*Image partition regular matrices and concepts of largeness*](https://nyjm.albany.edu/j/2020/26-12p.pdf), New York Journal of Mathematics **26** (2020), 230–260, study the entire set of positive integer vectors $`x`$ satisfying $`Ax\in C^u`$. In the [paragraph immediately before Question 4.11](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=26), p. 255, they ask which of three inheritance results need full row rank.

* [Theorem 4.2](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=20) assumes a rational matrix that is image partition regular over $`\mathbb N`$ and has full row rank. We remove the rank condition both for D-sets and for quasi-central sets. Image partition regularity is necessary in each case.
* [Theorem 4.3](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=21) also assumes nonnegative entries. For strong centrality, full row rank is necessary **after equal rows are identified**. Nonnegativity is necessary too. Together these conditions suffice, without assuming image partition regularity. This also addresses the strong centrality part of the discussion before Theorem 4.10.
* [Question 4.11](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=26) itself asks about **quasi-centrality** for the rows $`x,y,x+y`$. The symbol $`D`$ there names a specific quasi-central set from [Hindman, Maleki and Strauss, Definition 4.1](https://doi.org/10.1006/jcta.1996.0048). The answer is yes for every quasi-central set. Our negative result for strong centrality uses a different set.

We use the conventions in [Definition 2.5](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=6). The D-set hypothesis includes an idempotent. Positive upper Banach density alone cannot replace it in the Schur example, since the odd numbers contain no such triple. The same example is piecewise syndetic.

## Checks on the proofs

**Finite matrices.** [Hindman, Leader and Strauss, Theorem 2.2(c) and (e)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6) permit the choice of the first entries matrix and the successive addition of scaled coordinate rows. The extra diagonal block forces the representing input to depend linearly on the parameters. Its integrality follows by taking unit differences. Appending the columns of $`dA`$ then gives a full grid in the input space. The last step needs no independence of the original rows.

**D-sets.** The density and ordinary Hales–Jewett theorems are used in the forms given by [D. H. J. Polymath, Section 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf#page=2). In (6) the length of the words is fixed before choosing the subsums, so the lower bound is uniform. One subsequence works for all finite lists of shifts. Only finitely many shifts are needed at once when passing to a product box. For the density criterion in the proof of (3), zero upper Banach density sets form an ideal by finite subadditivity. The complements of all of them and any given positive density set therefore extend together to an ultrafilter in $`\Delta_m`$.

**Quasi-central sets.** The translation in (7) is chosen large enough for every signed subword shift. In (8) all first-coordinate row images remain in the same compact minimal left ideal. This permits taking the limit even though the union of the minimal left ideals need not be closed. The other coordinates are evaluated directly at a point of the smallest ideal. The common tuple belongs to the image semigroup, allowing a single lift of all the rows.

**Strong centrality.** Every fixed shift changes the interval selector only in clusters of bounded length whose gaps grow without bound. Such a difference cannot belong to any point of the smallest ideal. Both signs of an irrational rotation are available to idempotents in each minimal left ideal. The thick set of bad boxes imposes no integrality condition. Integrality enters only at its intersection with the supposed preimage. In the converse direction the integer right inverse up to scale can have negative entries. Adding the chosen idempotent on positive inputs restores positivity and retains the prescribed minimal left ideal.

## Independent internal readings

Three independent internal readers, two Codex and one Claude, checked the complete D-set and quasi-central argument, SHA-256 `b672fa113f1325f8983dd1ae888aa62a1832cee6040165b0f6e2649594dfe0b3`. All three checked the finite matrix reduction against the cited theorem. Two also compared the statements with Theorem 4.2 and Question 4.11. They checked uniformity of the density bound, signed shifts, the compact ideal in (8), the lift and the preservation of both box criteria.

One of the two Codex readers also checked the full strong centrality argument, SHA-256 `b2f1aba227d784e64c0d748085b7ddaf5b659d7f935b51bb60f5f00c38c9f658`, against Theorem 4.3 and the rank paragraph. The reading included both signs, separation across scales, the integer contradiction, clearing denominators and the lift in the prescribed left ideal.

These written readings on 27 December 2026 found no gap. The arguments use no computational certificate. They have no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## Search for earlier answers

The sequel by Hindman and Strauss, [*Image partition regular matrices and concepts of largeness, II*](https://topology.nipissingu.ca/tp/reprints/v61/tp61003p1.pdf), Topology Proceedings **61** (2023), 49–76, discusses further notions of largeness. Its [Theorem 5.5](https://www.nhindman.us/research/largeiprpost.pdf#page=16) still cites the rank assumption in Theorem 4.2 of the first paper. Our conclusions here concern the three unshifted properties above. The sequel’s translated properties have separate definitions.

Other related work includes [a combinatorial approach to preservation of largeness](https://arxiv.org/abs/2008.06501), [a study of combinatorially rich sets](https://arxiv.org/abs/2402.14732) and [preservation near zero over the reals](https://arxiv.org/abs/2512.02596). They concern other hypotheses, notions of largeness or ambient semigroups.

On 27 December 2026 we searched the title, the authors’ names, Question 4.11, the example of Schur pairs, and combinations of *image partition regular*, *rank*, *quasi-central*, *quasicentral*, *strongly central*, *D-set*, *preimage* and *largeness*. The search covered web and arXiv results, DataCite, GitHub, Hexagon and Palomar, and searches of public catalogues in the [venue guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including Omega, Principia Math, Mathlib, Formal Conjectures, Open Math Agents and the Justin Sun Prize. The OpenAI manuscript index entry about Hindman concerns finite sums and products. Direct citation queries to OpenAlex and Semantic Scholar were rate limited.

We checked both repository branches, issue and pull request searches and active claims. The earlier work on initial sums and on infinite image partition regular systems concerns different questions. We found no earlier resolution of the rank problem or of Question 4.11. These searches cannot establish priority.

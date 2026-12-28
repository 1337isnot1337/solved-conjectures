# Sources and checks for splitting rich sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3387

## The three questions

Teng Zhang, [*On partition and almost disjoint properties of combinatorial notions*](https://arxiv.org/abs/2501.11334), 20 January 2025. We use the paper's [definition of almost disjointness](https://arxiv.org/pdf/2501.11334#page=2), including the size requirement for each member. The proofs use choice.

* [Question 3.3, page 11](https://arxiv.org/pdf/2501.11334#page=11) asks whether disjoint and almost disjoint families of combinatorially rich sets exist at the cardinality of the ambient infinite semigroup. [Theorem 3.2](https://arxiv.org/pdf/2501.11334#page=10) treats the positive integers. The question says “infinite semigroup” while [Definition 1.2](https://arxiv.org/pdf/2501.11334#page=3) assumes commutativity. Our counterexample to both unrestricted assertions is commutative. The positive theorems and the optimum in (3) are for the commutative definition.
* [Questions 5.8 and 5.9, page 16](https://arxiv.org/pdf/2501.11334#page=16) ask about PP-rich sets. A finite coloring must have a rich cell. One can also choose a partition into as many rich sets as the ambient cardinal and realize the corresponding almost disjoint families. These statements are for the standing [assumptions on page 11](https://arxiv.org/pdf/2501.11334#page=11) and [Definition 5.4](https://arxiv.org/pdf/2501.11334#page=14). The semigroup omits zero and its difference group is equipped with multiplication making it an integral domain.
* [Theorem 5.7](https://arxiv.org/pdf/2501.11334#page=15) gives the two splitting statements over the positive integers. The cardinality observation following Theorem 5.6 already covers singular cardinals when multiplication off zero is cancellative. The short ratio argument in our proof is included for completeness.
* [Question 5.10](https://arxiv.org/pdf/2501.11334#page=16) concerns polynomial J-sets. That question was [treated separately](https://github.com/1337isnot1337/solved-conjectures/issues/3272). The PP test uses a freely chosen argument. The polynomial J-set test requires arguments coming from the same finite index set in several given sequences.

## Inputs and related results

For finite colorings of PP-rich sets over the positive integers see Goswami, Luperi Baglini and Patra, [*Polynomial extension of the Stronger Central Sets Theorem*](https://doi.org/10.37236/11556), [Theorem 19](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10). The finite pattern result used here is [Bergelson, Johnson and Moreira, Theorem 2.11](https://arxiv.org/pdf/1501.02408#page=8). Their groups in this application are the integers and a finitely generated group of formal polynomials. They stay countable when the coefficient domain is uncountable.

Zhang's [earlier work on large subsets](https://doi.org/10.1017/jsl.2023.102) and [subsequent paper on C-sets and J-sets](https://doi.org/10.1007/s00233-025-10596-1) concern other largeness conditions. The [matrix criterion](https://github.com/1337isnot1337/solved-conjectures/issues/3373) concerns preserving richness under systems of linear forms. The [polynomial equation criterion](https://github.com/1337isnot1337/solved-conjectures/issues/3331) concerns the existence of patterns.

## Checks

* In the CR proof, the forbidden equality in (2) follows by rearrangement. Cancelling a common summand would require a stronger assumption. Translating each row into one small thick subsemigroup reduces the number of arrays without changing the set of outputs.
* At countable cofinality a countable union of sets smaller than the optimum can have its full size. Section 6 uses successive stages instead. At a stage of size $`\sigma_n`$ each constructed set needs only $`\mu`$ finite witnesses, so the next stage can avoid them all. Section 7 gives sets where no single two-column row bound works throughout any maximum family.
* In the PP proof, the finite list of monomials suffices because the formal substitution is $`X\mapsto nX`$. The pulled-back coloring assigns the same color to coincident evaluations. The second split uses that removing fewer than $`\kappa`$ points leaves a PP-rich set.
* For either almost disjoint construction, a common second index accounts for at most one finite witness in each chosen set. This keeps intersections small without assuming a regular cardinal.

| File | SHA-256 |
| --- | --- |
| `PROOF.md` | `3858d0bc7d4fef61ed52a04b52a0dc85b650c439ce4aa6eb04aa18f718da024c` |
| `POLYNOMIALS.md` | `cf1e0e07fdae54f262703bcd2400c394f11888e0a59b527ca70046a42994a643` |

Two independent Codex readers checked the original proofs of all three answers, including the assumptions and the cited finite pattern result. Both also checked the optimum (3) and the examples in Sections 6–7 on SHA-256 `4e870393ed8c873f68c0d5e814cf204bb393116ba1a1d69be9a715d466c3023f`. The only subsequent change to that file moved the line separator in (3) to the start of the following source line. The two versions agree byte for byte after whitespace removal. The PP proof is unchanged. These are static internal readings. Neither paper has an external referee report. A [Lean proof](FORMALIZATION.md) of both was added later.

## Literature and repository search

We checked the title, author, identifier and question numbers, with combinations of *CR-set*, *combinatorially rich*, *PP-rich*, *disjoint*, *almost disjoint*, *partition regularity*, *uncountable*, *thick set*, *cardinal* and *semigroup*. We looked at both repository branches, issues and pull requests, the [prior work venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), public web and arXiv results, DataCite, OpenCitations, OpenAlex, Semantic Scholar, public proof and problem catalogues, Hexagon and Palomar.

The public [listing for Question 5.8](https://www.emergentmind.com/open-problems/pp-rich-sets-partition-regularity-uncountable-semigroups) points to Zhang's problem. We based the statements on the primary source. Several citation requests were rate limited and access to Conjectures.io was incomplete. We found no earlier resolution of these questions as of 27 December 2026. The searches cannot establish priority.

# Sources and checks for the questions of Holleben

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3623](https://github.com/1337isnot1337/solved-conjectures/issues/3623)

A Claude session found and wrote the proofs for Cinna Davis’s project.

## The questions

The source is [Holleben, *Lefschetz properties of squarefree monomial ideals via Rees algebras*](https://arxiv.org/abs/2404.12471), version 1 of 18 April 2024, Section 8.

| Statement in the paper | Status |
| --- | --- |
| [Question 8.1](https://arxiv.org/pdf/2404.12471#page=20), second symbolic defects for forests | **yes**, Theorem 1, for all bipartite graphs |
| [Question 8.2](https://arxiv.org/pdf/2404.12471#page=20), unimodality for fixed $`m`$ | not treated |
| [Question 8.3](https://arxiv.org/pdf/2404.12471#page=20), asymptotic quasi-unimodality | **no**, Theorem 2 |
| [Question 8.4](https://arxiv.org/pdf/2404.12471#page=20), strong Lefschetz property of pure simplicial forests | **yes**, Theorem 3 |
| [Question 8.5](https://arxiv.org/pdf/2404.12471#page=21), sums and unimodality of mixed Eulerian numbers | not treated |

The coefficient of $`t^{k+1}`$ in $`\mu_m(\Delta,t)`$ belongs to the faces with $`k`$ elements, as in [Definition 6.4](https://arxiv.org/pdf/2404.12471#page=15) with $`i=k-1`$. The paper calls a sequence unimodal if it increases weakly up to some place and then decreases weakly. In Theorem 2 the second coefficient is smaller than the first and the third for all large $`m`$. So no choice of a period helps.

The paper proves Question 8.4 for dimension two in [Section 4](https://arxiv.org/pdf/2404.12471#page=10), and the inequality in Theorem 1 in [Theorem 6.11](https://arxiv.org/pdf/2404.12471#page=17).

## Inputs

The proofs use the description of symbolic powers of squarefree monomial ideals by covers and the strong Lefschetz property of $`K[x_1,\ldots,x_N]/(x_1^2,\ldots,x_N^2)`$ in characteristic zero, due to Stanley and Watanabe.

## Mathematical readings

An OpenAI Codex session that took no part in the work read all three [proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holleben-skeleton-questions/PROOF.md), compared the definitions with the paper, and found no gap. The explicit count for the third coefficient in Section 4 follows its suggestion. A Claude session that took no part in the work also read all three proofs and compared the definitions with the paper. It tested Theorem 1 in 68 cases and Theorem 3 in 62 cases with its own small computations, and found no gap. In the definition of a graph that is split at the core, the two independent sets may be equal.

The [publication copy](https://github.com/1337isnot1337/solved-conjectures/blob/0359f48a68ada803f58758a248d95137976d8237/results/holleben-skeleton-questions/PROOF.md) has SHA-256 digest `ef37d0ee908fda2bff6aa30620e82e57f295d021946f425d42c4c132326faecf`.

## Computer check

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holleben-skeleton-questions/check.py) uses the Python standard library. It has three parts.

* **Question 8.1.** It counts the generators of $`J_k^{(2)}/J_k^2`$ directly from the definition for random graphs with at most 7 vertices. It compares the count with the number of independent sets and, for graphs that are not bipartite, with the criterion in Theorem 1.
* **Question 8.4.** It computes the ranks of all maps $`\times L^j`$ for random pure quasi-forests with facets of 2 to 5 elements.
* **Question 8.3.** For the sphere with 8 vertices it computes the first three coefficients for $`m=2,3`$ from the definition. They are 56, 70, 56 and 238, 336, 312. It also tests the families of generators in Section 4 for these $`m`$. An exact count of these families shows that the second coefficient is the smallest of the three for $`m=2500`$.

Run with 12 seconds for each random part and seed 1: 964 levels of bipartite graphs, 1,875 levels of other graphs, 12,919 quasi-forests with 109,902 maps, and no failure. In 7 cases of graphs that are not bipartite the equality of Question 8.1 fails, as the criterion predicts. These numbers depend on the speed of the machine.

The program rejects a time that is not finite and positive, fails if a random part tests no case, and does not rely on `assert`. `--control` tests the false statement that the equality of Question 8.1 holds for all graphs and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py 12 1
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of public proof collections that includes Kiwi, Omega, Mathlib, wispiANt and xiaoti-kuangzuo, the arXiv papers with “symbolic defect” in the abstract, GitHub code and general web search. The terms were symbolic defect, symbolic defect polynomial, mixed Eulerian, simplicial forest, strong Lefschetz, the author’s name and the arXiv number. We found no answer. The search can miss new or unindexed work.

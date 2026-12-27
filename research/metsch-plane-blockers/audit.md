# Audit

Status on 2026-12-27: candidate. Independent reviews of [proof.md](proof.md) have been requested and are not finished. The earlier reviewed bound is in [quotient.md](quotient.md).

## Author checks

- Every step of Sections 1 to 5 was reread line by line after writing, with the numerical inequalities checked at the smallest field orders to which they apply.
- [small_fields.py](small_fields.py) finished with all expected answers with CaDiCaL 1.9.5 and with Glucose 4. The three parts take about 7, 25 and 47 seconds.
- For $`q=2`$ the same model with a limit of 122 lines has a solution, and the program checks directly that this set meets every plane.
- Inequality (3) was checked for all partitions into color totals when $`q=3,4,5`$, with exact arithmetic.
- For $`q=2`$ all solutions of the situation in Lemma 5 were enumerated. There are 128 and all have the stated structure. The proof does not use this.

## Prior work

- [Remark 3.30](https://arxiv.org/pdf/2410.07937#page=14) attributes the construction and the conjecture to Metsch, and [page 2](https://arxiv.org/pdf/2410.07937#page=2) says that his argument for large $`q`$ is unpublished. The table there gives $`114\le f(5,2)\le122`$ and $`938\le f(5,3)\le966`$.
- Searches on 2026-12-27 found no proof. A search engine excerpt of a Zenodo deposit edited by Michael Braun, [10.5281/zenodo.25247404](https://doi.org/10.5281/zenodo.25247404), says that 115 lines are not enough for $`q=2`$. The deposit is now restricted, so its content could not be checked.

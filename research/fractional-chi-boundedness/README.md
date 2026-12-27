# A small fractional chromatic number does not make a χ-bounded class polynomially χ-bounded

In [Problem 16 of the 2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), Tung Nguyen asked:

> Let $`\mathcal G`$ be a χ-bounded hereditary class of graphs such that there exists $`d\ge1`$ for which every graph $`G\in\mathcal G`$ has fractional chromatic number at most $`\omega(G)^d`$. Is $`\mathcal G`$ polynomially χ-bounded?

> Let $`\mathcal G`$ be a (polynomially) $`\chi^\star`$-bounded hereditary class of graphs such that all triangle-free graphs in $`\mathcal G`$ have bounded chromatic number. Is $`\mathcal G`$ (polynomially) χ-bounded?

Here $`\chi^\star`$ is the fractional chromatic number.

**Answer: no to both.** Two independent AI readings of the proof found no gap. There has been no external refereeing. For every prime $`p`$, every $`k\ge p`$ and every $`\varepsilon\gt0`$ there is a finite graph $`H`$ with clique number $`p`$, chromatic number larger than $`k`$ and fractional chromatic number at most $`p+\varepsilon`$. Its induced subgraphs with clique number $`m\lt p`$ have chromatic number at most $`\binom{m+2}3`$. Tracked in [issue 3438](https://github.com/1337isnot1337/solved-conjectures/issues/3438).

**Idea.** The construction of Briański, Davies and Walczak ([arXiv 2201.08814](https://arxiv.org/abs/2201.08814)) is applied to a digraph built from the Borsuk graph for the group $`\mathbb Z_p`$. Dold's theorem makes the chromatic number large. Random sectors in the complex plane make the fractional chromatic number small.

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fractional-chi-boundedness/PROOF.md)
* [Small tests](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fractional-chi-boundedness/small_tests.py) of Lemmas 1, 4 and 6 on random examples. The proof does not depend on them. Run `python3 small_tests.py SEED`; it takes about 50 seconds.

There is no Lean verification.

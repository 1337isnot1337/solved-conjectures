# When pure O-sequences must be unimodal

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Take finitely many monomials of degree $`e`$ in $`r`$ variables, each variable being used. Let $`h_i`$ be the number of monomials of degree $`i`$ that divide at least one of them. Then $`(h_0,\ldots,h_e)`$ is a pure $`O`$-sequence of codimension $`r`$ and socle degree $`e`$. It is unimodal if it does not rise again after a fall.

[Migliore, Nagel and Zanello](https://arxiv.org/pdf/1204.5247#page=16) asked two questions about this.

* **Problem 4.** What is the smallest codimension of a nonunimodal pure $`O`$-sequence of socle degree four? **Answer: $`13`$.**
* **Problem 3.** For fixed codimension $`r`$, what is the largest socle degree $`e(r)`$ for which all pure $`O`$-sequences are unimodal? **Answer:**

| $`r`$ | $`1,2`$ | $`3`$ | $`4`$ | $`5`$ | $`6`$ to $`12`$ | at least $`13`$ |
| --- | --- | --- | --- | --- | --- | --- |
| $`e(r)`$ | no limit | $`11`$ | $`6`$ | $`5`$ | $`4`$ | $`3`$ |

The values for three and four variables rely on external finite computations. In three variables, [alinamuliak’s submission for degrees 10 and 11](https://github.com/Okidoki9903/unsolved-science/pull/4880) was still open on 29 December. For four variables, [Chuang](https://doi.org/10.5281/zenodo.24052129) reports degrees 5 and 6. The separate Lean result below covers degree 5.

In every socle degree above $`e(r)`$ there are nonunimodal ones.

## What is new

The survey had an example of socle degree four in codimension $`49`$, later improved to [codimension 19](https://github.com/Okidoki9903/unsolved-science/pull/483), and a [computation by Chuang](https://doi.org/10.5281/zenodo.24052129) had excluded codimension five. Here is an example in codimension $`13`$ and a [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/PROOF.md) that there is none in codimension at most $`12`$. The proof uses no computer calculation.

The entries of the table for $`r\ge5`$ are new. The entry for $`r=3`$ is due to Boyle, Boij, Zanello and [alinamuliak](https://github.com/Okidoki9903/unsolved-science/pull/4880), and the one for $`r=4`$ to Boyle and [Chuang](https://doi.org/10.5281/zenodo.24052129). The [second note](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/CODIMENSION.md) puts everything together. That all pure $`O`$-sequences of socle degree five in five variables are unimodal is shown there by a complete computer search, which takes less than a minute.

[Lluis Eriksson’s 24 December paper](https://airr.science/papers/ARR-2026-04Q9BV2Y2P9VP8WS/ARR-2026-04Q9BV2Y2P9VP8WS-v1.pdf#page=1) reports a Lean proof for four variables and socle degree five. It credits Chuang for settling degrees five and six. That formalization covers one input to Problem 3. The minimum codimension in Problem 4 requires a separate argument.

## Examples

* **Codimension 13, socle degree four.** Use variables $`a_1,\ldots,a_5`$ and a variable $`y_v`$ for each of the eight nonzero points $`v`$ of the plane over the field with three elements. Take the $`65`$ monomials of degree four in the $`a_i`$ in which $`a_5`$ has exponent at most two, the four monomials $`y_v^2y_{-v}^2`$, and $`a_iy_uy_vy_w`$ for the eight lines $`\{u,v,w\}`$ that miss the origin, where $`i\le4`$ stands for the direction of the line. This gives $`(1,13,75,74,77)`$.
* **Codimension 6, socle degree five.** All monomials of degree five in $`a,b,c`$, together with $`a^2b^2x`$ and $`acxyz`$, give $`(1,6,16,23,22,23)`$.
* **Codimension 5, socle degree six.** All monomials of degree six in $`a,b,c`$, together with $`a^3b^2x`$ and $`abcx^2y`$, give $`(1,5,14,25,29,28,30)`$.

## Why twelve variables are not enough

Suppose $`h_2>h_3`$ and $`h_3\lt h_4`$ in twelve variables. A charging argument shows that no five variables carry $`30`$ of their $`35`$ cubic monomials. Now consider $`3h_2+2h_4-5h_3`$, minus one half for each square that occurs. The assumption makes this at least $`-1`$. Taking the family apart, one monomial or one variable at a time, shows that it is at most $`-3/2`$.

## Verification

Problem 4 has a written proof. The answer to Problem 3 also uses the computer search for $`r=5`$ and, for $`r=3,4`$, the cited computations of others.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves Problem 4, all the nonunimodal examples and the table entries for $`r\le2`$ and $`r\ge6`$. The full entries for $`r=3,4,5`$ still depend on explicit hypotheses. Nothing here is externally refereed. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/AUDIT.md) records the independent internal readings, the tests of the search program and the search for earlier work.

A [short program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/check_codim13.py) verifies the examples and recomputes the finite tables of the proof. It needs Python 3.10 or later and no other packages. The [search program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/five_variables.cpp) needs an x86 processor and a C++17 compiler.

```sh
cd results/pure-o-unimodality
python3 -I -B -O check_codim13.py
g++ -O3 -march=native -fopenmp -o /tmp/five_variables five_variables.cpp
/tmp/five_variables 1 1
```

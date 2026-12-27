# Two-colorings of graphs of bounded treewidth with quadratic weak diameter

Dvořák and Norin proved that there is a function $`f`$ such that the vertices of every graph $`G`$ of treewidth at most $`k`$ can be colored with two colors so that any two vertices joined by a monochromatic path are at distance at most $`f(k)`$ in $`G`$ ([Lemma 10](https://arxiv.org/pdf/2202.07293)). Their proof gives $`f(k)\le k^{O(k)}`$. In [Problem 28 of the 2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), Michał Pilipczuk asked:

> Can we prove a better upper bound, ideally polynomial in $`k`$?

**Answer.** Yes. One independent AI reading of the full proof found no gap. There has been no external refereeing. $`f(k)\le4k^2+3k-2`$ for every $`k\ge1`$. The lower bound $`f(k)\ge k-2`$ comes from triangulated grids. Tracked in [issue 3323](https://github.com/1337isnot1337/solved-conjectures/issues/3323).

The same method gives

* the bound $`8k^2+k-1`$ for the $`k`$-dominated tree decompositions in the lemma of Dvořák and Norin,
* a version for weighted graphs at every scale $`r`$, with the bound $`(14k^2+13k)\,r`$. So the Assouad–Nagata dimension of these graphs is at most 1 with a quadratic constant.

**Idea.** Vertices get integer labels along the tree decomposition, and the color is the parity of the label. Labels change by at most the distance in $`G`$. Large gaps between the labels in a bag are closed at each step without changing parities, so a bag sees only $`O(k)`$ consecutive integers.

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/treewidth-weak-diameter/PROOF.md)
* [Random tests of Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/treewidth-weak-diameter/random_tests.py) and [of Theorems 2 and 3](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/treewidth-weak-diameter/random_tests_extensions.py). They compute the coloring and check the bounds. The proof does not depend on them. Run `python3 random_tests.py SEED` and `python3 random_tests_extensions.py SEED`; each takes about 40 seconds.

There is no Lean verification.

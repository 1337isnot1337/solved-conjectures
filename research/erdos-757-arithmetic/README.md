# Erdős 757 via the graph of endpoints

**Update, 29 December 2026.** [Peilin Liu’s 14 December manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf) gives the critical-system argument. [Xiru An’s account](https://github.com/TheJustinSunPrize/awards/pull/5822) describes the missing marked-centre case in that version and its repair in Lean. See also [Liu’s version 3](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.pdf) of 15 December. The [registered proof by An](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000012-v1.json) gives the sharp proportion $`5/9`$ for finite sets of reals with at least five distinct positive distances on every four-point subset. The [earlier $`95/174`$ bound from this project](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-8011259136) is a partial result. The [project account](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/README.md) also credits the construction for the upper bound. We matched the statement and solution files to the registry hashes without rebuilding the proof.

**Earlier finite examples.** [Karam Gill, Theorem 1.1](https://zenodo.org/records/24521014/files/Erdos_757_Sidon_Extremizers%20%282%29.pdf#page=1) constructs integer $`(4,5)`$-sets of size $`12+9k`$ with largest Sidon subset of size $`7+5k`$ for every integer $`k\ge0`$. At $`k=2`$ the resulting upper bound, together with the Henning–Yeo lower bound used by Ma and Tang, gives $`f(30)=17`$. The [November deposit](https://zenodo.org/records/24521014) predates our lower bound. These ratios approach $`5/9`$ from above.

[Issue 1345](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-7632521750) · 11 December 2026 · partial result, self-checked draft. This draft gives a partial bound.

A finite set of reals is a $(4,5)$-set if every four of its points determine at least five positive distances. [Erdős 757](https://www.erdosproblems.com/757) asks for the greatest $c$ guaranteeing a Sidon subset of size at least $c n$ in every such set of size $n$. A Sidon set has distinct sums of unordered pairs, including repeated summands. The [known interval](https://teorth.github.io/optimizationproblems/constants/5b.html) is $8/15 \le c \le 5/9$.

For each nonconstant three-term progression, join its **two ends** and label this edge by its centre. Write $G$ for this graph. There are two sufficient conditions for the $5/9$ bound here.

## Three classes

Suppose $G$ has maximum degree two. Assign grades modulo three to the points so that the ends of each progression both have grade one more than its centre. Let $o$ count the odd cycles, $p$ the paths with an odd number of points including isolates, and $z$ the isolates. The [exchange proof](grading.md) gives a Sidon subset of size at least $(5n+p+z-o)/9$. In particular, $5n/9$ holds if $o$ is at most $p+z$. The [width-ten example](layers.md) can fail the next test at every point. Run `python3 grading_check.py` for the small graph and integer checks.

## Correlated choices

The second result uses a random choice of **one** end per label. In a short stretch of $G$, the choices tend to alternate. This creates points chosen twice and points never chosen. Three rounds of a deterministic rule then give a cover.

Suppose $G$ has maximum degree at most two. The [switching proof](switching.md) defines a local test at a point. It examines the point, the labels of its two incident edges, and the two labels at each of those points. All seven points must have degree two, with separated windows of edges in $G$. Let $b$ count the points failing the test, $z$ the isolated points, and $\mathcal O$ the odd cycles of $G$ of length less than 32. Then the largest Sidon subset has size at least

```math
\frac{9n}{16} - \frac{5b}{64} + \frac{33z}{64}
 - \frac12\sum_{C\in\mathcal O}\left(1-\frac{|C|}{32}\right).
```

With no such odd cycles and $b \le 4n/45$, this gives at least $5n/9$. More generally, delete any set of vertices first and apply the bound to the remaining set with its recomputed graph. This lower bound can be weak on sets with many overlapping windows or high endpoint degrees.

The [integer construction](layers.md) has arbitrarily many levels, no short cycles in $G$, and $n-O(1)$ progressions. All but the last three levels pass the test. The construction illustrates the hypothesis, without claiming a new upper bound on the universal constant.

Run `python3 check.py` here for exact arithmetic and finite tests. The proof does not rely on a search. See [sources and overlap checks](sources.md).

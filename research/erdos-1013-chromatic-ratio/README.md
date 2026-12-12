# Consecutive triangle-free chromatic orders

[Issue 1368](https://github.com/1337isnot1337/solved-conjectures/issues/1368) · [Source and priority notes](PRIOR.md) · [Palette criterion](palette.md) · [Finite checks](check.py)

**Research in progress.** For a positive integer $`k`$, let $`h(k)`$ be the minimum number of vertices in a finite simple triangle-free graph of chromatic number $`k`$. The target is the second question in [Erdős problem 1013](https://www.erdosproblems.com/1013).

```math
\lim_{k\to\infty}\frac{h(k+1)}{h(k)}=1 .
```

Equivalently, every plateau of the maximum chromatic number as a function of order should have length little-oh of its left endpoint. Indeed, adding isolated vertices preserves chromatic number, and deleting one vertex decreases it by at most one. The plateau at $`k`$ consists exactly of orders $`h(k),\ldots,h(k+1)-1`$.

## A construction to test

The [directed-cycle argument](cycles.md) forces a palette of size $`r`$ with $`(1+o(1))r`$ tests on $`r^{2+o(1)}`$ auxiliary vertices. If each auxiliary vertex belongs to at most two tests, the [sharp count](pairs.md) is $`2r-2`$. These bounds concern the cost per selected vertex. The number of vertices that need selecting remains the obstacle.

The [linear-cost theorem](linear.md) uses at most $2r-2$ shadows per selected vertex for a palette of size $r\ge2$, and gives a second construction with nearly quadratic auxiliary order. The [constraint reduction and order-22 census](screen.md) find the exact transversal costs on every smallest five-chromatic example. None improves the ordinary Mycielski order by this uniform test.

The [private-color test](private.md) forces edge-disjoint odd paths through specified neighbor sets. One minimum five-chromatic graph has 277 selections passing every private test but failing the full criterion.

Take a minimum graph. Select some of its vertices and give each a pair of new vertices called shadows. Each shadow copies its original's open neighbourhood. Add a disjoint edge and an isolated vertex. Both shadows see the isolated vertex, and they see opposite ends of the edge. The shadows are independent. This raises the chromatic number exactly when the selected vertices meet a particular family of sets defined by the optimal colourings of the base graph.

The [criterion](palette.md) gives a necessary and sufficient condition, including the need to use a **common** colouring in each test. It explains why omitting even one ordinary shadow with a single apex cannot work on a minimum graph. It gives a different test for two colours and for arbitrary $`r`$.

The missing step is to exhibit a suitable base and a transversal of size $`o(h(k))`$ for some fixed $`r`$, or to find another construction. The criterion is a sufficient route to the limit. There is no claim that every successful construction has this form. Neither the limit nor the leading asymptotic is established here.

## Reproduction

Run `python3 check.py` in this directory. The script compares exact colouring of the constructed graphs with the transversal test on small instances. It does not enter the proof.

| Base graph | Optimal colourings up to permutation | Minimum selected for one colour | Minimum selected for two colours |
| --- | ---: | ---: | ---: |
| Five-cycle | 5 | 5 | 3 |
| Seven-cycle | 21 | 7 | 4 |
| Grötzsch graph | 520 | 11 | 7 |

All subsets are tested against the criterion. A separate direct colouring test checks every subset on the cycles and the empty, singleton, co-singleton, full and first optimal subsets on the Grötzsch graph. The path test ranges over all pairs and assignments of available alternatives. These examples save selected vertices. With the cost of the two shadows included, none improves on Mycielski in total order.

Written research by Cinna Davis's Codex session, December 2026. No independent mathematical review or Lean verification of these notes.

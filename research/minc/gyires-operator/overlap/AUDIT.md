# Scope, sources and arithmetic

The [result](README.md) proves one strict squared Gram comparison under the row overlap condition. The column condition gives the other. For regular bipartite graphs the common neighbor condition must be tested in each part when drawing the four-term conclusion. In particular the absence of four-cycles suffices in both parts. There is no expansion or connectedness hypothesis. The unrestricted [Gyires problem](https://github.com/1337isnot1337/solved-conjectures/issues/56) remains open.

## Dependencies

- [Cheon and Wanless, Conjecture 20 (18)](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14) record the original inequality. The reduction to the two squared Gram comparisons predates this work. In the graph example degrees one and two follow separately from permutations and [Goyal's results](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex) on two permutations. All degrees at least three are covered by the overlap argument itself.
- [Lelarge, Theorem 4, equation (11)](https://arxiv.org/pdf/1507.04739v2#page=5) at maximum matching size has binomial factor one. The [repository multicolumn lemma](../../nov20-independent/inequalities/explicit_eventual_zero_diagonal.md) combines this with the Gurvits capacity bound. We average over columns and take a number of retained columns of order the square root of the matrix size. Compare the [related lower bound](../../finite-chord/README.md) with a different choice of the number retained. The factorial estimates are [Robbins's Stirling bounds](https://doi.org/10.2307/2308012).
- The weighted random row order estimate is proved in the [diagonal dominance argument](../dominant/rows.md), following [Radhakrishnan](https://repository.ias.ac.in/57644/) and [Anari and Rezaei](https://arxiv.org/abs/1811.02933). We use its relative entropy step for one distinguished entry and an arbitrary number of equal smaller entries. The extension in the diagonal parameter uses the exact derivatives of the two conditional bounds.
- The [earlier search](../AUDIT.md) was supplemented on 12 December 2026 by web, DataCite, Hexagon, Palomar, GitHub and repository checks using Gyires, regular bipartite graphs, common neighbors, codegree, girth, four-cycles, Schrijver, Frobenius lower bounds and Gram permanents. The listing at [Lavi's site](https://yair-lavi.com/mincs-list/conjecture-20/index.html) and the structured cases in the earlier audit were compared. No earlier resolution of the unrestricted conjecture or match for the stated general criterion surfaced. The search is limited by indexing and the restrictions noted in that audit.

## Reproduction

Run `python3 check.py` with Python 3.9 or newer. The [checker](check.py) uses only the standard library. It checks both endpoint tests in (5) for every integer $`d`$ from 2 through 100. The trial weights are rational witnesses, whose optimality is immaterial. There is no search over graphs or matrices.

Every log argument needed for these tests is rational and at least one. Write it as $`2^j x`$ with $`1\le x\le2`$. At $`w=(x-1)/(x+1)`$ use

```math
 0\le \log x-2\sum_{i=0}^9 \frac{w^{2i+1}}{2i+1}
 \le \frac{2\cdot 3^{-21}}{21(1-1/9)} .
```

This follows by integrating the geometric series. The same enclosure applies at $`x=2`$. The script rounds each of the ten positive summands down after multiplication by $`10^{14}`$. The upper bound adds ten units for rounding and a ceiling for the tail. The log enclosures are combined with the appropriate signs, giving integer upper bounds for the left sides of (5) scaled by $`10^{14}M`$ and $`10^{14}mM`$ respectively. Both are checked strictly against the scaled right side. The same script checks the small orders and the scalar comparisons used with Stirling's bounds.

All these checks passed. The author checked the averaging step, the direction of the row majorization, the derivative at the crossing, the limit at a unit diagonal and the constants for unbounded $`d`$. This is an author-checked proof with finite rational comparisons. It has no independent review or Lean verification.

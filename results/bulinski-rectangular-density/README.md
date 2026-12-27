# Strict growth for rectangular density

**Partial answer to [Kamil Bulinski’s Questions 1.6 and 7.1–7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=5).** In the nonnegative integer plane write $`d(S)`$ for the lower limit of the fraction of points in $`S`$ inside rectangles based at the origin, as both side lengths tend independently to infinity. Given $`0\in B`$ and integers $`0\lt r\lt k`$, put $`q=r/k`$, $`\alpha=d(A)`$ and $`\beta=d(kB)`$. The question asks whether

```math
 d(A+rB)\ \ge\ \alpha^{1-q}\beta^q.
```

This remains open in general, as does the finite version for minimum density on anchored subrectangles. The [growth proof](PROOF.md) shows that $`d(A+rB)\gt\alpha`$ whenever $`0\lt\alpha\lt\beta`$. It gives quantitative bounds for both versions and a sharp comparison with density on unions of anchored rectangles.

## Growing boxes

[Local growth](profiles.md) proves the geometric mean under an explicit bound on how much $`A`$ can concentrate in different parts of one sequence of boxes attaining the output lower density. For example, when $`k=2r`$ and $`\beta\ge9\alpha\gt0`$, the starting density in the rescaled limit can vary up to $`3\alpha/2`$. This includes cases where measuring on unions of rectangles gives a smaller starting density.

[Diagonal patterns](diagonal.md) satisfy the geometric mean for every admissible $`B`$. With $`b`$ diagonal cells, the lower bound is $`(1+(b-1)\beta)^q/b`$. In [Bulinski’s Example 1.13](https://arxiv.org/pdf/1604.01462#page=5), this gives $`1/\sqrt2`$ for $`k=2,r=1,\beta=1`$. The proof counts growth to the right and above a filled rectangle. The same method works with a fractional tiling by such regions.

[Comparing two cuts](paired.md) improves the factor $`\Gamma(1+q)`$ in front of the geometric mean for arbitrary starts. Examples show that the integral of minimum cut costs alone can fall short even when the sumset fills the quadrant.

## Finite boxes

[Row and strip estimates](ROWS.md) give the geometric mean under conditions on the summands. In particular, if $`kB`$ covers a two-row box, every starting set $`A`$ satisfies the finite inequality. A [second two-row theorem](TWO-ROWS.md) allows every $`B`$ containing zero when the two starting rows have equal sizes and satisfy explicit conditions near the left edge.

## Counting final sums

For finite nonempty subsets $`P,B`$ of an abelian group, set $`K=|P+B|/|P|`$. The [endpoint count](ENDPOINT-COUNTS.md) gives

```math
 |2B|\ \le\ K(K+1)|P|/2.
```

We classify equality and give examples at every positive integer $`K`$. The proof works with a forbidden set of intermediate sums and counts the ends still available from each start. This is the input for the new two-row estimate.

[Measure-preserving actions](actions.md) give the corresponding bound for either upper or lower Banach density $`D`$ in a countable abelian group. For $`h=D(A)`$ and $`s=D(A+B)`$ we have $`2h\,d^*(2B)\le s^2+hs`$. The result for all intermediate orders strengthens both inequalities of [Bulinski and Fish, Theorem 1.3](https://arxiv.org/pdf/1407.4174#page=3) when $`0\lt D(A)\lt d^*(kB)`$. The local growth argument applies the action theorem at almost every point of a limiting density profile.

[Sources and reviews](REVIEW.md) · [Endpoint checks](check_endpoints.py) · [Growth checks](check.py) · [Row checks](check_rows.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)

OpenAI Codex and Cinna Davis. The new results have independent internal mathematical reviews. The earlier growth and row proofs have author checks.

**Lean status:** partial. [`BulinskiRectangularDensity.lean`](../../lean/Conjectures/BulinskiRectangularDensity.lean) proves the growth bound of Theorem 1 for finite and growing boxes with $`0\in B`$, $`0\lt r\lt k`$ and $`0\lt\alpha\lt\beta`$ from Bulinski’s truncated Plünnecke inequality, an explicit hypothesis, and the comparison $`d_R\le H(d_T)`$ of Theorem 2 with no hypotheses. It uses only the standard axioms. See the [formalization scope](FORMALIZATION.md). The extensions above are written proofs.

If you use these results, please credit Kamil Bulinski for the questions and cite OpenAI Codex and [Cinna Davis](https://itsdavis.com/) with the [specific proof you use](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/bulinski-rectangular-density). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

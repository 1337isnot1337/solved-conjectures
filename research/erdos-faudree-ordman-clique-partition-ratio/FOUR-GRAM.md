# Four covers force a high star or a high square

Consider the [unbounded profile program](REDUCTION.md) on the
nonempty subsets of four labels. Write $x$ for the mass distribution
and $Y$ for a feasible score matrix, with zero entries on disjoint
types. Call an edge high here if both types have positive mass and
its score exceeds $`527/1000`$. If

```math
 x^TYx/2\gt 4/56,
```

then **at least one** of the following holds.

* The full type has high edges to all four singletons.
* There are two distinct partitions of the four labels into pairs
  such that all four cross edges between their parts are high.

The first pattern is a star. The second is a square because
complementary doubletons are disjoint. The two patterns underlie
[the two local maxima](LOCAL-MAXIMA.md). This necessary condition
allows all other types to have positive mass. It imposes no
stationarity assumption.

## A sufficient system of inner products

Write $`p_{ij}=(y_{ij})_+`$, $`N_{ij}=(-y_{ij})_+`$,
$`c=2-\sqrt2`$, $`f(p)=\max(p,2p-c)`$ and
$`\psi(p)=\min(2p,1)`$. Give each type $i$ a nonnegative vector
$v_i$ of norm at most one. Require that in every coordinate the
types with a positive entry form a clique. Write
$`g_{ij}=\langle v_i,v_j\rangle`$. Apply the
[slope-two inequality](SLOPE.md) on each coordinate, with masses
multiplied by the corresponding entries, and sum. Since $`g_{ij}\le1`$,

```math
 x^TNx\ge\sum_{i,j}g_{ij}N_{ij}x_i x_j
 \ge\sum_{i,j} g_{ij} f(p_{ij}) x_i x_j .
```

It therefore suffices on each active intersecting pair of distinct
types to arrange

```math
 p_{ij}-g_{ij}f(p_{ij})\le (2/7)\psi(p_{ij}).
```

Indeed the [capped score inequality](HIGH-SCORE-STABILITY.md#a-capped-score-inequality)
gives $`\sum_{i,j}\psi(p_{ij})x_ix_j\le1/2`$, so
$`x^TYx/2\le1/14`$.

For $`p\gt0`$ the required inner product is

```math
 \frac{p-(2/7)\psi(p)}{f(p)}
 =\begin{cases}
  3/7 & p\le 1/2,
  \\ 1-2/(7p) & 1/2\lt p\le c,
  \\ (p-2/7)/(2p-c) & c\lt p\le1.
 \end{cases}
```

The middle expression increases, and the last decreases since
$`c\gt4/7`$. Thus **0.5123** suffices always and **0.4580**
suffices up through $`p=0.527`$. These are rational upper bounds,
using $`c\lt0.5858`$ for the first. Zero scores need no bound.

## The vectors

Suppose neither pattern occurs. Select one non-high arm of the star
and one non-high edge from each of the three squares. Edges with an
absent endpoint can be selected. We will meet the smaller bound on
these four edges and the larger bound on every other intersecting
pair, including those outside the support.

Use twelve coordinates. Four are indexed by labels and supported on
the types containing the label. For the other eight choose one
doubleton from each of the three complementary pairs of doubletons.
These three selected types, the four triples and the full type form
a clique.

The singletons are unit vectors on their label coordinates. The full
type has entry 0.4580 at the label of the selected arm, 0.5123 at
the three remaining labels, and 0.017 at each of the other eight
coordinates. For the remaining types [four_gram.py](four_gram.py)
gives integer numerators with denominator 10000. The tables were
found by numerical second-order cone optimization of squared entries.
The proof only uses the displayed rational data and integer checks.

Specifically, the checker uses bit masks for the labels and tests
the vector norms, coordinate supports and required inner products.
There are six tables. Permuting the labels in their three selected
square edges covers all $`4^3`$ choices. The checker verifies this
set equality and tests each table with each of the four selected
arms, covering all 256 selections.

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/four_gram.py`
from the repository root. This proves the stated alternative.
It does not settle the two configurations or the five-cover case of
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
Written work by Cinna Davis and GPT-6.3 Astra. No independent review
or Lean verification is claimed.

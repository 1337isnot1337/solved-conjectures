# A macroscopic chain forces a growing cross-palette defect

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). It quantifies an obstruction in the [nested circular equality regime](nested-circular-rigidity.md).

Assume the hypotheses and equality regime of that checkpoint. Thus the n-point sets have bounded palette ratio, a macroscopic component in the graph of steps at most K/n, and a popular distance at that scale. The ratio tends to 3/2. Work on a subsequence with the limiting central atom and outer uniform circle. Choose P,Q as in the equality theorem, covering all but o(n) vertices, with inner diameter t tending to zero. Write
~~~text
κ = number of distinct cross distances between P and Q − |P|.
~~~
This is exactly the number of cross labels missing at **each** outer pin, since its distances to P are all distinct. The existing equality theorem gives κ=o(n).

**Proposition.** Along any such subsequence,
~~~text
κt → ∞.
~~~
In particular, nt→∞. The outer annulus about the centroid of P must have radial width much larger than 1/n, even though that width is at most O(κt/n) and is o(t). This excludes bounded cross-palette slack and, more generally, slack O(1/t). No assumption about regular angular spacing is made.

## 1. The tiny-step chain supplies many separated outer points

Let x,y be component vertices whose distance is at least a fixed λ>0. Choose a simple path from x to y with steps at most K/n, and choose a fixed a>K. For the thresholds ja/n, starting with j=1 and ending when ja/n≤λ, take the first path vertex at distance at least that threshold from x. Its distance from x lies in [ja/n,(ja+K)/n]. These intervals are separated from their neighbors by (a−K)/n, so the selected vertices are distinct and mutually separated in their distances to x. There are Ω(n) of them.

Only o(n) selected points can come from the omitted vertices outside P∪Q. Distances from x to P lie in an interval of width at most t, by the reverse triangle inequality, so at most 1+nt/(a−K)=o(n) of the selected points are in P. Consequently a subset S of size Ω(n) is in Q, and its points are mutually separated by (a−K)/n in Euclidean distance. The argument does not require the path to stay inside Q, or to stay connected after discarding points.

## 2. A thin enough annulus is impossible

Let h be the difference between the largest and smallest radii on Q about the centroid b of P. These radii tend uniformly to the same fixed R>0. If nh were bounded on a subsequence, Q would be in an annulus about b of positive radius with relative radial error O(1/n). Each one of the n standard angular bins has Euclidean diameter O(1/n) when intersected with this annulus. In fact its points' distances from x lie in an interval of length O(1/n), so it contains only O(1) of S by the separation built in Section 1. Therefore Ω(n) angular bins are occupied. This contradicts the [annular packing theorem](annular-packing.md), applied to the whole original isosceles-free set with its bounded palette ratio. We conclude nh→∞.

## 3. Count the missing labels at the outer pins

Let L be the set of exact squared cross distances, and D=max(L)−min(L). At a fixed q in Q, summing the squared-distance row discards exactly κ labels of L. For two outer pins, the difference between the row sums is bounded by κD: subtract the two discarded sums, which both lie in the interval [κ min(L),κ max(L)]. Dividing by |P| bounds the oscillation of the row averages. Averaging the squared-distance identity over p in P shows that these row averages equal |q−b|² plus a constant, so
~~~text
osc_Q |q−b|² ≤ κD/|P|.
~~~
Since |q−b| tends uniformly to R, this implies h=O(κD/n). The [nested circular proof](nested-circular-rigidity.md) gave D=O(t); alternatively, use D≤κD/|P|+t²+4t from the centroid identity and absorb the first term since κ=o(n). Therefore nh=O(κt). Combining with Section 2 proves the proposition.

**Remaining gap.** The measure-level equality case can have κ=o(n) and nevertheless κt→∞. For example, the inequalities alone allow the scale pair t=n^(−1/4) and κ near n^(1/2). The proof gives no construction with these parameters, and does not rule them out. Any route closing the chain case with this argument would need a separate upper bound on κ at the inner scale, or a stronger annular packing estimate.

The [supporting checker](verify_cross_palette_defect.py) tests the crossing selection and the sharp missing-sum inequality on finite inputs with exact arithmetic.

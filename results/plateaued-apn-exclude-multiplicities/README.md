# Exclude multiplicities of plateaued APN maps

**Partial results for Mihaila–Thornburgh 8.2.** How many ways can a point outside the graph of an almost perfect nonlinear map be written as a sum of three distinct graph points? For a plateaued map, the number depends only on the vertical offset $`t`$ from the graph. Count each unordered triple once.

* For quadratic maps on $`2m`$ bits, put $`Q=2^{2m}`$. Except for at most $`Q^{1/2-c}`$ offsets, the count is at least $`Q/8-O(Q^{1-c})`$ for an absolute $`c>0`$. In fact the count is close to one of two explicit levels. All offsets with count below a sufficiently small constant times $`Q`$ lie in **one linear subspace of dimension at most $`(1-c)m`$**. See the [concentration theorem](concentration.md).
* For all plateaued APN maps on $`2m\ge6`$ bits, the offsets attaining the known lower bound $`2^{m-1}-1`$ form an affine space if there are any. An invertible linear symmetry of the counts with no nonzero fixed vector gives the lower bound $`(Q-1)/(3(2m+1))`$ everywhere off the graph. See [extreme offsets and symmetries](extremes.md), including an obstruction in dimension six for quadratic maps.

* For plateaued maps of fixed binary degree at most $`d`$ with a compatible action of the nonzero scalars of a field of order $`2^k`$, the minimum is asymptotic to $`Q/6`$ as $`k^2/(2m)`$ tends to infinity. This covers every offset. The [scalar and subspace bounds](scalars.md) give precise hypotheses and a separate argument for restrictions to subspaces.

* For a plateaued APN map obtained from a map with one singleton and the other nonempty fibres of size three, the [quotient estimates](QUOTIENT.md) cover arbitrary input relabelling, changes in up to $`m-3`$ output coordinates and an added affine map. With a fixed number of changed output coordinates, the lower bound grows linearly in $`Q`$. There is also a stability estimate for approximate fibre counts.

The minimum in the exceptional subspace without added hypotheses remains open. These results do not supply the general improvement or infinite family asked for in [Open Problem 8.2](https://arxiv.org/pdf/2509.02280v3#page=26).

**Lean status:** partial. Lean proves the bounds from odd dependencies and from symmetries ([formalization scope](FORMALIZATION.md)). The [audit](AUDIT.md) separates the written arguments from the [finite checks](check.py), the [scalar tests](check_scalars.py) and the [quotient tests](check_quotient.py). Follow the [research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1753) for the remaining question.

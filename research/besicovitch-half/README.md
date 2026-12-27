# Five disjoint balls near the six-centre extremum

[Issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) tracks [ProofAtlas 429](https://www.proofatlas.ai/open-problems/#problem-besicovitch-planar-half-lower-density-rectifiability). Besicovitch's question remains open here. This note gives a local obstruction, then a conditional consequence for the density threshold.

**Update, 27 December 2026.** The [additional tests](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/repairs.md) and [integer replay](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/audit.md#further-quantitative-check-on-27-december-2026) lower the sufficient density to **0.6825**. The first test keeps the realized diameter when moving mass to a new ball. The second tests a pair in a disk of radius $`3/4`$ at one of the original children. This is a research extension of the [published 0.685 result](https://github.com/1337isnot1337/solved-conjectures/blob/718ee3f30f088f2b516750fc74ff1367caced4ae/results/besicovitch-half/PROOF.md).

[The quantitative note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) gives a separate computer-assisted argument for a threshold of 0.685. It allows a radius above one and uses an endpoint of a nearly diametral segment as an extra centre in a second packing. It does not assume Lin’s classification. [The four-ball note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/growth.md) records another test using a nearly diametral pair. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/audit.md) records the checks and independent review. A [separate sharp result for four points](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/cycle.md) concerns the one-stable optimization problem. The threshold proof is [published](https://github.com/1337isnot1337/solved-conjectures/tree/718ee3f30f088f2b516750fc74ff1367caced4ae/results/besicovitch-half) as a partial theorem. The supporting notes on this branch concern the remaining questions.

## Two approaches to smaller constants

The [component argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/components.md) uses [triods](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/triod.md) and [endpoints](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/end8.md) in the separated-measure model. For $`c>2/\sqrt3`$ a disconnected support would have uncountably many points with singleton components in each nonempty relatively open compact piece. [A separate estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/line.md) isolates arc interiors at $`c\ge6/5`$. Here $`c`$ is twice the density parameter. These results restrict possible counterexamples. There is also a [lower bound on mass in terms of the gap to the complement](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/layers.md). An [extremal compact piece](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/transfer.md) exists in a suitable model if any disconnected model exists above the triod threshold. This compactness argument does not give a numerical upper bound for its mass divided by its gap. The totally disconnected case remains open.

For the [one-stable problem](https://arxiv.org/pdf/2404.17536v2#page=4), the four-point proof extends to [a neighbourhood of the extremizer](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/cloud.md) without a cardinality bound. [Five points](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/quad-plus.md) reduce to a pentagon, which [always admits a winning packing](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/pentagon.md) when a vertex is the origin. A [six-point calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/prism.md) excludes a pattern of two triangles. [The induced cycle argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/hole.md) applies even to an infinite configuration. [Using two choices of radii on each chain](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/bands.md) reduces the required radius to 24.5 and the maximum cycle length to 61 above the trapezoid threshold. This cycle can avoid the origin and have edges longer than one.

## The question

Let $`E`$ be a Borel subset of the plane with finite Hausdorff length. Suppose

```math
\liminf_{r\downarrow 0}
\frac{\mathcal H^1(E\cap B(x,r))}{2r}>\frac12
```

at almost every point of $`E`$ with respect to its length. Must countably many Lipschitz images of the real line cover $`E`$ up to a set of length zero?

See [Besicovitch (1928), p. 454](https://doi.org/10.1007/BF01451603) and [De Lellis, Glaudo, Massaccesi and Vittone, Conjecture 1.1](https://arxiv.org/pdf/2404.17536v2#page=2). Write $`\sigma`$ for the infimum of sufficient uniform lower-density thresholds with the non-strict inequality, as in their Definition 1.2. The [Besicovitch–Dickinson example](https://arxiv.org/pdf/2607.05206#page=2) gives $`\sigma\ge 1/2`$.

## Why allow a radius above one?

Suppose two parts of the support of a measure are a unit apart. A ball of radius at most one centred on one part misses the other part if the ball is open. This makes it possible to count masses from opposite parts even when the balls overlap in the ambient plane.

[Yongxi Lin's six-centre paper](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) studies packings with this unit cap. It identifies a particular arrangement where several choices of radii tie. At that arrangement one ball in a sibling pair can grow as the other shrinks. Increase one radius beyond one and check its distance from every other selected centre. If the balls are disjoint in the plane, we can count their entire masses without distinguishing parts.

## An obstruction on a box of configurations

Let $`e=(1,0)`$, and let $`J(x)=e-x`$. Define two rectangles

```math
\begin{aligned}
U &= [-0.817,-0.812]\times[0.578,0.582],
\\ V &= [-0.257,-0.253]\times[-0.691,-0.687].
\end{aligned}
```

Consider five centres, chosen independently in the indicated sets, and take the following radii in the same order.

```math
\begin{array}{c|ccccc}
\text{centre} & 0 & U & V & J(U) & J(V)
\\ \hline
\text{radius} & 0.17 & 0.82 & 0.56 & 0.29 & 1.09
\end{array}
```

**Lemma.** Suppose a Borel measure $`\mu`$ on the plane satisfies $`\mu(S)\le\mathrm{diam}(S)`$ for every nonempty bounded Borel set $`S`$. It cannot satisfy $`\mu(B(x,r))\ge c r`$ at all five displayed centre-radius pairs if $`c\ge 400/293`$.

**Proof.** For every pair of distinct columns $`i,j`$, write $`d`$ for the distance of the chosen centres and $`s`$ for the sum of their radii. Direct interval bounds give

```math
s\lt d\lt 4-s .
```

For clarity, subtract the coordinate intervals of the two columns. For each resulting interval $`[a,b]`$ take the lower and upper bounds $`\max(0,a,-b)^2`$ and $`\max(a^2,b^2)`$ for the squared coordinate difference. Sum the two lower bounds and the two upper bounds. Subtract $`s^2`$ from the first sum and subtract the second sum from $`(4-s)^2`$. The respective minima over the ten pairs are 3078 and 53855 millionths. [The integer check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/verify.py) works in thousandths before squaring.

Thus the five open balls are disjoint. Their union has diameter strictly below four, since twice the largest radius is also below four. The sum of the radii is $`293/100`$, so the union has mass at least four, a contradiction. $`\square`$

This lemma uses just the five lower bounds. For the transfer below, the radius 1.09 is available because one may take the original gap arbitrarily small relative to the range of radii in the density hypothesis.

## A conditional strict improvement

We give the dependency explicitly. Lin's [registered Lean project](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) gives $`0.6934`$. The sharper finite classification below is from the companion paper. We have not independently verified its certificates.

Set $`s_*=0.69330642182590487\ldots`$ as defined by the isolation box and two equations in that paper, and put $`c_*=2s_*`$. The finite hypothesis we use is the following.

* Label roots $`0,e`$ red and blue, respectively. Choose two children per root, each at distance at most one from its root, with each sibling distance at least $`c_*`$.
* A move selects both colours, gives the selected centres radii from zero to one, and requires disjoint open balls within each colour. Put

```math
D=\max_{i,j}\bigl(|x_i-x_j|+r_i+r_j\bigr)
```

  over selected indices, including equal indices.
* If every move satisfies $`c_*\sum_i r_i\le D`$, the children have Lin's equality configuration up to reflection, colour exchange and relabelling. In particular, after these symmetries they lie in the interiors of $`U,V,J(U),J(V)`$, respectively.

The last assertion about the rectangles follows from the coordinates in Lin's paper. In his notation, $`1.38661\lt c_*\lt 1.38662`$ and $`2.87374\lt B_*\lt 2.87375`$ suffice. The integer check also substitutes these intervals in his formulas with rational endpoints. It assumes the isolation bounds.

**Implication.** The finite hypothesis implies $`\sigma\lt s_*`$.

**Proof.** Suppose $`\sigma\ge s_*`$. Take $`s_n`$ increasing to $`s_*`$ from below, with $`s_n>1/2`$. By [De Lellis et al., Definition 6.4 and Proposition 6.5](https://arxiv.org/pdf/2404.17536v2#page=18), the compact Besicovitch pair condition at $`s_n`$ must fail. We use only that proposition, which precedes their packing argument. In particular, the choice of a single side at all radii discussed in [the separation note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/separation.md) is unnecessary.

Choose the leakage parameter $`1/n`$. After the radius range $`\lambda`$ is given, take the gap less than $`\lambda/3`$. Normalize by a similarity and divide the measure by the old gap. We obtain compact sets $`A_n,B_n`$ at distance one with closest points $`0,e`$ and a measure $`\mu_n`$ satisfying the following conditions.

1. Every nonempty bounded Borel set has mass at most its diameter.
2. Every open ball of radius $`0\lt r\le 2`$ centred on $`A_n\cup B_n`$ has mass greater than $`2s_n r`$.
3. Every open ball of radius $`r`$ meeting both sets has mass at most $`r/n`$ outside their union.

Choose red children in $`A_n\cap\overline B(0,1)`$ realizing its diameter, and choose blue children similarly at $`e`$. Both sibling distances are at least $`2s_n-3/n`$. Indeed the open unit ball at each root misses the opposite set, and the ball of radius three at the root meets both sets and bounds the leakage. Apply condition 1 to the compact intersection.

Pass to a convergent subsequence of the four children. The limit satisfies the distance conditions of the finite hypothesis. For any move there, keep its labels and decrease each radius by twice the maximum centre displacement at stage $`n`$, truncating at zero. The positive-radius balls of each colour remain disjoint. Each misses the opposite set and is contained in the ball of radius four about zero. Hence the portions in their own sets are disjoint across all selected indices, and the loss in counting their masses is at most $`24/n`$. Conditions 1 and 2 give

```math
2s_n\sum_i r_{i,n}-24/n
\ \le\ \max_{i,j}\bigl(|x_{i,n}-x_{j,n}|+r_{i,n}+r_{j,n}\bigr).
```

Zero radii contribute no mass. Passing to the limit proves the required inequality for the chosen move, and the same subsequence works for every move.

The finite hypothesis now places the four limiting children inside the specified rectangles after symmetries. The children at every sufficiently late stage lie in the same rectangles. Use the five-ball lemma directly at that stage. Condition 2 applies even to the largest ball, and $`2s_n>400/293`$ for large $`n`$. This is impossible. $`\square`$

The implication supplies no numerical gap below $`s_*`$, and its finite hypothesis is separate from Lin's verified rational bound. The five-ball obstruction itself is independent of that hypothesis.

# Log-concavity of Alexander coefficients for alternating links

OpenAI Codex and Cinna Davis · 27 December 2026 · **Partial result**

Write the Alexander polynomial of a nonsplit alternating link in consecutive degrees, starting at zero, and let $a_i$ be the absolute value of coefficient $i$. We prove
```math
                   a_i^2 \ge a_{i-1} a_{i+1}
```
for two classes of diagrams described below. The inequalities imply that the coefficients rise strictly to one central plateau and then fall strictly, allowing a constant sequence. These are cases of [Stoimenow’s and Fox’s conjectures](https://arxiv.org/pdf/2612.39215#page=2). The [general problem](https://github.com/1337isnot1337/solved-conjectures/issues/3039) remains open here.

[Werner Alois Stanggassinger’s paper](https://zenodo.org/records/25679032/files/paper.pdf#page=1) gives the trapezoidal shape for all alternating closed three-braids. Our two cases below use conditions on the checkerboard graph and prove the stronger coefficient inequalities within those cases. The diagram hypotheses matter when comparing the results.

**Prior finite computations.** [Stanggassinger’s version 6](https://zenodo.org/records/25523552/files/note.pdf#page=1) reports both the strict rise and fall around the plateau and log-concavity for prime alternating knots through 22 crossings. The paper describes exact coefficient calculations. Our two diagram criteria apply to links as well as knots and have no crossing cutoff. We have not repeated the enumeration.

[Suman Saurabh, June 2026](https://arxiv.org/pdf/2606.15256#page=1) proves trapezoidality for all four-strand Turk’s head knots and links $`\mathrm{Th}(4,q)`$ with $`q\ge1`$. Our criteria use the checkerboard graph and give the stronger coefficient inequality of log-concavity when they apply. We have not identified the entire four-strand family with either diagram class.

## Where the result applies

Take the checkerboard graph and its dual in [Boninger’s convention](https://arxiv.org/pdf/2608.28484). Keep the positive primal arrows on one side and the negative dual arrows on the other. Each side is balanced. In the block determinant for Boninger’s polynomial, their grounded Laplacians interact through a rectangular matrix $C$ obtained from the primal and dual incidences.

**Splitting a vertex.** On one side, cut the graph at connected components and at any choice of separating vertices. Each piece must be symmetric in the two directions, have zero interaction, or satisfy the following condition. At a ground vertex take the vector of outgoing neighbor multiplicities, ignoring loops. Its product with a difference of two vertices in one component on the other side must give that piece’s interaction matrix, up to a scalar. Incoming multiplicities work too. For example, a directed cycle can attach this way at two adjacent vertices. The other side is unrestricted.

The [split vertex theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/SPLIT.md) gives log-concavity with no bound on the total rank of $C$. It also proves all six coefficient comparisons in [Boninger’s Conjecture 1.7](https://arxiv.org/pdf/2608.28484). The proof builds a single directed graph with four balanced colors. Up to a positive constant and a Laurent monomial, its tree polynomial gives $P_K(x,y,z,w)$ when the split is on the positive primal side and $P_K(z^{-1},w^{-1},x^{-1},y^{-1})$ when it is on the negative dual side. The coefficient comparisons apply to $P_K$ in both cases, even after merging colors.

**Two marked vertices.** Suppose $C$ is a scalar times the product of a vertex difference within a component on each side. If each graph is built by joining directed cycles at single vertices, the marks may be arbitrarily far apart. The [two-mark theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/PAIRS.md) also covers mixtures of other pieces. Its polynomial inequality allows arbitrary nonnegative sums of contractions on trees of cycles. In mixtures, every pair with positive weight must satisfy the stated test after projection to the pieces. The key step passes from two cycles to a whole tree of cycles by intersecting intervals that certify log-concavity.

## What survives without the hypotheses

Introduce a variable $u$ multiplying both off-diagonal blocks of the determinant. Call the coefficient of $u^2$ the first layer. It has a rectangular coefficient table in which the two coordinates record an arrow count on each graph.

* For every diagram, each row and each column of a nonzero first layer has positive entries. If the corresponding graph after removing loops has cycle rank $\beta$, taking the $\beta$-th root of each entry makes the line concave. This also holds for every nonzero nonnegative sum of parallel lines. See the [planar forest argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/FIRST.md) and the [mixed volumes of consecutive hypersimplices](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/QUOTAS.md).
* When each side has just one connected piece after removing isolates, and the coupling has the cyclic three-mark form in the [first-layer proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/FIRST.md) with three distinct marks on each side, the same argument proves all six of Boninger’s comparisons, including inequalities between the two pairs of variables.
* A [mixed-volume formula for balanced colors](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/LEVELS.md) gives conditional log-concavity for alternating signed sums of Crowell’s winding-level counts.

For the Alexander polynomial one has to add contributions across the layers, or take the sum of the winding-level counts with **all signs positive**. Neither operation follows in general from the individual line inequalities.

## Evidence and prior work

[Proof review, sources and exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/REVIEW.md) compare these statements with earlier plateau bounds, twist results and the two-cycle case. OpenAI Codex developed the proofs and the finite checks. Separate internal readers reviewed the mathematical arguments.

**Lean status:** none. The proofs are written. The finite checks test examples independently of the proofs.

<details>
<summary>Citation</summary>

If you use these results, please cite OpenAI Codex and Cinna Davis, *Log-concavity of Alexander coefficients for alternating links* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-trapezoidal/README.md>, and <https://itsdavis.com/>. Please credit the prior results cited in the proofs when using them. Author profiles are at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

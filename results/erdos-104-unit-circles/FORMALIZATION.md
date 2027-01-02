# Lean formalization of the unit-circle bounds on algebraic curves

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean proof in [#4029](https://github.com/1337isnot1337/solved-conjectures/pull/4029) with Claude Opus 5.6. It covers the bounds for [three sites](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-104-unit-circles/ALGEBRAIC.md) and [two sites](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-104-unit-circles/TWO-SITES.md) on curves.

Every theorem of the two written proofs, [all three sites on curves](ALGEBRAIC.md) and [two sites on curves](TWO-SITES.md), is proved in Lean from three published incidence theorems. These three theorems are explicit hypotheses, so the formalization is **partial**. The unrestricted subquadratic bound for Erdős problem 104 is not part of it.

## Statements

The points lie in `EuclideanSpace ℝ (Fin 2)`. For a finite set $`P`$ of $`n`$ points, `unitCircles P` is the set of all unit circles that contain at least three points of $`P`$, and $`U(P)`$ is its cardinality. A point lies on a curve when it is a zero of a given nonzero real polynomial. The polynomial can be reducible and its zero set can be singular. All names below are in the namespace `Erdos104UnitCircles`.

- `card_unitCircles_le_degree`: there is an absolute constant $`K`$ such that $`U(P)\le K D^{39/2}n^{11/6}`$ if $`P`$ lies on a curve of degree at most $`D`$. It uses `RazSharirDeZeeuw`.
- `card_unitCircles_le_fixed`: for each $`D`$ there is a constant $`K`$ such that $`U(P)\le K n^{12/7}`$ if $`P`$ lies on a curve of degree at most $`D`$. This theorem and the next two items use `SolymosiZahl` and `RazSharirDeZeeuw`.
- `card_unitCircles_le_cover`: for each $`d`$ there is a constant $`K`$ such that $`U(P)\le K m^{9/7}n^{12/7}`$ if $`P`$ is covered by $`m\le n`$ curves of degree at most $`d`$. In `card_unitCircles_le_cover_add` the points of a set $`E`$ can lie outside the curves, and the bound has the additional term $`2\lvert E\rvert n`$.
- `unitCircles_isLittleO`: for fixed $`d`$ and sets with $`n\to\infty`$, the count $`U(P)`$ is $`o(n^2)`$ if $`m=o(n^{2/9})`$ curves of degree at most $`d`$ cover all points outside a set of $`o(n)`$ points.
- `card_unitCirclesThrough_le`: for each $`D`$ and $`\epsilon\gt 0`$ there is a constant $`K`$ with the following property. Let $`R,S,P`$ have at most $`n`$ points each, and let $`R`$ and $`S`$ lie on curves of degree at most $`D`$. The curves can coincide, and $`P`$ is arbitrary. Then at most $`K n^{15/8+\epsilon}`$ unit circles contain pairwise different points $`r\in R`$, $`s\in S`$, $`p\in P`$. This theorem and the next one use all three hypotheses.
- `card_unitCircles_two_on_curve_le`: for each $`D`$ and $`\epsilon\gt 0`$ there is a constant $`K`$ such that, for every $`P`$ and every curve of degree at most $`D`$, at most $`K n^{15/8+\epsilon}`$ unit circles contain at least three points of $`P`$ with at least two of them on the curve.

The theorems `unitCircles_finite` and `unitCirclesThrough_finite` show that the counted sets are finite.

## Published theorems used as hypotheses

- `RazSharirDeZeeuw` is [Theorem 1.1 of Raz, Sharir and de Zeeuw](https://arxiv.org/abs/1504.05012). An irreducible complex polynomial of degree $`d`$ that depends on each of its three variables has at most $`K d^{13/2}n^{11/6}`$ zeros on each $`n\times n\times n`$ grid, or its zero set, outside a proper subvariety, is locally described by the vanishing of a sum of three invertible analytic functions of the separate variables.
- `SolymosiZahl` combines [Theorems 1.3 and 1.4 of Solymosi and Zahl](https://arxiv.org/abs/2211.13294). The improved bound holds on real grids, or the polynomial does not involve one of the variables, or it has no power saving on complex grids. The last alternative is the form in which the exceptional additive case is used. The source notes that this case has quadratically many zeros on suitable complex grids.
- `SharirZahl` is [Theorem 1.3 with Definition 3.1 of Sharir and Zahl](https://arxiv.org/abs/1604.07877). It bounds incidences between points and curves without common components from an $`s`$-dimensional algebraic family. The family is a cone in the space of real coefficient vectors. Its dimension is $`s+1`$, measured by the Krull dimension of its coordinate ring, and its complexity is a bound for the degrees of the forms that define it. The source measures complexity by the degree of the variety, which is bounded in terms of $`D`$ and this bound.

## Proof

For three sites on curves, the proof follows the written argument with isotropic coordinates. A tangency at only one of the three sites rules out a local additive relation. Valuations on function fields replace smooth models and divisors.

For two sites on curves, `exists_multiplicity` is the trace lemma. Among pairs of free sites outside finitely many proper hypersurfaces of bounded degree, no $`M+1`$ have traces that share $`M+1`$ points. Here $`M`$ depends only on the degrees. The generic case uses the written derivation argument at the antipodal positions. The uniform bound comes from an ultrapower of $`\mathbb C`$ instead of quantifier elimination. The trace equations are resultants, and `exists_family_of_parameters` puts their real forms in a four-dimensional family. The count then uses pairs of witnesses with a common first site, as in the written proof.

The theorem `card_triplePoints_le` is the dual form. It bounds the points that lie on three different unit circles centered at points of $`R`$, $`S`$ and $`P`$, under the same three hypotheses.

[Lean source](../../lean/Conjectures/Erdos104UnitCircles.lean) · [Modules](../../lean/Conjectures/Erdos104UnitCircles/)

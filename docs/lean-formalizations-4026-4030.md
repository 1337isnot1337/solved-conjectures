# Triangle counts, nearly bipartite graphs, unit circles and polytopes

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed all five Lean formalizations with Claude Opus 5.6.

## Erdős–Purdy triangles on a sphere

Among $`n`$ points on a sphere, how many triples can form triangles of the same shape? The [partial Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/FORMALIZATION.md) bounds the count by $`2n^2`$ for every shape. For each $`n\ge 5`$ it constructs a set with at least $`n^{4/3}/160`$ right isosceles triangles. The stronger upper bound in the written proof still depends on six hypotheses in Lean. See [#4026](https://github.com/1337isnot1337/solved-conjectures/pull/4026).

## Erdős–Purdy triangle counts in even dimensions

Fix an even dimension of at least six. For all sufficiently large $`n`$, the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/FORMALIZATION.md) gives the exact maxima for congruent and similar triangles among $`n`$ points. Only equilateral triangles attain the congruence maximum. They also win for similarity in every even dimension above six. In dimension six, another shape beats them precisely when $`n`$ differs from $`12k`$ by one, two or three for some composite $`k`$. See [#4027](https://github.com/1337isnot1337/solved-conjectures/pull/4027).

## Gyárfás’s nearly bipartite graphs

A graph is nearly bipartite if every set of $`2t`$ vertices contains $`t`$ independent vertices. Gyárfás asked whether deleting at most five vertices always makes such a graph bipartite.

The [partial Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-nearly-bipartite/FORMALIZATION.md) verifies that a particular graph on 65 vertices needs five deletions. Five suffice when the graph has an odd cycle of length at most five, and for nearly bipartite subdivisions of Möbius grids with at least three rows and three columns. Lean also checks the finite calculations. The reduction from arbitrary graphs to those calculations remains outside the formalization. See [#4028](https://github.com/1337isnot1337/solved-conjectures/pull/4028).

## Unit circles through three points

How many unit circles pass through at least three of $`n`$ points in the plane? If all the points lie on a curve of fixed degree, the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-104-unit-circles/FORMALIZATION.md) bounds the count by $`O(n^{12/7})`$. If only two points of each triple must lie on the curve, the bound is $`O_{\varepsilon}(n^{15/8+\varepsilon})`$ for every $`\varepsilon>0`$. The constants may depend on the degree. Lean takes incidence estimates by Solymosi and Zahl and by Raz, Sharir and de Zeeuw as hypotheses. The second bound also uses an estimate by Sharir and Zahl. See [#4029](https://github.com/1337isnot1337/solved-conjectures/pull/4029).

## The simplex and augmented Chow polynomials

Fix the dimension of a polytope. For both the left and right augmented Chow polynomials, a simplex minimizes every $`\gamma`$-coefficient. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/augmented-chow-simplex-minimum/FORMALIZATION.md) assumes a numerical consequence of Karu’s relative hard Lefschetz theorem, called `KaruRHL` in the code. See [#4030](https://github.com/1337isnot1337/solved-conjectures/pull/4030).

Return to the [formalization index](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md).

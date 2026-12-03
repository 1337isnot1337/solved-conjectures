# Radial perturbations on a regular angular grid cannot be crescents

**Erdős #217, issue #1188. Partial geometric obstruction.** Fix a constant $`A<\infty`$. There is no sequence of planar general-position crescents of size $`n\to\infty`$ which, after a similarity, are contained within radial error $`o(1/N)`$ of the unit circle and whose polar angles lie exactly in a regular $`N`$-direction grid with $`N\le A n`$. The grid can have unused directions. This rules out radial-only thin perturbations of regular polygons, without assuming that all vertices on one angle gap have the same color.

Normalize the grid angles modulo a full turn. Write $`\epsilon_n=\max_p||p|-1|`$. We have $`N\to\infty`$, since at most two points can lie on any ray by general position. An edge of folded grid angle $`k/N`$, where $`0\le k\le\lfloor N/2\rfloor`$, has projected unit-circle chord length
```math
                            \ell_k=2\sin(\pi k/N).
```
Radial projection changes each length by at most $`2\epsilon_n`$.

## Macroscopic grid bands do not share a color

Fix $`0<\delta<1/4`$, and call an edge good if its angular gap is in $`[\delta,1/2-\delta]`$. A good edge has projected chord separated from the projected chord of every other gap index by at least $`c_\delta/N`$ for large $`N`$: by monotonicity it suffices to check adjacent indices, and along those short segments the derivative of $`2\sin(\pi u)`$ is bounded below by a positive constant depending only on $`\delta`$. Since $`4\epsilon_n=o(1/N)`$, any edge sharing the exact distance of a good edge therefore has the same grid gap.

For an isosceles apex of radius $`\rho`$ whose two legs have this good gap, put $`c=\cos(2\pi k/N)`$. If the base endpoints have radii $`R,S`$, equality of the two squared lengths gives the exact identity
```math
                    (R-S)(R+S-2c\rho)=0 .
```
The second factor is positive for large $`n`$, uniformly in good gaps. If $`c\le0`$ this is immediate; otherwise $`c\le\cos(2\pi\delta)<1`$, and use $`R,S\ge1-\epsilon_n`$, $`\rho\le1+\epsilon_n`$. Thus the base endpoints have *exactly* equal radii. This conclusion uses the exact angular grid rather than only weak angular convergence.

## The pin count contradicts the circle occupancy cap

At most three vertices share any exact radius, by no four concyclic. Consequently the total number of unordered equal-radius pairs is at most $`n`$, since $`\binom q2\le q`$ for $`q\le3`$. Each pair has at most two possible apices, by no three collinear on its perpendicular bisector. There are therefore at most $`2n`$ isosceles pins whose legs have a good angle gap.

For each vertex there are at most $`4\delta N+O(1)`$ grid directions outside the good gap range, accounting for the short-angle and near-antipodal neighborhoods. Each direction has at most two vertices, so there are at most $`4\delta N n+O(n)\le4\delta A n^2+O(n)`$ unordered bad edges. At every fixed color the vertex degrees are at most three, by no four concyclic on a circle centered at that vertex. Each edge can be a leg of at most four pins, counting the two possible apex choices and up to two other neighbors of that color at each choice. Thus the total number of pins is at most
```math
                             16\delta A n^2+O(n).
```
For a crescent the color with $`j`$ edges has at least $`(2j-n)_+`$ pins, by applying $`\binom d2\ge d-1`$ and summing the degrees. Summing over the ranks $`1,\ldots,n-1`$ gives $`n^2/4-O(n)`$ pins. Choose $`\delta`$ with $`16\delta A<1/4`$ to reach a contradiction.

## What the route does not settle

The proof cannot replace *exact* angular membership with merely small angular jitter. If the two angular gaps differ even within a single projected band, subtraction of the squared distances includes a cosine-difference term. An arbitrarily small such term can replace exact equality of the endpoint radii by approximate equality; near-equal radii do not violate general position. Radial errors on the scale $`1/N`$ or larger also allow nearby macroscopic gaps to mix. The result therefore does not exclude the abstract uniform-circle limit or arbitrary planar crescents.

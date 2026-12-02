# Exact isosceles budgets exclude the aligned two-packet square

**Erdős #217, issue #1188. Partial obstruction.** The concrete equal-weight horizontal two-packet profile of [the aligned rank-envelope witness](square-aligned-envelope-witness.md) passes the weighted-cover rank relaxation, but cannot occur in an asymptotic sequence of general-position crescents. The extra obstruction counts exact isosceles bases at several rank bands together. No diagonal degree-one caps are assumed.

## Geometry and color selection

Use the profile from the witness: four clouds of size $`m+o(m)`$ tend to the distinct square corners on the coarse scale. At a common smaller scale each cloud has two equal-mass packets, separated horizontally by $`a>0`$ in normalized coordinates. Within the side band all four center lengths have the same first-order anchor; within the diagonal band both center lengths have the same first-order anchor. Thus the offset graphs are those in the witness. Delete $`o(m)`$ vertices so that each packet is of radius $`o(s)`$ around its representative at the common scale $`s`$. Such deletions are possible by weak convergence to the two-point laws, shrinking the neighborhoods sufficiently slowly. The internal, side, and diagonal coarse bands are disjoint, as are their distinct prescribed first-order classes within each band.

Use two families of exact colors:
- **Signed:** side offsets $`\pm a`$ and diagonal offsets $`\pm a/\sqrt2`$. Together they carry $`2m^2+o(m^2)`$ edges. Each individual offset uses a matching on the eight packets consisting of two disjoint packet pairs, with $`2m+o(m)`$ vertices in its four packets.
- **Other counted:** all internal colors and diagonal zero-offset colors. Together they carry $`3m^2+o(m^2)`$ edges. The packet graph at any such color is a matching or a collection of same-packet loops: the internal band splits into within-packet edges at scale $`o(s)`$ and the interpacket edges at normalized distance $`a`$. Diagonal zero matches the same packet index across each coarse diagonal. For each such color there are at most $`4m+o(m)`$ vertices.

Only retained edges are used in the pin count, but $`j`$ always denotes the original rank. An exact color meeting these retained classes meets only one class. Every vertex has original degree at most three in one color, so the edges lost by deleting $`o(m)`$ vertices cost $`o(m)`$ at each color, and $`o(m^2)`$ in total. The original rank mass in each selected family is therefore its stated mass up to $`o(m^2)`$. Each signed rank also satisfies $`j\le3m+o(m)`$, from the degree-three cap on its $`2m+o(m)`$ active vertices.

In all the counted colors, each vertex has all its neighbors in a single packet, since the packet graph for that class is a matching or loops. Consequently **every counted pin has its two base points in the same packet**. Across all colors together, a base can have at most two apices by no three collinear points, and the apex of a given base determines the pin's exact color. The eight packets therefore supply at most
```math
 2\cdot 8\binom{m/2+o(m)}{2} = 2m^2+o(m^2)
```
counted pins. This budget is shared between the internal, side and diagonal colors; it cannot be allocated anew for each band.

## Rank lower bound

For a retained color with $`e`$ edges among $`N`$ active vertices, the pin count is at least $`(2e-N)_+`$, by summing $`\binom{d}{2}\ge d-1`$ and using nonnegativity. Normalize $`r=j/m`$ and put
```math
 f(r)=(2r-4)_+,\qquad g(r)=(2r-2)_+,\qquad h(r)=g(r)-f(r).
```
Up to a total $`o(m^2)`$ error, all counted colors pay $`m f(r)`$, and signed colors additionally pay $`m h(r)`$. The per-color error is $`o(m)`$ uniformly because the packet size deviations and the deleted-vertex degree bound are uniform.

The minimum baseline cost for counted mass $`5m^2+o(m^2)`$ is supplied by the cheapest rank prefix. Indeed the ratio $`f(r)/r`$ is nondecreasing for $`r>0`$. Compare missing rank mass below $`\sqrt{10}\,m`$ with added mass above, using the ratio at $`\sqrt{10}`$ as a constant exchange price and a total mass error $`o(m^2)`$. Riemann sums give a baseline of at least
```math
 m^2\int_0^{\sqrt{10}}f(r)\,dr-o(m^2)
 = (14-4\sqrt{10})m^2-o(m^2).
```

For the signed supplement, use the price $`2/3`$ per unit rank mass. On $`0\le r\le3`$, the function $`h(r)-(2/3)r`$ is negative only on $`0<r<3/2`$; it equals $`-(2/3)r`$ up to $`1`$ and $`(4/3)r-2`$ from $`1`$ to $`3/2`$. The remaining segment $`3<r\le3+o(1)`$ changes the normalized lower bound by $`o(1)`$. To lower bound the sum over signed ranks, start by charging $`2/3`$ times their total mass, and then allow *all* the available negative corrections, since each rank occurs at most once. The corrections have integral $`-1/2`$. Hence the supplement is at least
```math
 ( (2/3)\cdot2-1/2)m^2-o(m^2)=(5/6)m^2-o(m^2).
```
The combined lower bound has coefficient $`14-4\sqrt{10}+5/6>2`$, contradicting the shared packet-base budget. Numerically the excess is about $`0.1842m^2`$.

## Scope

The contradiction kills the explicit aligned profile, not every atomic square. It is insensitive to $`o(m)`$ packet size and placement errors but depends on the horizontal displacement, synchronized first-order anchors, and the indicated offset graphs ensuring every counted pin has a same-packet base. Arbitrary atom weights, larger packet support or multiple target packets at one offset can change the available base budget. The full [Erdős #217](https://www.erdosproblems.com/217) remains open.

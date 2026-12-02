# A singleton side-length group cannot survive diffuse diagonals

**Erdős #217, issue #1188. Partial obstruction.** In a balanced separated square with a common tight scale and one-sided diagonal caps, every first-order side-length group must contain at least two side pairs if the four diagonal projections are diffuse. Consequently the surviving center side-length pattern at this scale is one group of four or two groups of two. Earlier endpoint constraints alone excluded two adjacent singleton groups; the isosceles count below excludes even one.

## Set-up

Use the assumptions and group definition of [side-band extreme atoms](square-side-extreme-atoms.md). The groups are equivalence classes of center side lengths modulo bounded differences after division by the common tight scale $`s`$. Assume that each of the four limiting cloud laws has an atomless projection along its own center diagonal. Allow $`o(m)`$ outliers and $`o(m^2)`$ edge deletions as in the preceding notes. The center-scale cloud radii are $`o(D)`$, where $`D`$ is the center diameter.

Suppose $`H=\{AB\}`$ is a singleton side group. At both extremes its unique pair must supply endpoint atoms of mass at least $`2/3`$ at both clouds. Hence both side projections are point laws: having distinct upper and lower endpoints would require mass at least $`4/3`$ at those two endpoints. Each limiting cloud law in $`AB`$ is supported on a line perpendicular to its side. Its projection along the side's transverse direction is atomless, because on that line its own diagonal projection is a nonconstant scalar multiple of the transverse coordinate plus a constant.

## Rank count

Let $`D_{AB}`$ be the center length of the isolated pair. A fixed bounded first-order window about $`D_{AB}`$ contains $`m^2-o(m^2)`$ edges of $`AB`$, by convergence to a point offset. In that window the three other sides carry only $`o(m^2)`$ edges, since their center-length offsets diverge and each centered edge law is tight. The diagonal and internal bands are disjoint from it. Remove all non-$`AB`$ edges in the window, all low colors of original rank $`j\le2m`$, and all but the good colors that lose only $`o(m)`$ edges each. As in the previous note, the diagonal prefix bound and the slow loss threshold make the total discarded mass $`o(m^2)`$. If the retained colors number $`qm`$, their original ranks are distinct and $`>2m`$, and sum to $`m^2+o(m^2)`$. Since the cheapest $`qm`$ such ranks have asymptotic mass $`(2q+q^2/2)m^2`$,
```math
 q\le\sqrt6-2+o(1).
```

Count pins in these retained bipartite colors with apex in $`A`$. At each color of retained size $`j'`$, the degrees in $`A`$ give at least $`j'-|A|`$ pins using $`\binom d2\ge d-1`$. Thus their total is at least
```math
 (1-q)m^2-o(m^2)\ \ge\ (3-\sqrt6)m^2-o(m^2).
```

## Geometric cap

The base in $`B`$ of each such pin has at most two apices, since a perpendicular bisector contains at most two points. If there are two apices in $`A`$, their joining line is that bisector. Its direction is asymptotically longitudinal for side $`AB`$: the base chord is perpendicular to the segment from its midpoint to either apex, and that segment makes angle $`o(1)`$ with the center side axis uniformly at the center scale. Hence the apices' transverse coordinates differ by $`o(1)`$ after normalization by $`s`$ when both normalized positions remain in a bounded ball. The number of unordered apex pairs with this property is $`o(m^2)`$ by tightness and the atomless transverse limit. More explicitly, first discard pairs involving points outside a sufficiently large fixed normalized ball at an arbitrarily small cost in pair density; then use product weak convergence for closed transverse difference strips and let their width tend to zero.

The same apex pair cannot be charged by two different bases. The perpendicular bisector line determines at most one base, since two distinct reflected pairs around the same line would give four concyclic points or three collinear points. This is the injection in [two-cluster bisectors](two-cluster-bisectors.md). Thus the $`B`$ bases contribute at most $`\binom{|B|}{2}+o(m^2)=m^2/2+o(m^2)`$ pins. This contradicts the lower bound since $`3-\sqrt6>1/2`$.

## Remaining gap

The pin contradiction uses an isolated first-order side-length group, not a single maximizing side at one end of a shared group. With two or more pairs in the same group, ranks can be shared, sometimes at different apex clouds. The proof does not eliminate those grouped square cases, justify the original diagonal caps without hypotheses, or resolve the unrestricted conjecture.

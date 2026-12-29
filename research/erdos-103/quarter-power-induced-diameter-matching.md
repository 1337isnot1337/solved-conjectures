# A quarter-power induced matching of diameters

**Related work.** [Mingyu Jeong, Remark 3.5](https://hexagonmath.org/pdf/2612.00324v1#page=18) also uses a cubic hull-length estimate to control the longest side. The additional step here selects diameter pairs and excludes other diameter edges between their endpoints.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This improves the induced-matching exponent in the [circular-minor checkpoint](circular-minors-diameter-matching.md) from $`1/8`$ to $`1/4`$. The argument does not assume any cut in the contact graph.

**Proposition.** At a finite-multiplicity order $`n`$, the diameter graph of every exact optimizer has an induced matching of size $`\Omega(n^{1/4})`$.

## Cubic bounds on normal turns and on radial gaps

Let $`K`$ be the hull, $`D=D(n)`$, and $`R=D/2`$. We have $`A(K)\ge \pi R^2-O(D)`$ by the [packing area comparison](hull-endpoint-density.md). Write the support function as $`h(\theta)=r+g(\theta)`$, where $`r=P(K)/(2\pi)`$, and choose the origin to remove the first sine and cosine harmonics of $`h`$. Thus $`g`$ has zero mean and no first harmonic. Also $`r\le R`$ by the Cauchy perimeter formula, since every width is at most $`D`$.

For completeness, the polygon support identities are $`\int h=P(K)`$ and $`\frac12\int(h^2-(h')^2)=A(K)`$, with all integrals over a full turn. Between consecutive edge normals the support point is a fixed vertex, so $`h''=-h`$ there, and $`h'`$ jumps upwards by the corresponding edge length at each edge normal. Integrating $`h''`$ piecewise gives the perimeter identity. Integrating $`(hh')'=(h')^2-h^2`$ piecewise gives $`\int(h^2-(h')^2)=\sum_e\ell_e h(\theta_e)=2A(K)`$, the last equality being the area boundary formula.

By Fourier expansion (or the periodic Poincaré inequality on modes of order at least two), $`\int g^2\le\frac14\int(g')^2`$. Consequently
```math
 \tfrac38\int (g')^2
 \ \le\ \pi r^2-A(K)
 \ \le\ \pi R^2-A(K)=O(D).
```
This also shows $`r\ge R-O(1)`$. Zero mean and Cauchy–Schwarz give $`\|g\|_\infty\le\sqrt{2\pi}\|g'\|_2=O(\sqrt D)`$, so all support values are at least $`R-O(\sqrt D)`$. In particular the chosen origin is interior for large $`D`$ and every hull vertex has norm $`\gg D`$.

Let $`\alpha_b`$ be the length of the normal interval at vertex $`b`$, i.e. its exterior turning angle. On this interval $`g'(\theta)=b\cdot(-\sin\theta,\cos\theta)`$. For any interval of length $`\alpha\le\pi`$ the integral of $`\sin^2`$ over a shifted interval is at least $`(\alpha-\sin\alpha)/2\gg\alpha^3`$. Thus summing over the vertex normal intervals,
```math
                \sum_b\alpha_b^3=O(1/D).                   \tag{1}
```
For the same origin, let $`\gamma_i`$ be the cyclic radial-angle gaps between consecutive hull vertices. Each gap is at most $`\pi`$, since the origin is interior, and the edge length spanning that gap is at least $`cD\gamma_i`$ by the lower bound on the two radii and the law of cosines. The [cubic hull-edge budget](cubic-edge-budget.md) now yields
```math
                \sum_i\gamma_i^3=O(1/D).                   \tag{2}
```
Together (1) and (2) give cubic controls on two different angular parameters; bounding only the maximum gap would give a weaker exponent.

## A maximal ordinary matching must have many edges

A diameter partner $`b'`$ of $`b`$ satisfies that the vector $`b-b'`$ is in the outward normal interval at $`b`$. Indeed any site with projection strictly beyond $`b`$ along $`b-b'`$ would be farther than $`D`$ from $`b'`$. Thus the directions of all the diameter vectors at $`b`$ lie in an interval of length $`\alpha_b`$, and the Euclidean distance between any two of its partners is at most $`D\alpha_b`$. Their rays from the chosen origin therefore all lie in one arc of length $`O(\alpha_b)`$: fixing one partner, radial normalization on points of norm $`\gg D`$ bounds angular difference to it by a constant times Euclidean distance divided by $`D`$. One can use a singleton for degree one, or a full circle if the claimed upper bound exceeds its length.

Take a maximal ordinary matching with $`k`$ edges. Every hull vertex is incident to a diameter by [finite multiplicity](hull-endpoint-density.md), and every unmatched hull vertex has a neighbor among the $`2k`$ matched endpoints, by maximality. The hull directions are therefore covered by the singleton rays of the matched endpoints and at most $`2k`$ arcs of the form just described. The total arc length is $`O(k^{2/3}D^{-1/3})`$ by (1) and Hölder. The complementary intervals number at most $`4k`$; none contains a hull direction, so each lies in a consecutive radial gap. The sum of their length cubes is at most the sum in (2), even if several complementary intervals lie in the same gap. Another application of Hölder bounds the complementary length by $`O(k^{2/3}D^{-1/3})`$. As the union and its complement make a full turn, $`2\pi=O(k^{2/3}D^{-1/3})`$. This gives $`k=\Omega(\sqrt D)`$.

## From a matching to an induced matching

There are at most $`2k`$ diameter edges on the $`2k`$ selected endpoints, by the [planar diameter graph bound](https://users.renyi.hu/~p_erdos/1946-03.pdf#page=2); these endpoints have diameter exactly $`D`$. Make a conflict graph on the $`k`$ matching edges, adjacent when there is an additional diameter between their endpoints. It has at most $`k`$ conflict edges. A random vertex ordering and the rule to keep a vertex when it precedes all its neighbors gives an independent set of expected size $`\sum_j1/(1+d_j)\ge k/3`$, by Cauchy–Schwarz and the average degree bound. The corresponding diameter edges form an induced matching of size $`\Omega(\sqrt D)=\Omega(n^{1/4})`$, using $`D(n)\gg\sqrt n`$.

In particular, at such an optimizer one must delete $`\Omega(n^{1/4})`$ sites to remove all original diametral pairs. This is an intrinsic deletion statement about that configuration, not a plateau result for $`D(n)`$ and not a bound on the number of incongruent optimizers. The [effective-stress bound](circular-minors-diameter-matching.md) applies to this larger induced matching, but the missing link between effective weights and diameter forces remains.

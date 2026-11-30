# A circularly clustered metric palette with no forced global shortage

Barrier example for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is an **abstract metric**, not a Euclidean counterexample. It checks whether the palette budget, arbitrary additive proximity to Euclidean geometry, short-label crowding, and alternating-cycle scarcity alone could force more labels. They cannot.

For K=2^j≥8 and odd m≥3, the construction has n=Km vertices, n+m distinct positive distances, no isosceles triples, and angular mesh O(1/K). The distances can be made arbitrarily close additively to those of distinct points on a Euclidean circle. With m→∞ the construction exhibits short-label bunching and the localized o(n³r²) four-cycle bound at every r≥1/K. It also has o(n⁴) equal-side-vector triangle pairs. These properties hold simultaneously, without a probabilistic choice.

## 1. The color inventory

Write vertices as (i,x), with i in Z/K and x in Z/m. Put center i at angle 2πi/K on the circle of radius 1/2. Each unordered edge between different centers has unsigned offset k in [1,K/2], where k=min(|i−i'|,K−|i−i'|) in cyclic representatives.

For k<K/2, the site graph with edges i—(i+k) consists of disjoint cycles of length K/gcd(K,k), an even number. Alternate two lanes along every cycle. Thus at each site a lane determines exactly one neighboring site for that offset. For k=K/2 keep just one lane. Give a cross edge the color (offset, lane, x+x' mod m). For intra-site edges use offset zero and two lanes, assigning the entire site to one lane by parity of i, and again color by the sum x+x' mod m.

Every color is a matching: at a vertex and fixed offset/lane, the neighbor's site is fixed (possibly the same site), and the known sum determines the other residue. At a site there are exactly m−1 internal labels, missing only the color with sum 2x within its lane for pin (i,x). Every label of every category occurs somewhere; for the internal sum s choose x other than the unique solution to 2x=s mod m, possible since m≥3 is odd. The total number of colors is
~~~
2m(K/2−1) + m + 2m = n+m.
~~~
The deficit parameter defined as in the Euclidean question is δ=(m+2)/n, of order 1/K. In particular these inventories do not assert a vanishing ratio of slack to block mass.

## 2. Make the colored table an honest abstract metric

For each positive offset k give its colors distinct numerical values arbitrarily close to c_k=sin(πk/K), keeping intervals for distinct offsets disjoint. Give the two internal palettes distinct values inside [ε,1.1ε] for arbitrarily small positive ε. Choose each positive-offset perturbation much smaller than ε. At k=K/2 choose the perturbed values in [1−ε²,1] with one exactly one; elsewhere choose the perturbations small enough that no distance exceeds one.

All distances are symmetric and positive for distinct vertices. Every triangle with three distinct sites has a positive strict triangle-inequality margin for the center distances (a line meets the circle in at most two sites). There are finitely many site triples, so sufficiently small perturbations preserve all those margins. For a triangle with two vertices in one site, its two long lengths differ by less than ε, while the short length is at least ε and less than the sum of the long lengths. A triangle entirely in one site has all lengths in [ε,1.1ε], so it also satisfies the strict inequalities. Thus the table is a metric, and properness of the coloring implies every triangle has three distinct distances.

To give distinct comparison positions, place m generic points in each arbitrarily small angular neighborhood of its center, on the comparison circle. The center chord approximation of the assigned metric tends to zero uniformly as ε and the cluster size decrease. This does not identify any of the assigned exact labels with the actual Euclidean lengths. The regular site mesh has discrepancy O(1/K) and gap O(1/K), even after the tiny shifts. In fact for m≥11 the assigned metric cannot embed isometrically in the plane: the m points of a site would have mutual distances at least ε and all lie within 1.1ε of a fixed one. Disjoint disk interiors of radius ε/2 around them would fit inside a disk of radius 1.6ε, giving m≤(3.2)²<11 by area.

## 3. Both short-label bunching and sparse two-color cycles

An interval of lengths [ar,br] with fixed 0<a<b and r≫1/K, r→0, meets Θ(Kr) positive-offset bands. It contains Θ(nr) distinct assigned labels, clustered into O(Kr)=o(nr) intervals. Their widths can, for example, be taken smaller than K^(-10) by choosing the numerical perturbations sufficiently small. This suffices for the subcubic width at every r≥1/K. Likewise an interval [1−r²,1] for r≥1/K and r→0 meets O(Kr+1) near-diameter offsets, by the quadratic chord deficit at the diameter. For r≫1/K the leading palette constants agree with the radius-1/2 chord law, since each nonendpoint offset contributes 2m labels and the endpoint offsets alter counts by O(m). Rows differ from the global list by at most m+1 labels.

Consider any ordered alternating four-cycle in two colors with vertices (i_l,x_l), 1≤l≤4. Its site tuple is specified up to an absolute bounded number of choices by i₁ and the two offsets: choose signs for each step (a zero offset gives no site move). For any such tuple the two alternating color equalities imply, independently of matching lane requirements,
~~~
x₁+x₂ = x₃+x₄,      x₂+x₃ = x₄+x₁       (mod m).
~~~
These equations force x₁=x₃, x₂=x₄ since m is odd. Thus there are at most m² residue tuples for any site tuple. Restriction to distinct vertices or matching lanes can only lower the count. With O(K) offsets allowed in general this bounds all alternating four-cycles by O(K³m²)=O(n³/m). With only O(Kr+1) near-diameter offsets it improves to O(K(Kr+1)²m²)=O(n³r²/m) for r≥1/K. In particular the estimate also covers cycles that use both signs of the near-diameter normal offset.

Similarly, for any ordered triangle, a second triangle with the same ordered three labels has at most O(K) possible site tuples: choose the first site and signs for two site moves. For each such site tuple the three given sums determine all three residues uniquely (subtract one equation from the sum of the other two and divide by two, possible mod m). The number of ordered equal-side-vector triangle pairs is therefore O(n³K)=O(n⁴/m).

## 4. What this rules out and what it does not

The short-label clusters do not force another part of this metric palette to acquire more than the near-floor number of labels. The model also meets the order-of-magnitude crowding and cycle-scarcity consequences without having a Euclidean realization of its assigned exact distances. Therefore a proof based only on these weakened properties would need an additional input. This does not show that exact chord identities, additional small-scale shape constraints, or Euclidean incidence theorems fail on the real problem.

The [checker](verify_synthetic_clustered_palette_barrier.py) builds the graph coloring, verifies properness and the color count, and checks the four-cycle and equal-triangle energy upper counts on finite inventories.

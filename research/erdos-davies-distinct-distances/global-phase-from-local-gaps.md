# Angular gap and discrepancy at the palette-slack scale

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Use δ=(Δ−n+2)/n and the diameter-one, centroid-zero normalization. For sufficiently small δ, both the maximum angular support gap g and the empirical discrepancy on all angular arcs are O(δ). This does not bound δ away from zero.

## 1. Bulk windows determine allowable local phases

Suppose g/δ→∞ on a near-floor sequence. Pass to the subsequence of the [local gap theorem](gap-scale-tangent-rigidity.md), with one or two uniformly narrow, uniformly massive clusters per period. Write P=1 in the single-phase case and P=1+d in the two-phase case. Designate one anchor in each period: choose a pin in each cluster for the single-phase case, or in each cluster immediately preceding the smaller gap in the two-phase case. Write their lifted angles as x_i in increasing order. There are k anchors per circle; x_(i+k)=x_i+2π and x_(i+1)−x_i=(P+o(1))g uniformly. Define a continuous piecewise-linear lift Φ by Φ(x_i)=i. Its derivative on every linear piece is (1+o(1))/(Pg) uniformly. At every original point angle θ we have Φ(θ) modulo 1 uniformly o(1) from the offset set C={0} or C={0,d/P}, respectively. Each cluster has angular mass (m+o(1))g for a fixed m>0.

Fix t in J=[π/3,2π/3], and fix x_0 as reference pin. For pins p at x_i and p_0 at x_0, compare the empirical measures of folded angles from those pins in the bulk coordinate
~~~
u = (folded angular separation − t)/g.
~~~
On every bounded u window, the integral difference of any given smooth compactly supported test is o(g), uniformly in i and t. Indeed compare the actual distance rows with the test in the same rescaled coordinate using reference inverse chord length. The difference of tested actual row averages is O(δ), from the omitted palette labels. Changing actual lengths to angular chords incurs O(δ/g) in the individual tested values and only on O(g) mass, by the local mass bound and the bounded inverse chord derivative in the bulk. These bounds also hold for moving translates of a fixed test while their supports stay in a fixed bounded u range.

For each i choose a left anchor a within (P+o(1))g of x_i+t, and put u_i=(a−x_i−t)/g. The cluster of a contributes (m+o(1))g to the row at x_i within o(1) of u_i. Consequently u_i must be within o(1), uniformly, of some folded angular separation in the reference row in the u coordinate. Otherwise on a contrary subsequence place a fixed nonnegative bump centered at u_i with small fixed support missing the reference angles. Its actual projected empirical integral difference would be at least c g. This contradicts the test estimate, which is uniform also over those bumps. The reference angles in that bounded u range belong to the two windows about x_0+t and x_0−t. Modulo P, their folded offset u lies within o(1) of one of at most four phases: in the forward branch,
~~~
u/P = c−Φ(x_0+t)+o(1) (mod 1), c in C;
~~~
in the backward branch,
~~~
u/P = Φ(x_0−t)−c+o(1) (mod 1), c in C.
~~~
These expansions use only the uniform slope of Φ on a bounded number of local periods and the known phases of point angles. The selected anchor a satisfies u_i/P=−Φ(x_i+t)+o(1) modulo 1. Hence all Φ(x_i+t) modulo 1 lie near a common set of at most four phases. The error tends to zero uniformly in t and i.

## 2. Lift the local constraints to a genuine global grid

Successive Φ(x_i+t) modulo 1 are at distance o(1) from one another, because the integrated slope on [x_i+t,x_(i+1)+t] gives 1+o(1). An ordered list whose successive jumps are at most ε and which lies within ε of at most four points of a circle has diameter O(ε): double those neighborhoods so successive entries are in the same connected component, whose length is at most 16ε. This argument allows the allowable phases to approach one another. Thus Φ(x_i+t)−i modulo 1 is uniformly o(1) from a single phase, for each t in J.

For arbitrary x between x_i and x_(i+1), the difference between Φ(x+t)−Φ(x) and Φ(x_i+t)−Φ(x_i) is o(1), by the same uniform slope estimate. For fixed t, the real function Φ(x+t)−Φ(x) is continuous in x; its mod-one range lies in an arc of length o(1), so its real oscillation is o(1). Its mean over the circle is kt/(2π), because Φ(x)−kx/(2π) is periodic. We have proved
~~~
Φ(x+t)−Φ(x) = kt/(2π)+o(1)
~~~
uniformly in x and t in J. Subtract the equations for two shifts from J to cover all increments in [−π/3,π/3], then telescope a bounded number of such increments to cover [−2π,2π]. It follows that Φ(x)=Φ(0)+kx/(2π)+o(1) on an entire circle.

This places every point angle within o(1/k) of one or two regular angular meshes of order k, with the second mesh at phase d/P if present. The radial error O(δ)=o(1/k) gives the corresponding common-radius polygon fit. Since kδ→0, this contradicts the [one- and two-grid exclusion](angular-discrepancy-bound.md). Thus g=O(δ).

## 3. Convert gap control to discrepancy

The [short-window spectral estimate](short-window-spectral-bound.md) now applies for all K up to c/δ, for an absolute c>0 small enough. For each dyadic frequency block J₀≤j<2J₀ with 8J₀≤c/δ, choose K=8J₀. The result gives
~~~
sum_(J₀≤j<2J₀) |M_j|²/j = O(δ² J₀).
~~~
Sum the dyadic blocks up to a cutoff L of order 1/δ. Erdős–Turán applied to the pair-angle law (whose moments are |M_j|²) gives its arc discrepancy O(1/L + δ² L)=O(δ). As in the [palette CDF comparison](palette-distribution-rate.md), a radial shift O(δ) and palette TV error ≤δ transfer this to an O(δ) CDF error in any fixed short-to-middle chord range where the circular chord CDF is Lipschitz, including at zero. Every actual distance row is O(δ) from the palette CDF. Therefore all occupied-center angular balls of radius at most π/2 have discrepancy O(δ). Passing to arbitrary centers by the gap bound and splitting longer arcs, as in the [arbitrary-center transfer](angular-gap-transfer.md), proves the asserted empirical angular discrepancy.

**Scope.** The new proof excludes angular gaps larger than the slack scale. At g=O(δ), the row's error O(δ) is comparable to the mass of a local cluster, so the phase decoding by exact common profiles no longer applies. The proven result remains compatible with the earlier o(δ)-diameter cluster covers. It is not a resolution of the near-floor case or of the conjecture.

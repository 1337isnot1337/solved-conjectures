# From short pinned counts to discrepancy at every angular center

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This improves the earlier [angular discrepancy rate](angular-discrepancy-bound.md), not the conjectured distance lower bound.

Normalize an isosceles-free n-point set to diameter one and centroid zero. Put δ=(Δ−n+2)/n and b=(δ log(2/δ))^(2/3). For sufficiently small δ, the empirical angular discrepancy is O(b), and the largest empty angular arc has length O(b). Also, if a distance scale ρ→0 satisfies ρ/b→∞, then the number of distinct labels up to tρ, divided by nρ, tends to 2t/π for every fixed t≥0. This holds uniformly in pins when only that pin's labels are counted.

## 1. The palette estimate includes the short endpoint

Let F be the CDF of the uniform law on the global palette including zero. The [palette distribution theorem](palette-distribution-rate.md) compares F to the radius-R chord law G_R, up to vertical error O(b) and horizontal shift O(δ), with R→1/2 the root mean squared radius. On the entire interval from zero through any fixed positive chord angle less than π, the function G_R is uniformly Lipschitz in distance (extend by zero below distance zero). Hence the vertical error alone is O(b) there, including near zero.

Each pinned row has n distinct labels and misses s=Δ−n+1 labels in the same global list. Thus the normalized CDF of its distances differs from F by O(δ) uniformly. Since projecting endpoints radially moves them by O(δ), a pinned CDF for folded angular differences is sandwiched between the actual CDFs at the model chord length shifted by ±O(δ). The expected law of the model chord at angle r has CDF exactly r/π. Using the bounded derivative of the chord inverse on this short-to-moderate interval gives, for every occupied angle x and 0≤r≤π/2,
~~~
| μ([x−r,x+r]) − r/π | ≤ C b,
~~~
with joins interpreted on the circle. The same estimate for open or half-open intervals follows by limits in the radius; possible endpoint atoms each have size O(b) by the estimate at radius zero on occupied angles.

For lengths at most tρ, the palette and pinned errors O(b) are o(ρ). The chord CDF satisfies G_R(tρ) = (tρ)/(π R)+O_t(ρ³) as ρ→0, giving the stated short-tail limit. The ratio between the global palette size and n tends to one, so the choice of n for normalization is valid.

## 2. Endpoint counting eliminates large gaps

The following elementary step uses count estimates only at occupied angles, not at uniformly chosen or arbitrary centers. Let μ be supported on a finite nonempty angular set and suppose that at every occupied x the symmetric radius-r arc has mass r/π+O(E), with absolute error at most E for 0≤r≤π/2. We show directly that the maximum support gap is O(E).

For explicit quantitative control, put the left endpoint of a gap at 0 with the gap to its right. Write a=min(gap length/6, π/20). There are no support points in (0,4a]. The counts centered at 0 at radii a and 2a differ by a/π up to 2E. If a>2π E, their difference is positive, so some occupied y belongs to [−2a,−a). Write y=−v, a<v≤2a, and use radius v+a. Its left end is −(2v+a) and its right end is a, inside the gap. Its mass therefore equals that of [−(2v+a),0]. This is exactly the symmetric ball centered at 0 of radius 2v+a up to its empty positive side; its radius is at most 5a≤π/4, and 2v+a is strictly less than the gap length. The two ball estimates then yield
~~~
v/π ≤ 2E.
~~~
This is impossible since v>a>2π E. In particular, taking a=min(gap length/6,π/20) gives maximum gap O(E) once E is sufficiently small.

## 3. Fill in virtual centers

Every angle is now within O(E) of an occupied center. For intervals of radius at most π/3, compare the ball at an arbitrary center with the balls at its nearest occupied center with enlarged and shrunken radii. The radius shifts by at most O(E). This gives uniform arc discrepancy O(E) at all such radii, including radii smaller than the shift by comparison with the enlarged ball alone. An arbitrary arc can be partitioned into a bounded number of arcs of these lengths, with endpoints dealt with by half-open conventions. Thus the full angular discrepancy is O(E). Apply this to E=C b from Section 1. In particular, ordering points by angle gives a spanning cyclic walk with step lengths O(b): their radial deviations are O(δ), and successive angular separations, including the wrap, are O(b). Repeated angles cause no problem.

**Remaining gap.** This argument proves occupancy and distribution only at angular scales larger than the error O(b). It gives no spacing lower bound or upper bound on arbitrarily fine cluster sizes. It does not control the distribution of distances at scales ρ=O(b), and it does not rule out Δ/n→1.

The [checker](verify_angular_gap_transfer.py) tests the occupied-center discrepancy and resulting largest support gap on exact cyclic coordinates.

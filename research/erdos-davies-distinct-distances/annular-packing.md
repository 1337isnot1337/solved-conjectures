# Angular packing obstruction in thin annuli

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This does not resolve the full problem or the general circle-limit case.

**Annular packing theorem.** Fix constants C and B. Suppose isosceles-free planar sets A have n points, n tending to infinity, and at most Cn distinct distances. For each A choose any circle of positive radius R. Take the points with radial error at most BR/n and divide the angles about the chosen center into n equal half-open bins. The number of bins occupied by these points is o(n), uniformly over the choices of circle and angular origin. In particular a linear-sized portion of a hypothetical few-distance set cannot be in that annulus and also angularly separated at scale 1/n. The theorem does not require regular polygon spacing, a weak limit, or a restriction on the points outside the annulus.

## Dispersion with group labels and partial translations

The [cyclic-offset theorem](cyclic-offset-dispersion.md) used total permutations by cyclic shifts. The same conclusion holds for injective labels in any group G, without a bound on the size of G. For a point x let l(x) denote its label. For each ordered segment xy, take its offset to be l(x) inverse times l(y). If N(k,d) counts segments of offset k and length d, then
~~~text
sum over k,d of N(k,d)^2 = o(n^3).
~~~

For each s in G let f_s be the partial map x↦y defined when l(y)=s l(x) is a label of A. This map is injective. Write t_s for its domain size and P_s for the number of ordered positive distances that it preserves on its domain. The sum on the left is exactly the sum of P_s: two ordered segments have equal offsets precisely when one is the left translate of the other, and the translate is unique. Also the sum of t_s is n², since every ordered pair (x,y), allowing x=y, belongs to a unique partial map. Only finitely many s contribute.

If the sum of P_s were at least c n³ on a subsequence, discard those s with P_s≤εn². Since P_s≤t_s², each discarded term is at most sqrt(ε) n t_s. Their sum is at most sqrt(ε)n³, so a fixed small enough ε leaves Ω(n³) in the remaining terms. Each is at most n², giving Ω(n) partial maps with dense preservation graphs.

The three-anchor and conic-cap argument from [the cyclic theorem](cyclic-offset-dispersion.md#dense-partial-preservation-forces-a-large-exact-agreement-set) applies to each such partial map: build the preservation graph on its domain, or add the other vertices as isolated ones. Ordered triples with collinear images are still o(n³), since the partial map is injective. Thus each retained partial map agrees with an exact isometry on Ω(n) of its domain, with a uniform positive lower bound on the fraction. Different partial maps have different images wherever both are defined at the same x. So a fixed isometry can account for at most a bounded number of them. The same orientation argument as in the cyclic theorem then yields Ω(n) distinct rich direct isometries. If many selected isometries reverse orientation, compose each with the inverse of one whose image-overlaps have large average. This contradicts the [very-rich motion bound](very-rich-motions.md). This proves dispersion for arbitrary group labels.

## Annular application

Suppose at least ρn angular bins are occupied, with ρ fixed and positive, along a putative subsequence. Choose one point from each occupied bin to form a subset S of size m≥ρn. Translate and scale the chosen circle to the unit circle. All of S now has radial error at most B/n. The subset remains isosceles-free and has at most (C/ρ)m distances, so the dispersion just proved applies to S. Label each point by its bin in the additive group of integers modulo n. This is injective, regardless of where within its bin the angle lies.

A positive fraction of all ordered segments in S have shorter-arc angular separation β bounded away from both 0 and π. Indeed, for any pin and fixed small δ>0, the other endpoint angles with β≤δ or β≥π−δ lie in two arcs, each of length 2δ. As there is at most one point per bin, there are at most 2δn/π+O(1) such endpoints at a pin. Taking δ small in terms of ρ leaves at least half the ordered segments for large n.

Each retained segment of length d satisfies
~~~text
|d − 2 sin(β/2)| ≤ 2B/n.
~~~
The inverse of the model chord map on the retained interval has a bounded Lipschitz constant, since its derivative in β is cos(β/2)≥sin(δ/2). Thus for any one actual d the possible β of retained segments lie in an interval of width O(B/n), with constants allowed to depend on ρ. A directed angle difference lies in this interval or its reflected interval modulo 2π. Replacing the two endpoint angles by the bin lower endpoints changes the directed difference by at most 2π/n in circular distance. Consequently a given d occurs at only O(1) directed label offsets among the retained segments. They occupy O(m) (offset,length) cells in total, as the number of global lengths is O(m). Cauchy–Schwarz on the Ω(m²) retained segments gives Ω(m³) in the sum of squared cell counts. This contradicts group dispersion.

The uniform statement follows by selecting a violating sequence of circles and angular origins if the occupancy bound failed. As another formulation, if at least a fixed positive fraction of points lie in such a thin annulus and the sum of squared angular bin occupancies there is O(n), Cauchy–Schwarz gives Ω(n) occupied bins. Therefore such a family must determine a superlinear number of distances.

**Obstacle that remains.** Weak convergence to uniform arclength need not control these microscopic bins. For example, choose k tending to infinity with k=o(n), and put groups of points very near the k equally spaced angles. The weak limit can be uniform although only o(n) of the n bins are occupied. This describes the geometry only, not a construction with few exact distances. Wide annuli are also not controlled: the chord uncertainty in bin units grows with the radial width times n.

The [supporting check](verify_group_offset_dispersion.py) verifies the exact autocorrelation and partial-domain identities for arbitrary finite dihedral group label subsets. It checks a noncommutative setting to distinguish the left-translation convention from its reversal. It is not used to prove the asymptotic result.

# Bichromatic constraints inside a single near-diameter branch

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Normalize diameter to one and write δ=(Δ−n+2)/n. Let r→0 with δ/r→0.

Fix a completion L and take two blocks P,Q of input points whose radial projections have outward normals in intervals of width at most ηr, respectively near s₀ and s₀+π+br, where 0<b₀≤|b|≤b₁ for fixed absolute b₀,b₁. Choose η sufficiently small depending on those bounds. All labels below refer to the *actual* cross edges of these blocks. Two consequences:
1. In an alternating four-cycle between P and Q the two exact labels differ by at most O(δ⁴/r²).
2. For two labels d_large>d_small with gap Δ_d larger than Cδ², their union in these blocks has no alternating cycles of any length, and its alternating paths have at most O(1+r²/Δ_d) edges. In particular the total number of omissions of these two labels, counted per vertex in the two blocks, is Ω((|P|+|Q|) Δ_d/r²).

The constants are uniform in the blocks, the completion and the labels for fixed b₀,b₁. The last assertion is local: an omission in these blocks need not be an omission of an edge of the opposite branch in the full set.

## 1. A uniform one-sided derivative in the separated windows

Write s,t+π for the two normal angles using local lifts, and write a(p),b(q) for increasing arclength in the two support arcs. By the [squared slack bootstrap](completion-bootstrap.md), radial projections move input points by O(δ²); the [parabolic curvature theorem](parabolic-curvature-rigidity.md) supplies the half-curvature primitive along every normal window of size order r. The chord displacement between support points is
~~~
X(s)−X(t+π) = u(s)+∫_s^t (1−ρ(v))u'(v) dv.
~~~
In the basis at s it has longitudinal component 1+O(r²) and transverse component (t−s)/2+o(r). Thus the unit chord direction makes signed angle (t−s)/2+o(r) with u(s), and angle −(t−s)/2+o(r) with u(t). In the windows at hand the sign of t−s is the sign of b and its magnitude is bounded above and below by positive multiples of r. Taking dot products with u'(s) and u'(t), as in the [single-label ordering proof](ordered-near-diameter-matchings.md), gives, for b>0,
~~~
c r ≤ ∂D_boundary/∂a ≤ C r,
−C r ≤ ∂D_boundary/∂b ≤ −c r.
~~~
For b<0 both signs reverse, and the arguments below are unchanged by reversing the increasing order in both blocks. The derivative bounds are integrated over arclength; a normal interval collapsed to a corner has zero arclength. The actual distance at every endpoint tuple of the comparison differs from the boundary distance by O(δ²).

## 2. An alternating rectangle needs an exceptionally narrow label gap

An alternating four-cycle gives two matchings of the same two-by-two rectangle (p₁,p₂)×(q₁,q₂), each matching using one exact distance. Their orderings are opposite. If either endpoint arclength pair coincides, regard either matching as non-increasing; otherwise one of the two matchings reverses the order. In either case the opposing endpoint increments in that matching have opposite signs or one is zero. By Section 1 the projected distances on that label differ in magnitude by at least
~~~
c r ( |a(p₂)−a(p₁)| + |b(q₂)−b(q₁)| ).
~~~
Actual distances on the matching are equal, hence the projected difference is O(δ²). This shows that both projected endpoint separations are O(δ²/r). The actual endpoint distances within P and within Q are also O(δ²/r), since arclength bounds Euclidean displacement and the projection cost is O(δ²).

Now use the exact four-point identity
~~~
|p₁−q₁|² + |p₂−q₂|² − |p₁−q₂|² − |p₂−q₁|²
    = −2 (p₂−p₁)·(q₂−q₁).
~~~
The left side is twice the signed difference of the squared labels. Their sum is bounded below, as both lengths are near one. The right side is O(δ⁴/r²), proving the claim. This is a second use of the exact Euclidean equations, not an inference of exact equality from the projected geometry.

## 3. Separated colors drift strictly along their common branch

Orient any alternating path from P to Q using the smaller color, and from Q to P using the larger color (or traverse in reverse if necessary). At an internal Q vertex, the step between its two P neighbors increases actual distance by Δ_d. By the error bound of Section 1 it increases the boundary distance by at least Δ_d/2 if Δ_d≥Cδ² for large enough C. Thus in the b>0 case the arclength a of the P coordinate rises by at least c' Δ_d/r. It cannot return to its original value, ruling out an alternating cycle. It can do this at most O(r²/Δ_d) times along a path, because the width of the P normal window is O(r) and the boundary map is 1-Lipschitz. Paths starting or ending in Q cost at most two extra edges. For b<0 the P arclength decreases instead and gives the same bound.

Isosceles-freeness makes each color a matching, so the union is a disjoint union of alternating paths and isolated vertices. A path or isolated vertex accounts for exactly two omissions relative to two colors per vertex. Each component has at most O(1+r²/Δ_d) vertices, so the number of omissions is at least a constant times (|P|+|Q|)/(1+r²/Δ_d). The diameter deficit expansion implies every cross distance in the two windows is 1−O(r²), so Δ_d≤O(r²); this yields the stated lower bound.

**Remaining gap.** A pin can use a missing branch label on the other side of its near-antipodal direction. The estimates do not produce an equivalent global missing-label lower bound, and pairs of labels within O(δ²) need not drift much. A route to the conjecture would need to control how the two branches exchange labels or to count exact repetitions inside the fine clusters.

The [checker](verify_near_diameter_bichromatic_constraints.py) checks the exact mixed-difference identity and the path omission count.

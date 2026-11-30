# Exact near-diameter matchings nearly preserve local arclength

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Set δ=(Δ−n+2)/n, use diameter one and centroid zero, and let L be any diameter-one completion.

Take an exact distance label d=1−r² with r→0 and r/δ→∞. For a directed edge p→q with that label, choose outward normals s,t+π at the radial boundary projections in L, using local lifts of the normal angle. Uniformly over these edges,
~~~
t−s = σ sqrt(8) r + o(r),  σ in {−1, +1}.
~~~
The chord normal pointing towards p is s+(t−s)/2+o(r). Now take two directed edges p₁→q₁ and p₂→q₂ of this same label and branch σ, whose first-side normals differ by at most ηr, for η a sufficiently small absolute constant. Write U for the signed counterclockwise boundary arclength from projected p₁ to p₂, and V for that from projected q₁ to q₂, both on local arcs. Then
~~~
|U−V| ≤ (Cη+o(1)) (|U|+|V|) + C δ²/r.
~~~
The o(1) is uniform in the stated range. In particular an order reversal (UV≤0) forces |U|+|V|=O(δ²/r). For a pair with angular separation o(r) the coefficient of the relative error tends to zero. This is a restriction on exact repetitions, not merely on the empirical distribution of lengths.

## 1. A uniform parabolic separation and chord direction

The [completion bootstrap](completion-bootstrap.md) puts every input within O(δ²) of its radial projection, and gives coarse nondegeneracy of curvature above normal intervals of length Cδ. The [parabolic theorem](parabolic-curvature-rigidity.md) applies on every normal scale ≫δ with that improved error. In particular, on any interval of length bounded by a constant times r, the primitive of ρ differs from half the interval length by o(r), uniformly. To check uniformity down to arbitrarily short subintervals, first use the theorem for lengths at least εr and then bound the contribution of shorter ones by εr, using 0≤ρ≤1.

For edges of length at least 1−r², the supporting cap bound makes both projected outward normals fall within O(r) of the chord direction and its opposite, respectively: the support points lie within O(r) of the inputs, convert this to polar-angle difference, and apply the coarse curvature bound to recover normal-angle difference. This allows the local lifts in the statement. The square-scale boundary deficit expansion now gives
~~~
1−|X(s)−X(t+π)| = (t−s)²/8 + o(r²).
~~~
The input projection error is o(r²), so an exact d edge has the asserted signed separation. For any two projected support points whose normal separation after opposition is O(r), the integral expression for their displacement is
~~~
X(s)−X(t+π) = u(s)+∫_s^t (1−ρ(v))u'(v) dv.
~~~
In the basis at s, the longitudinal component is 1+O(r²); the transverse component is (t−s)/2+o(r), by the half-curvature primitive. This proves the chord direction assertion, also uniformly throughout bounded opposing windows (with no assumption of an exact label needed for the auxiliary assertion).

## 2. Compare the two equal lengths along the boundary

Join X(s₁) to X(s₂) along the local first-side boundary arc, holding X(t₁+π) fixed. Then hold X(s₂) fixed and move from X(t₁+π) to X(t₂+π). For all intermediate normals the signed separation t−s lies in σ sqrt(8) r+O(ηr)+o(r): each endpoint edge has the specified separation, and s₂−s₁ is bounded by ηr. The signed arclength increments have the orientations used in U and V. The support parametrization has unit tangent u'(s) per unit first-side arclength, and u'(t+π)=−u'(t) per unit second-side arclength. Consequently the distance derivatives along the two arcs, from the chord direction computed in Section 1, are
~~~
+σ sqrt(2) r + O(ηr) + o(r)     on the first-side arc,
−σ sqrt(2) r + O(ηr) + o(r)     on the second-side arc.
~~~
For instance on the second arc the derivative is the chord's unit direction dotted with u'(t), and its angle relative to u(t) is −(t−s)/2+o(r). These calculations can be integrated with respect to the normal parametrization's differential arclength ρ ds. Any normal interval collapsed to a corner contributes zero.

The projected chord lengths at the two ends differ by O(δ²), since their corresponding actual chords have exactly the same label and each endpoint projection costs O(δ²). The signed integrals thus yield
~~~
|σ sqrt(2) r (U−V)| ≤ (Cη+o(1))r (|U|+|V|) + C δ².
~~~
The announced bound follows after division by sqrt(2)r. In an order reversal |U−V|=|U|+|V|; pick η small enough to absorb the relative term. The arclength along these windows is comparable to polar-angle separation of the projected endpoints, even at corners, since the polar-angle derivative is comparable to arclength. One can therefore state the no-reversal conclusion using the original input polar angles as order coordinates.

**Remaining gap.** This forces an order only down to the projection-error scale δ²/r. Several input points may share one much finer angular pocket, and opposite branches may coexist in one color. Neither the argument nor isosceles-freeness alone controls how many exact repetitions survive in these pockets. The near-floor case and the full conjecture remain open.

The [checker](verify_ordered_near_diameter_matchings.py) tests the equal-label transport inequality for signed rational arclength/derivative data and the underlying circle chord orientation on rational points.

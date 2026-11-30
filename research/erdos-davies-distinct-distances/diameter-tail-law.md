# The distance palette has a uniform near-diameter tail law

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182).

Normalize diameter to one and centroid to zero, let R be the root mean squared radius, and set δ = (Δ−n+2)/n and e = √δ. Suppose δ→0 along a sequence. Include zero in the exact palette Λ. For every fixed real u,
~~~
# {d in Λ : d ≥ 2R−uδ} / (n e)  →  sqrt(8 max(u,0))/π.
~~~
The same limit holds uniformly over all choices of a pin if the numerator is restricted to labels in its pinned row. This does not assert that the maximal distance is 2R+o(δ).

## 1. Local antipodal pairs retain the uniform angular marginals

Let μ be the empirical angular law. The [circular difference discrepancy bound](palette-distribution-rate.md#2-squaring-the-moments-controls-the-pairs) is O(b), where b = (δ log(2/δ))^(2/3) = o(e). For any fixed c>0, let w_p be the fraction of points q within angle c e of the antipode of p. Its average over p is c e/π + O(b) by the difference discrepancy. In fact
~~~
mean_p |w_p/e − c/π| → 0.
~~~
To see this, the [tent estimate](antipodal-radial-compression.md#1-most-pins-have-a-normal-sized-pocket-opposite-them) gives variance O(b/e) under Lebesgue arclength for the normalized moving-window count with radius c e, or any fixed positive multiple of it. For any fixed tolerance η>0 below c/(2π), partition into equal cells of lengths comparable to κe, with κ>0 sufficiently small in terms of η. If at some center in a cell the count differs from the prediction by more than ηe, then throughout the cell the count for the radius (c+κ)e or (c−κ)e deviates from its own prediction by at least ηe/2. Use the enlarged radius for excessive counts and the shrunken radius for deficits. Thus the union of the exceptional cells has arclength proportion O_(c,η)(b/e). There are O_(c,η)(b/e²) such cells. The sum of squares of the shifted empirical masses of all cells is O_(c,η)(e+b), since two draws in the same cell have angular difference O(e). Cauchy–Schwarz gives o(1) shifted empirical mass for the exceptional cells. Taking centers at the antipodes of pins proves w_p/e → c/π in probability. Its mean tends to c/π and the quantities are nonnegative, so convergence also holds in mean absolute deviation (use convergence of the bounded negative part and the identity between signed and absolute deviations).

For two independent draws p,q from the set, condition on the antipodal pocket |v|≤c e, where v is the signed angular displacement of q from the antipode of p. Each endpoint marginal of this conditioned law is o(1) in total variation from uniform on the input set, by the mean absolute deviation just proved and symmetry. Also, for fixed −c≤a<d≤c, the fraction of all pairs for which a≤v/e≤d equals (d−a)e/(2π)+O(b), by the same discrepancy. In particular v/e tends to uniform on [−c,c] under the conditioning.

## 2. First-order radial marks cancel in the pocket

Write z_p=(|p|−R)/δ. Along any subsequence extract a further one on which the [strong radial profile theorem](strong-antipodal-radial-profile.md) gives a graph law with bounded antipodally odd profile f. Take a continuous antipodally odd g arbitrarily close to f in L² of uniform arclength. Then mean_p |z_p−g(θ_p)|² tends to ||f−g||². The same assertion holds under either conditioned endpoint marginal by total variation, since z and g are bounded for each fixed g. In the pocket, g(θ_p)+g(θ_q) tends uniformly to zero by continuity. Letting the approximation error tend to zero proves z_p+z_q→0 in probability in the pocket. The argument works on every extracted subsequence and hence on the original one.

The law of cosines, using |p|=R+δz_p, gives uniformly in this pocket
~~~
(|p−q|−2R)/δ = z_p+z_q − (R/4)(v/e)^2 + O_c(δ).
~~~
For example, the square of the sum of radii minus the squared distance equals 2|p||q|(1−cos v). Divide this deficit by the sum of the two lengths and expand at v=0, with radii uniformly bounded away from zero.

If |p−q|≥2R−uδ, the radial bound |z|≤C forces |v|≤c e for a sufficiently large fixed c depending on u and C; this follows from the same squared deficit identity and the inequality 1−cos v ≥ 2v²/π² on the signed principal interval. Enlarge c further so that c>sqrt(8 max(u,0)). Inside the pocket, the preceding convergence results and R→1/2 imply that the limiting fraction satisfying the threshold is sqrt(8 max(u,0))/c: the variable (v/e)^2/8 has a continuous distribution, including at zero. The unconditioned pocket probability is c e/π + o(e). Multiplying and dividing by e proves the asserted constant for the actual ordered-pair distance law.

## 3. Pass to distinct labels and individual rows

The ordered-pair distance law puts at most 1/n on each individual label, including zero. Its TV distance from the uniform law on the n+s labels of Λ, where s=Δ−(n−1), is at most s/n=O(δ). This is o(e), so the pair tail result transfers to the distinct-label tail. Multiplying by (n+s)/n does not affect the limit because δ→0. Each pinned row misses exactly s palette labels; it can lose at most s at the threshold, and s=o(ne). The convergence for every pin is therefore uniform.

**Scope.** The limiting statement is on the δ-window in distance and controls tails of size of order n√δ. It does not bound the error on the much finer scale of individual top labels or exclude a few rare lengths above the reference diameter. It also does not yield a contradiction to Δ/n→1.

In particular 2R ≤ 1+o(δ): for each fixed u>0 the tail is nonempty for large n, so 2R−uδ≤1, and u can decrease to zero. The converse bound on the diameter is not implied. The [checker](verify_diameter_tail.py) tests the radial expansion and the normalization of the conditioned endpoint laws with exact arithmetic.

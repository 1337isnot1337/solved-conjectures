# Parabolic curvature rigidity and the sharp smaller-scale diameter law

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). We keep diameter one and centroid zero, and put δ=(Δ−n+2)/n.

Let r→0 with r/δ^(3/4)→∞. For any diameter-one completion L and every outward-normal interval I of length r,
~~~
(1/r) ∫_I ρ(t) dt = 1/2 + o(1)
~~~
uniformly over the position of I and the choice of L. Here ρ is the curvature radius in the outward-normal angle. Also, for every fixed a>0, the number of distinct distances at least 1−ar² from any pin, or in the global palette, divided by nr tends to sqrt(8a)/π. The convergence for pins is uniform. This recovers the circle coefficient all the way down to distance deficits much larger than δ^(3/2).

## 1. Opposite normal patches and their sampling measures

Use the [coarse curvature theorem](rounded-completion-diameter-tails.md), including its constant-width support notation u(t), X(t) and ρ(t). Center the normal coordinate at an arbitrary moving direction α. Write
~~~
A_n(s)=∫_0^s ρ(α+rv) dv,     B_n(s)=s−A_n(s).
~~~
The initial value of both functions is zero. They are nondecreasing and 1-Lipschitz. Along a subsequence they converge uniformly on compact intervals to A and B. By the coarse curvature bounds, for every fixed s<t,
~~~
c(t−s) ≤ A(t)−A(s), B(t)−B(s) ≤ (1−c)(t−s).
~~~
Both are therefore bi-Lipschitz increasing bijections of the real line. The expression B_n is the corresponding integral on the opposite patch, since ρ(θ+π)=1−ρ(θ) almost everywhere.

Each actual input p projects radially onto the support boundary of L at error O(δ^(3/2))=o(r²), by [the completion estimate](constant-width-completion.md). At its projected point choose any outward normal. The interval of possible normals has length O(δ^(3/4))=o(r), by the coarse curvature theorem. For bounded s coordinates the point measures in the two normal patches, counting inputs and divided by nr, converge vaguely to dA/π and dB/π. Indeed the polar-angle derivative is ρ H/|X|²=(2+O(δ))ρ almost everywhere by the concentric disk bounds. Arc count discrepancy is O(δ)=o(r). Boundary ambiguity when translating a polar arc into an outward-normal interval causes no problem: ambiguous choices lie within o(r) of an endpoint in the original normal angle, such a strip subtends o(r) polar angle by 1-Lipschitz continuity and radius bounded below, and it contains o(nr) inputs. This shows convergence of interval masses, hence vague convergence. In particular every fixed finite rescaled normal coordinate in either patch is approached by sampled pins.

## 2. The parabolic deficit of a chord is a Bregman divergence

In the first patch take an input pin with projected normal α+rs; in the opposite patch use α+π+rt. It is enough to calculate with the support points, at cost o(r²) in the distance. Use the basis (u,u') at α+rs. By X(v)−X(v+π)=u(v) and X'=ρu', their difference is
~~~
u(α+rs) + r∫_s^t u'(α+rv) dB_n(v).
~~~
On bounded s,t windows the longitudinal component is 1−r²∫_s^t(v−s)dB_n(v)+O(r⁴), and the transverse component is r(B_n(t)−B_n(s))+O(r³). These are signed integrals, also for t<s. Taylor expand the Euclidean norm at (1,0), pass to the limit, and use B+A=id. The normalized deficit becomes
~~~
D(s,t) = ∫_s^t(v−s)dB(v) − (B(t)−B(s))²/2
       = ∫_s^t(A(v)−A(s))dB(v).
~~~
Convergence is uniform for bounded s,t; integration by parts with the smooth integrand proves convergence of the prelimit integrals from the uniform convergence of B_n. The second identity follows from the Stieltjes integral of B(v)−B(s), since B is Lipschitz. Interchanging the two patches interchanges A and B in the formulas.

Define a convex function F on the line by F'=A∘B^(-1). Its derivative is an increasing bi-Lipschitz function. Setting y=B(t) and x=B(s),
~~~
D(s,t) = F(y)−F(x)−F'(x)(y−x).
~~~
For the reverse patch, the role of F is replaced by its convex conjugate: its derivative is B∘A^(-1), the inverse of F'. No smoothness beyond Lipschitz continuity of these derivatives is required.

## 3. All pins see identical sublevel lengths, in both patches

Fix a>0 and a sequence of pins tending to some bounded s in the first patch. Every partner whose distance is at least 1−ar² has projected normal within O_a(r) of α+π+rs. To see this, the [supporting cap bound](rounded-completion-diameter-tails.md#2-grid-of-supporting-caps-gives-the-global-upper-bound) puts the two points within O_a(r) of the support points at the directed chord normal and its opposite. The radial projection changes points by o(r²). The polar angles of the two first-side support points are thus within O_a(r). The coarse lower bound on ∫ρ converts polar-angle separation back to O_a(r) normal-angle separation, since it applies beyond A₀δ^(3/4)=o(r), and the polar argument is nondecreasing with derivative comparable to ρ. For the unwrapping, each outward normal differs from its support point's polar angle by O(sqrt(δ)), so the nearby polar angles use the same local lift. Applying the same estimate at the second support point proves the claim about the opposite patch.

On the limiting chart the Bregman divergence grows at least quadratically away from x, and its sublevel for positive a is an interval with two boundary points. Convergence of distances and of the sampling measures therefore gives for that row, after dividing by nr,
~~~
(1/π) |{ y : F(y)−F(x)−F'(x)(y−x) ≤ a }|.
~~~
Here |·| denotes Lebesgue length, since the input law dB/π is pushed to Lebesgue measure in coordinate y. The same holds in the other patch for the conjugate F*. Because each row omits at most nδ of the same global labels, the difference of any two normalized row counts is O(δ/r)=o(1). Hence for each a>0 these interval lengths are independent of x, and common to F and F*.

## 4. Small sublevels make both curvature radii equal

The Lipschitz function F' is differentiable almost everywhere. At any such point x, F''(x)=k(x)>0 by the uniform lower Lipschitz bound. The divergence about x is k(x)(y−x)²/2+o((y−x)²). Consequently its sublevel length, divided by sqrt(a) as a decreases to zero, tends to 2 sqrt(2/k(x)). Since the entire length function of a is independent of x, k(x) is constant almost everywhere. Absolute continuity of F' makes F quadratic, with a fixed positive second derivative k. The conjugate has second derivative 1/k. The equality of their sublevel lengths forces k=1. Therefore A=B=s/2 since F'(B(s))=A(s) and A(0)=B(0)=0.

This applies to every tangent subsequence of every moving normal center and completion. Taking s=1 gives the asserted uniform curvature average. For the pinned tail statement, any violating sequence of pins may serve as the center of its own first patch, by choosing its projected normal for α. Compactness and the quadratic limit give sublevel length 2 sqrt(2a), hence the asserted constant. The palette count differs from any row by at most nδ=o(nr).

**Remaining gap.** The approximation of the inputs by a completion costs O(δ^(3/2)), so the limiting chord calculation cannot see smaller diameter deficits. The proof also does not bound how frequently any given exact distance occurs. No resolution of the near-floor case or #657 is claimed.

The [checker](verify_parabolic_curvature_rigidity.py) verifies the finite Stieltjes cancellation and conjugate curvature identities on exact rational examples.

# Atomless thin crescent limits cannot have a singular part

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188).

**Proposition.** Suppose a sequence of crescents, after similarities and deletion of a vanishing fraction of vertices, approaches a line in a bounded thin strip or the unit circle in a thin annulus. If the projected empirical laws have an atomless weak limit, that limit is absolutely continuous. In particular, by the [limit-density obstruction](limit-density-obstruction.md), every atomless strip limit is uniform on a single interval, and the [bulk rank–distance coupling](uniform-rank-distance-coupling.md) holds there without an absolute-continuity hypothesis. The corresponding annular density restrictions also hold for every atomless angular limit. Atomic and two-dimensional limits are not treated.

## The pair-mass constraint for atomless measures

Let mu be the projected probability law, compactly supported on the line or on the angular circle. Let D(t) be the total-variation *distance* between mu and its translate by t (half the variation norm of their difference). Equivalently, one minus D(t) is the largest mass of a common submeasure. This equivalence follows by taking the pointwise minimum of the two densities with respect to their sum. The function D is even and lower semicontinuous: the variation norm is the supremum of the absolute integrals against continuous test functions bounded by one. The line and circle here carry regular Borel probability measures.

The [high-rank pair-mass argument](limit-density-obstruction.md#matching-bound-and-the-available-pair-mass) extends to this setting. In detail, trim repeated heads and tails of the short oriented moves of each eligible color, as in the linked argument. On compact windows away from zero and the annular antipode, the nominal displacement error tends to zero. The number of close projected base pairs is little-oh of the square of the size by atomlessness, each base has at most two apices, and discarded original vertices remove at most three edges each per color. Hence all but a vanishing fraction of the colors in these windows have a matching of size at least their rank minus a uniformly vanishing fraction of the original size. Every subsequential displacement of matchings of relative size at least 1 minus epsilon has D at most epsilon, by weak compactness of the projected source marginal, and domination of source and target by mu. The corresponding high-rank edge mass must therefore lie in the closed sublevel set of D in the limit. Endpoint intervals can shrink away because the projected difference law has no atoms, including at zero or the antipode: for each given first coordinate, any specified signed difference determines one second coordinate. Summing the top epsilon fraction of ranks gives the inequality
```math
\epsilon-\epsilon^2/2
\ \le\ \tfrac12\Pr\bigl(D(X-Y)\le\epsilon\bigr).
```
Here X and Y are independent with law mu. The factor one half converts the ordered product law into unordered edges normalized by the square of the original size. Evenness of D allows signed differences, including on the circle.

## Reduce to a shrinking window around zero

On the line there are no nonzero translation symmetries, and D equals one beyond the support diameter. For epsilon between zero and one, let s be the greatest nonnegative t for which D(t) is at most epsilon. This maximum exists by lower semicontinuity. As epsilon tends to zero, s tends to zero by compactness and the absence of other zeroes. The pair-mass constraint implies s is positive by atomlessness. It gives
```math
\epsilon-\epsilon^2/2\ \le\ H(s),\qquad
H(s)=\Pr(0\lt X-Y\le s),\qquad D(s)\le\epsilon.
```

On the circle, the exact rotation symmetry group is closed since translations are weakly continuous. If infinite, it is the entire circle and the law is uniform. Otherwise quotient by the finite symmetry group. The original law is the uniform lift of its quotient (average any continuous test function over the finite group), so the deficit for a shift equals the quotient deficit: projection cannot increase variation distance, and lifting the common quotient submeasure gives the reverse inequality. On the quotient the law is still atomless and has no nonzero symmetry. Signed differences push forward to signed differences of independent quotient points. Thus the same displayed constraint holds on the quotient, taking s as the greatest admissible minor shift and interpreting the positive difference as the oriented arc from zero to s. Again s is positive and tends to zero. Absolute continuity of the quotient implies absolute continuity of its finite uniform lift. It suffices to work on the line or this quotient.

## A sliding interval cannot be both spiky and nearly maximal at almost every sample

Write F_s(x) for the probability of the oriented interval of length s ending at x, and M(s) for its maximum. This function is continuous by atomlessness, vanishes outside a bounded set on the line, and satisfies
```math
\int F_s(x)\,dx=s,\quad
\int F_s(x)\,d\mu(x)=H(s),\quad
\mathop{\mathrm{Var}}(F_s)=2D(s).
```
The first two identities follow by Fubini. The third follows from the distributional derivative of F_s, which is the signed measure mu minus its translate by s. The derivative norm equals the ordinary total variation for the continuous representative. On the line, testing the variation distance on half-lines gives M(s) at most D(s). On a circle of circumference L, testing on arcs gives D(s) at least the oscillation of F_s: the difference of the laws on an arc with endpoints x and y equals F_s(y) minus F_s(x). Its minimum is at most its mean s/L, and therefore M(s) is at most D(s) plus s/L.

Suppose mu is not absolutely continuous. Then M(s)/s tends to infinity as s tends to zero. Otherwise, along a sequence with bounded ratio, the probability densities F_s/s would be uniformly bounded and converge weakly to mu (each is the average of translations of mu over a segment of length s). Any such bounded sequence has a weak limit dominated by the same constant times Lebesgue measure, as is seen by testing against nonnegative continuous functions. This contradicts the supposition.

Normalize F_s by M(s) and write G_s for the result. Along the s corresponding to epsilon, the preceding bounds imply
```math
\int G_s\,dx\longrightarrow0,\qquad
\int G_s\,d\mu\longrightarrow1,\qquad
\limsup\mathop{\mathrm{Var}}(G_s)\le2.
```
Indeed s/M(s) tends to zero; M(s) is at least H(s), hence at least epsilon minus half its square, while M(s) is at most epsilon on the line and at most epsilon plus s/L on the circle. The extra s/L is little-oh of M(s). This gives the second limit and the variation bound directly.

Choose two compact intervals of positive mu mass separated by a positive gap (and by positive gaps on both sides in cyclic order). This is possible since an atomless law is not a point mass. Since G_s is between zero and one and its mu-average tends to one, the supremum of G_s on each compact interval tends to one. Meanwhile the infimum in each intervening fixed open gap tends to zero by the vanishing Lebesgue integral. On the line, the function also vanishes to both sides of the bounded region. Taking the corresponding points in order, the variation is at least four minus a vanishing error: there are two rises and two falls between values near one and values near zero. On the circle use the two gaps and sum around the cycle. This contradiction proves absolute continuity.

**Scope check.** The surviving nonuniform positive-floor annular case is not just a weakness of the density proof. For example on a circle of circumference L, the probability density proportional to one plus a cosine of amplitude between zero and one half satisfies the pair-mass constraint for every epsilon. For a shift t between zero and half a turn, its deficit is twice the amplitude times the sine of pi t/L, divided by pi, and hence at most t/L. Its unsigned pair mass in the window from zero to s, with the one-half normalization, is at least s/L for s at most half a turn: the autocorrelation has a nonnegative cumulative cosine contribution on that window. Thus for epsilon at most one half there is enough mass in the window up to epsilon L; for larger epsilon the full semicircle is admissible. This is a continuum test profile, not a constructed crescent.

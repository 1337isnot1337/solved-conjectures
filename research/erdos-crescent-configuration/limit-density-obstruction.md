# A limit-density obstruction from the highest crescent ranks

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). This uses the [atomless matching trim](microscopic-twin-forcing.md#active-colors-have-matchings-after-negligible-total-trimming) but makes no spacing, packet-size, or thickness-rate assumption.

**Proposition.** Consider a sequence of crescents with size tending to infinity. After similarities and deletion of a vanishing fraction of points, suppose the remaining points converge to a line in strips of vanishing width in a bounded region, or to the unit circle in annuli of vanishing width. Suppose their projected empirical laws converge to an absolutely continuous probability law.

* On the line the limiting density must be uniform on one interval.
* On the circle, apart from the uniform law, let the limiting density have exactly m rotational symmetries. It must be essentially bounded and of bounded variation, with total variation at most twice m times the integral of its square. If its essential infimum is zero, it must be uniform on m congruent arcs equally spaced around the circle.

These concern only the limiting law. They do not exclude uniform intervals, uniform arc trains, positive-floor periodic profiles passing the bound, singular laws, or two-dimensional limits.

## Matching bound and the available pair mass

Write f for the density (extended by zero on the line), and use ordinary coordinate or angular Lebesgue measure. Put
```math
D(t)=\tfrac12\lVert f-f(\cdot-t)\rVert_1,\qquad
C(t)=\int f(x)f(x+t)\,dx.
```
The circular integral is over one full turn. If X and Y are independent with density f, their positive absolute projected separation (minor angular separation on the circle) has density 2C(t) in the interior of the separation interval. Thus C(t) dt is the limiting measure of *unordered* retained pairs normalized by the square of the original size.

Fix epsilon in (0,1) and set A(epsilon) to be the nonnegative admissible shifts with D(t) at most epsilon: the admissible shifts are nonnegative on the line and lie from zero to pi on the circle. The highest epsilon fraction of ranks gives the necessary inequality
```math
\epsilon-\epsilon^2/2\ \le\ \int_{A(\epsilon)} C(t)\,dt.
```

Here are the limit details. First restrict nominal shifts to a fixed compact interior interval, with endpoints separated from zero and (on the circle) pi. On the line an upper endpoint beyond the bounded projected diameter can be used. The thin-strip or annular estimates give a uniform vanishing error between nominal shift and projected displacement. Trim same-direction isosceles conflicts as in the linked lemma: every conflict has a projected-close base pair, there are little-oh of the square of the size many such pairs by atomlessness, and at most two apices per base. This makes the eligible colors partial injections, with negligible total loss; for all but a vanishing fraction of all colors their individual losses are a uniformly vanishing fraction of the size. The initially deleted vertices cost at most three edges per vertex per color, by no four concyclic. Thus every retained high-rank matching has mass at least 1 minus epsilon minus a vanishing error in the original size normalization.

If a sequence of such shifts tends to t, take a weak subsequential limit of the projected source marginal of the matching. It is dominated by the projected law; after translation by t it is still dominated by that law, since it is the limit of the target marginal up to a uniformly vanishing shift error. Its mass is at least 1 minus epsilon. The largest common submeasure of two densities has mass equal to the integral of their minimum, which here is 1 minus D(t). Therefore D(t) is at most epsilon. This shows uniformly on the fixed interior interval that all surviving high-rank shifts approach the closed set A(epsilon). Their pairs also approach that set. Bound their mass by the limiting mass of closed neighborhoods of A(epsilon), then shrink the neighborhoods. The omitted endpoint intervals have pair mass tending to zero as they shrink, by absolute continuity of the difference law. Finally, the sum of the top epsilon fraction of 1, 2, ..., n-1, divided by the square of n, tends to epsilon minus half its square. This proves the inequality.

## Near a symmetry: reduce to a single small shift

On the line there are no nonzero translation symmetries for a probability density. The law is compactly supported, so D(t) equals one beyond its support diameter. If s(epsilon) is the farthest nonnegative shift with D(t) at most epsilon, then s(epsilon) tends to zero, is positive for positive epsilon, and D(s(epsilon)) is at most epsilon. Nonnegativity of C gives the weaker bound
```math
\epsilon-\epsilon^2/2\ \le\ \int_0^{s(\epsilon)}C(t)\,dt.
```

On the circle the rotational symmetry group is closed by continuity of translation in the integral norm. If infinite it is dense, hence all rotations preserve the law and the law is uniform. Otherwise it consists of m equally spaced rotations. Pass to the quotient circle of circumference 2 pi divided by m and probability density g equal to m times the original density on a period. The overlap deficit of g is the same as that of f for a lifted shift, and the autocorrelation of g is m times that of f. On the quotient there is no nonidentity symmetry. Let s(epsilon) be the largest minor shift on the quotient with deficit at most epsilon; again s(epsilon) is positive, tends to zero and has deficit at most epsilon. On the original semicircle, all eligible shifts are within s(epsilon) of a symmetry. For sufficiently small s these disjoint windows have m one-sided halves in total, including the half-windows at endpoint symmetries. By periodicity and evenness the integral over all windows is precisely the integral of the quotient autocorrelation from zero to s(epsilon). Thus the weaker bound also holds on the quotient, with g in place of f.

## Boundedness and variation

Use p for the line density or the quotient density, and H(s) for the integral of its autocorrelation from zero to s. Write M(s) for the supremum probability of an interval of length s. In the line case D(s) is at least M(s): test the difference of the original and translated laws on a half-line, whose mass difference is the mass of the length-s interval at its endpoint. On a circle of circumference L, testing on oriented arcs shows that D(s) is at least the supremum minus the infimum of length-s interval mass. Indeed an arc with endpoints a and b has original-minus-translated mass equal to the difference of the two length-s interval masses at b and a. The infimum is at most s/L by averaging, so D(s) is at least M(s) minus s/L.

If p were essentially unbounded, one-sided Lebesgue differentiation would imply M(s)/s tends to infinity: for each fixed level, choose a differentiation point above that level. The interval mass starting at x, divided by M(s), is bounded by one and tends to zero for almost every x with respect to p(x) dx, again by differentiation. Since H(s) is the expectation of this interval mass before division, dominated convergence gives H(s)/M(s) tending to zero. The preceding bounds imply H(s)/D(s) tends to zero (the possible s/L term is negligible). Taking s=s(epsilon), for which the deficit is at most epsilon, contradicts the preceding lower bound on H. This proves boundedness.

Now the autocorrelation is continuous at zero by continuity of translation in the square-integrable norm. Therefore H(s)/s tends to the integral of the square of p. The lower bound on H at s(epsilon), and D(s(epsilon)) at most epsilon, imply
```math
\limsup_{\epsilon\downarrow0}\frac{D(s(\epsilon))}{s(\epsilon)}
 \le \int p^2.
```
For every smooth test function bounded by one (compactly supported on the line, periodic on the quotient), its integral against the distributional derivative of p is bounded in absolute value by the limit inferior of the corresponding integral-norm difference quotients along these shifts. This follows by moving the difference quotient onto the smooth test function. The supremum over tests is the total variation, so
```math
\mathop{\mathrm{Var}}(p)\ \le\ 2\int p^2.
```
On the original circle, the quotient and original densities have equal total variation, because a period is multiplied by m on the quotient while the original has m periods. The integral of the square on the quotient is m times the original integral. This proves the claimed original-circle bound.

## Rigidity and a sharp continuum test

On the line, compact support forces the variation of p to be at least twice its essential supremum M, by going from zero to values approaching M and back to zero. The same is true on the quotient circle if the essential infimum is zero: use the two complementary arcs between a point near the infimum and a point near the supremum. Since the integral of p squared is at most M times the integral of p, which is M, equality must hold; hence p is either zero or M almost everywhere. Its positive set has only one interval component up to null sets. To see this directly, alternating Lebesgue points of values zero and M contribute M per transition to variation. Two separated positive components with a positive-measure gap would give at least four transitions, contrary to the bound of 2M. On the circle this argument can start at a zero Lebesgue point, unless the law is already uniform. Lifting the quotient gives the claimed equally spaced arc train.

The continuum bound alone cannot exclude a uniform interval of length a: its deficit is t/a for shifts from zero to a, and its autocorrelation there is (1-t/a)/a. Integrating up to epsilon times a gives exactly epsilon minus half its square. Consequently an argument using only this bound cannot resolve even all absolutely continuous strip limits. A useful next step is to use the forced high-rank saturation to obtain a microscopic grid or an alternative geometric contradiction.

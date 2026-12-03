# Smooth arc limits must be uniform straight or circular arcs

**Erdős #217, issue #1188. Partial obstruction.** Suppose an unbounded sequence of planar general-position crescents, normalized by similarities, converges weakly to a law on a compact simple $`C^4`$ arc $`\gamma:[0,L]\to\mathbb R^2`$, parametrized by arclength. Assume the law has an $`L^2`$ arclength density. Assume also that, at every apex on the arc, chord length is strictly increasing as the other endpoint moves away on either side in parameter order. Then the limiting law is uniform on a subarc, and that subarc is straight or circular. The chord assumption holds, for example, if every tangent lies in an angular cone of aperture strictly below $`\pi/2`$, because differentiation of squared chord length then has the required sign. This does not claim that a line or circle limit makes the finite sets collinear or concyclic.

## Chord-transport cap

Remove $`o(n)`$ points outside a slowly shrinking neighborhood of the arc. Assign to each remaining point the parameter of a nearest point on the arc (any minimizer), and break ties by vertex index. These empirical parameter laws converge to the arclength-coordinate law $`\mu`$; the inverse parametrization is continuous on the compact arc. Orient edges by increasing parameter. If one vertex has two same-color neighbors on the same side, their parameters differ by $`o(1)`$, uniformly. Otherwise compactness gives a limiting equal-chord pair on one side with distinct parameters, contradicting strict chord monotonicity. This includes the case where a limiting parameter equals the apex parameter. The product parameter law is atomless on the diagonal; consequently these potential unordered bases number $`o(n^2)`$. Each base has at most two apices by no three collinear. Deleting $`o(n^2)`$ edges leaves indegree and outdegree at most one per color. Discard colors losing over $`\eta_n n`$ edges for a slowly vanishing $`\eta_n`$, so the additional loss is $`o(n^2)`$.

For $`d\ge0`$ let $`C(d)`$ be the maximum mass of a measure on pairs $`u\le v`$ with both marginals dominated by $`\mu`$ and with $`|\gamma(v)-\gamma(u)|=d`$. A weak limit of a retained color with normalized original rank $`r`$ has mass $`r`$ and satisfies these constraints. The cap is upper semicontinuous by compactness; a zero cap is allowed. The rank-prefix argument of [weak-limit base support](weak-limit-base-support.md) now gives, for $`D=|\gamma(X)-\gamma(Y)|`$ with independent parameters of law $`\mu`$,
```math
 \Pr(D\ge s)\ \le\ c(s)^2,\qquad c(s)=\max_{d\ge s} C(d),
```
where it suffices to maximize up through the arc diameter. Indeed a prefix with ranks $`j/n\le c`$ uses at most $`(c^2/2+o(1))n^2`$ unordered edges. One may first impose the cap on an open neighborhood of the tail and then shrink it using compactness and upper semicontinuity. The distance law has no atoms because for each fixed parameter there are at most two other parameters at any prescribed distance. Also an admissible coupling of mass $`r`$ moves every unit forward by at least $`d`$. The two marginal deficits have equal mass $`1-r`$, so their difference in first moments is at most $`L(1-r)`$. Thus $`dr\le L(1-r)`$, separating the cap from 1 uniformly away from distance zero.

## Density rigidity

For sufficiently small $`d>0`$, extend the unit-speed curve slightly at the endpoints and write $`F_d(u)=u+h_d(u)`$ for the near forward chord map. Such a smooth extension exists by extending the tangent angle and integrating. The local chord derivative is positive at small positive arclength offsets, uniformly. Hence $`h_d=d+O(d^3)`$ uniformly, and the monotonicity assumption identifies every admissible pair on the original arc with this local map. In detail, the chord corresponding to any fixed positive parameter separation is bounded below by compactness and injectivity, so sufficiently small chords have small offsets. The coupling mass therefore satisfies
```math
 C(d)\le 1-\mathop{\mathrm{TV}}(\mu,(F_d)_*\mu),
```
where TV is one-half the norm of the difference of probability measures. Tests with smooth compactly supported functions $`|\phi|\le1`$ give
```math
 \liminf_{d\downarrow0}\frac{2[1-C(d)]}{d}
 \ \ge\ \sup_{\phi}\left|\int \phi'(u)f(u)\,du\right|
 = \mathop{\mathrm{Var}}(f),
```
with the density $`f`$ extended by zero to the real line. This follows by uniformly expanding $`\phi(F_d(u))-\phi(u)`$ to first order; it holds also if the supremum is infinite.

For parameter differences the small-distance probability is $`2s\int f^2+o(s)`$, by continuity of translations in $`L^2`$ applied to the autocorrelation. The same formula holds for chords: uniformly at small offsets the chord equals the parameter gap plus $`O(\text{gap}^3)`$, so the chord event is between the two gap events with thresholds $`s`$ and $`s+O(s^3)`$. Write $`t_s\ge s`$ for a maximizing chord in $`c(s)`$. The prefix bound forces $`c(s)\to1`$, and the moment bound then forces $`t_s\to0`$. Combining the estimates, and using $`t_s\ge s`$, gives
```math
 \mathop{\mathrm{Var}}(f)
 \ \le\ \liminf_{s\downarrow0}\frac{2[1-C(t_s)]}{t_s}
 \ \le\ 2\int f^2
 \ \le\ 2\|f\|_\infty
 \ \le\ \mathop{\mathrm{Var}}(f).
```
For the second inequality use $`1-c(s)^2\le\Pr(D\le s)`$. For the last use that a nonnegative compactly supported BV function must rise from zero and fall back to zero. Finite variation gives boundedness, so equality forces $`f`$ to take just the values zero and its essential maximum almost everywhere. If its positive set were not essentially an interval there would be ordered density points of the positive, zero and positive sets, making variation at least four times the maximum by adding zero-value points outside the support. Hence the law is uniform on an interval. Restrict to that subarc and relabel its length as $`L`$.

## Cubic gap forces constant curvature

Let $`q(u)=\kappa(u)^2`$ on this subarc. The uniform Taylor expansion gives
```math
 h_d(u)=d+\frac{q(u)}{24}d^3+O(d^4).
```
To see the coefficient, expand the squared chord at arclength offset $`h`$. The unit tangent is orthogonal to its derivative, and its scalar product with its second derivative is minus the squared curvature. Consequently the squared chord is $`h^2-q(u)h^4/12+O(h^5)`$. Take the square root and invert.

At a fixed interior $`u`$, for sufficiently small $`d`$, any admissible chord coupling has at least $`h_d(u)/L`$ of marginal deficit. Indeed second endpoints $`\le F_d(u)`$ can only arise from first endpoints $`\le u`$: the forward chord map is strictly increasing, since at a fixed right endpoint the chord strictly decreases when the left endpoint moves toward it. The difference of the available uniform marginal masses is exactly $`h_d(u)/L`$. This is a one-cut bound and does not require the full Jacobian of the transport. It yields
```math
 1-c(s)\ \ge\ \frac{s}{L}+\frac{q(u)}{24L}s^3+o(s^3).
```
Apply the cut to $`d=t_s\to0`$. For each $`\varepsilon>0`$, $`h_d(u)\ge d+(q(u)/24-\varepsilon)d^3`$ at sufficiently small $`d`$. The right side increases there, so one can replace $`t_s`$ by $`s`$ and then send $`\varepsilon`$ to zero.

In contrast, the exact distance probability for the uniform law is
```math
 \Pr(D\le s)
 =\frac{2}{L^2}\int_0^L\min(h_s(u),L-u)\,du
 =\frac{2s}{L}-\frac{s^2}{L^2}
    +\frac{s^3}{12L^2}\int_0^L q(u)\,du+O(s^4).
```
In the endpoint strip of width $`s+O(s^3)`$, truncation can remove at most $`O(s^4)`$ of the cubic correction. The linear term integrates exactly using $`\min(s,L-u)`$. Comparing the cubic coefficient with the lower bound $`1-c(s)^2`$ forces
```math
             q(u)\ \le\ L^{-1}\int_0^L q(v)\,dv
             \qquad(0\lt u\lt L).
```
Continuity makes $`q`$ constant. The signed curvature, also continuous, is then constant (including zero). Integrating the unit tangent yields a straight or circular subarc.

Uniform line segments and sufficiently short uniform circular arcs both pass this first-order transport test: in arclength the constant-curvature chord map is an exact shift and the corresponding distance tail equals the squared overlap. Any attack on the full conjecture must still control limits without the smooth single-arc hypothesis, as well as the finite general-position geometry of sequences approaching these two arc types.

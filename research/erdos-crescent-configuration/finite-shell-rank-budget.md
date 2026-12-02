# A mixed crescent limit has finitely many shells

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). This strengthens the [radial support theorem](atomic-diffuse-separation.md): the countable family in a genuinely mixed limit is actually finite.

**Proposition.** Suppose a compactly supported planar weak limit of normalized crescents has an atom of mass p strictly between zero and one and also has a nonzero diffuse part. Then it has exactly one atom. Its diffuse component is carried on finitely many concentric shells, of positive masses q1 through qm. After sorting those masses in increasing order, every initial sum Qk satisfies
```math
p Q_k\le \tfrac12\min(1,3q_k)^2.
```
In particular every shell has mass at least 2p/9. Defining a1=1 and a(k+1) as (1+sqrt(1+4a(k)^2))/2 gives
```math
p\le \frac{9}{9+2a_m^2}\ \le\ \frac{18}{18+(m+1)^2}.
```
In addition, if p is greater than one third and there are at least two shells,
```math
p\le \frac{6}{2m+7}.
```
The one-shell bounds have already been proved separately and are sharper in that case.

## Pair mass and per-color caps

Translate the atom to the origin and let q be one minus p. By the preceding radial theorem, two atoms force a purely atomic limit, and the diffuse part here is carried by countably many distinct positive-radius circles about the origin. Enumerate the circles with strictly positive mass. On each circle the law is atomless.

The limiting unordered-pair distance law, using the square of the original size as denominator, splits into these components:
- mass p squared over two at zero from core–core edges;
- at each shell radius, mass p times that shell's mass from core–shell edges;
- a nonatomic part of mass q squared over two from shell–shell edges.

For nonatomicity of the last part, fix any first point of positive radius and condition on it. Its circle of prescribed distance intersects each centered shell in at most two points (for distance zero at most one). A countable union of such intersections has zero mass under the diffuse law. This does not require isolated radii. The components can be obtained from disjoint empirical vertex subcollections as in the radial support theorem, or cut out one fixed shell and the core with successively shrinking thickened neighborhoods; weak convergence of product marginals gives the displayed pair masses.

Use the joint measure of normalized rank u and realized distance, one point of mass 1/n squared per edge. The rank marginal converges to density u on the unit interval, and limits of the distance marginal have the preceding decomposition. For a fixed shell of mass q_i, all mass at its radius in the joint limit has rank at most
```math
c_i=\min(1,3\min(p,q_i)).
```
Indeed the core–shell edges per color number at most three times the smaller endpoint population. In any shrinking band around the radius, all *other* edge types have a vanishing total fraction of the square of the size: the shell–shell law has zero atom there, and the sum of the masses of the other radii in the band tends to zero even if they accumulate. For a color to exceed the direct cap by a fixed margin it must use linearly many such other edges in that band. Integrating over colors and shrinking the band and margin proves the cap. The same argument gives the cap min(1,3p/2) at zero using core–core degrees. On the nonatomic distance component the cap is min(1,3q/2): among diffuse vertices a color has at most three halves times that vertex count many edges. At any rank exceeding it by a fixed margin, the color needs linearly many edges incident to the core. All limiting mass of such edges is supported on zero and the countable set of shell radii. To justify localization with possibly dense radii, for any continuous cutoff in distance multiply the edge count for each such color by the cutoff at that color's distance and compare to its core-incident edge count. This gives domination of the high-rank distance measure by a constant multiple of the core-incident distance measure. Hence no high-rank mass lies in the nonatomic part. Let the margin shrink.

## Nested budgets

A set of edge types each with cap at most t must fit into the rank mass from zero to t, which is t squared over two for t in the unit interval. For a single shell of mass q_i this gives
```math
p q_i\le c_i^2/2\le 9q_i^2/2 .
```
After division, every shell has mass at least 2p/9. This proves finiteness, so sort the shells by their masses. All first k mass types have cap at most min(1,3q_k). The same nested budget gives the announced bound for Qk. More generally the two caps for the core–core and shell–shell types may be inserted in the same sorted list, with weights p squared over two and q squared over two respectively. For every t below one, the sum of masses of types with cap at most t is at most t squared over two. This is a necessary condition on the original geometric problem.

Write x_k=9q_k/(2p). The initial-sum bound implies x_k squared is at least the sum of x1 through xk. For the smallest shell x1 is at least one. Inductively, if the sum up to k minus one is at least a(k−1) squared, then x_k squared minus x_k is at least a(k−1) squared. Hence x_k is at least a(k), and the sum up to k is at least a(k−1) squared plus a(k), which equals a(k) squared. Consequently q is at least (2p/9) times a(m) squared. The simpler quadratic estimate follows because a(k+1) is at least a(k)+1/2. For example, for two shells the first inequality gives p at most 9 divided by (12 plus sqrt(5)), approximately 0.6322.

For the last bound suppose p is above one third and m is at least two. The preceding two-shell bound ensures p is strictly below two thirds, and q is also strictly below two thirds. Thus neither the core–core nor the shell–shell type can support ranks arbitrarily close to one. Finiteness of the shells now implies some shell has cap one, so in particular that shell has mass at least one third. All other shells have mass at least 2p/9. As a result
```math
1-p\ge 1/3+(m-1)2p/9,
```
which is the claimed improvement. In particular, if m is at least six, then p cannot exceed one third.

This finiteness and size constraint uses the actual triangular histogram. It leaves purely atomic limits, the surviving finitely shelled mixed limits, and nonconcentrated limits open.

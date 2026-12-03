# Short-pair transverse dispersion

Partial result for the [Erdős–Davies distinct-distances conjecture, #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This result concerns particular pair distributions, not all planar sets.

## Length-conditional transverse dispersion

Take isosceles-free sets $`A`$ of diameter one on a near-floor sequence, with $`n=|A|`$ and $`\delta=(\Delta-n+2)/n\to0`$. In any orthonormal coordinate frame write $`p=(x_p,y_p)`$. Let the $`x`$-coordinates under consideration lie in an interval of span $`\ell\le1`$ with $`n\ell\to\infty`$ and $`\delta=O(\ell)`$. Divide the real $`x`$-axis into half-open bins of width $`a/n`$ for any fixed $`a>0`$. Let $`S`$ contain at most one point from each of these bins and satisfy $`|S|\ge\rho n\ell`$ for fixed $`\rho>0`$.

For each exact positive length $`d`$, assign any real interval $`J_d`$ of width at most $`B\ell/n`$, with $`B`$ fixed. Assignments can depend on the entire set and can differ arbitrarily across labels. For any fixed $`C>0`$, uniformly over these choices, the number of ordered pairs in $`S^2`$ with
```math
 0\lt d=|p-q|\le C\ell,\qquad (y_p-y_q)^2\in J_d
```
is $`o((n\ell)^2)`$. The same theorem holds for fixed-scale windows $`\ell\asymp1`$ under just $`\Delta=O(n)`$, not necessarily near the floor.

In particular a bounded number of guesses of the transverse squared increment per exact length (within the specified tolerance) cannot explain a positive fraction of short pairs between distinct longitudinal-bin representatives. There is no assumption about the spread of the transverse coordinates over the full set.

### Proof

Write $`m=|S|\asymp n\ell`$. The [short-palette budget](short-sector-packing.md#1-local-distinct-distance-budget) bounds the number of globally available labels at most $`C\ell`$ by $`O(n\ell)`$, hence $`O(m)`$. In the unrestricted fixed-scale case $`\Delta=O(n)=O(m)`$ gives the same budget. It is possible that there are many more distinct large distances within $`S`$ in the short-scale case; the following localization avoids using a bound on them.

Suppose that at least $`\eta m^2`$ ordered pairs satisfy the conditions, for fixed $`\eta>0`$. At any point at most $`2cn\ell/a+O(1)`$ possible other endpoints have longitudinal separation less than $`c\ell`$, because projection-bin labels are injective. Choose $`c>0`$ small in terms of $`a,\rho,\eta`$. At least $`\eta m^2/2`$ good pairs remain with $`|x_p-x_q|\ge c\ell`$.

Now partition the transverse coordinates into consecutive intervals of width $`C\ell`$. A retained pair lies in either a single row or adjacent rows, because its full distance is at most $`C\ell`$. If those rows contain $`m_i`$ points, the number of candidate retained pairs with endpoint in a row of size $`m_i\le\epsilon m`$ is at most $`6\epsilon m^2`$: sum $`m_i(m_{i-1}+m_i+m_{i+1})`$ over such rows and allow either endpoint to be in the small row. For small fixed $`\epsilon>0`$, a positive fraction of retained pairs therefore lie among at most $`1/\epsilon`$ large rows. One specific row or adjacent pair of rows carries $`\Omega(m^2)`$ retained pairs. Its union $`S'\subset S`$ has $`|S'|\asymp m`$, aspect bounds $`\ell`$ and $`2C\ell`$, and hence diameter at most $`\sqrt{1+4C^2}\ell`$. Applying the short-palette budget at this constant gives $`\Delta(S')=O(m)`$.

For a fixed exact length $`d`$ among the retained pairs of $`S'`$, use
```math
 (x_p-x_q)^2=d^2-(y_p-y_q)^2 .
```
The longitudinal squared increments lie in an interval of width $`B\ell/n`$, so the absolute longitudinal increments, each at least $`c\ell`$, lie in an interval of width at most $`B/(2cn)`$. Thus the signed increments lie in at most two such intervals. Rounding to the lower endpoints of the bins changes the signed increments by less than $`a/n`$. There are consequently $`O_{a,B,c}(1)`$ integer bin offsets for each exact length. The total number of (offset, length) cells is $`O(m)`$; Cauchy–Schwarz on the $`\Omega(m^2)`$ retained pairs puts $`\Omega(m^3)`$ in the squared cell counts. But the bin labels on $`S'`$ are injective in the group $`\mathbb Z`$, and $`\Delta(S')=O(m)`$ with $`|S'|\to\infty`$. This contradicts [injective group-label dispersion](annular-packing.md#dispersion-with-group-labels-and-partial-translations). The proof is by contradictory sequence, so it gives the stated uniformity for fixed parameter bounds.

## Thin strips and varying local tangent directions

At fixed scale, related thin-strip crowding conclusions already follow from [the quadratic strip](quadratic-strip-crowding.md) and [three-reservoir](strip-atomic-and-chain.md) arguments. The strengthening here is the length-dependent, local pair statement.

Set all $`J_d=[0,B\ell/n]`$. Then the theorem forbids $`\Omega(n\ell)`$ occupied longitudinal bins in any arbitrarily translated and rotated rectangle of length $`\ell`$ and width $`O(\sqrt{\ell/n})`$, because one representative per bin would give $`\Omega((n\ell)^2)`$ good pairs. In particular, with just $`\Delta=O(n)`$, every strip of width $`O(n^{-1/2})`$, in any direction, has only $`o(n)`$ occupied projected bins of width $`a/n`$. This is not a claim that the projected points inherit the isosceles-free condition. Exact equality is used only for the original planar distances.

For a geometric example, an arc of length $`\ell`$ with bounded curvature $`\kappa`$ and transverse perturbations bounded by $`u`$ lies in a suitably oriented rectangle of longitudinal extent $`O(\ell)`$ and transverse width $`O(u+\kappa\ell^2)`$. Indeed integration of the tangent variation, bounded by $`\kappa`$ times arclength from its midpoint, bounds displacement perpendicular to the midpoint tangent by $`O(\kappa\ell^2)`$. Assume also that perturbations have longitudinal excess $`O(\ell)`$, as is automatic for Euclidean perturbations of size $`u=O(\sqrt{\ell/n})`$. The strip conclusion applies if $`u+\kappa\ell^2=O(\sqrt{\ell/n})`$ and $`\delta=O(\ell)`$. When the fitted arc is nearly straight, widths larger than $`O(n^{-2/3})`$ can be admissible. This also works for rotated local backbones unrelated to a common centroid or comparison radius.

## Crowding at the intrinsic quadratic scale

The local palette bound also transfers the [three-reservoir theorem](strip-atomic-and-chain.md) to mesoscopic rectangles, without choosing any bin representatives. Let a subset $`T`$ with $`|T|\asymp n\ell`$ lie in a rectangle with longitudinal span at most $`\ell`$ and transverse width $`u=o(\ell)`$. Assume $`u>0`$, $`n\ell\to\infty`$ and $`\delta=O(\ell)`$. Translate its longitudinal interval to $`[0,\ell]`$. If the empirical distribution of $`x/\ell`$ in $`T`$ converges weakly to a law whose support has at least three points, then all but $`o(|T|)`$ projections lie in $`o(|T|)`$ intervals of length $`O(u^2/\ell)`$.

In fact, the diameter of $`T`$ is $`O(\ell)`$ by containment and $`\Omega(\ell)`$ by the support hypothesis; its distance count is $`O(n\ell)=O(|T|)`$ by the short-palette bound. Normalize by its own diameter. This gives strip height at most $`u/\mathop{\mathrm{diam}}(T)`$ and preserves three support sites on any subsequence on which $`\mathop{\mathrm{diam}}(T)/\ell`$ converges. Apply the earlier theorem and multiply its interval lengths by $`\mathop{\mathrm{diam}}(T)`$. The conclusion on the original sequence follows by taking a violating subsequence if necessary. At zero width the earlier [collinear argument](README.md#a-counterexample-family-would-have-dispersed-rigid-motion-energy) rules out the assumed local linear palette directly. The intrinsic-scale statement does not follow from the $`1/n`$-bin result when $`u^2/\ell`$ is much larger or much smaller than $`1/n`$.

## Remaining bottleneck

The argument needs $`\Omega(n\ell)`$ injective longitudinal representatives for a short-pair contradiction. Highly populated close projection bins can break that assumption in every thin strip one can construct. The group argument only rules out many exact length coincidences with resolved longitudinal offsets; no method here forces resolution of those offsets in a general few-distance configuration.

Literature cross-check: the [Erdős Problems entry](https://www.erdosproblems.com/657) and [Dumitrescu's paper](https://doi.org/10.1016/j.disc.2007.11.046) distinguish the established collinear result from the planar conjecture. The strip condition above does not apply that collinear theorem to a projection.

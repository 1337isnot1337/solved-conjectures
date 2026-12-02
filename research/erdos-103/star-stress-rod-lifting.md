# A stationary diameter star cannot isolate an optimizer

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This handles a genuinely singular forced core without an assumption of regular bar lengths.

**Proposition.** Let $`X`$ be an exact optimizer with $`n\ge3`$. If all its initially forced stationary diameters share a common endpoint, this order has infinitely many incongruent exact optimizers. In particular the forced diameter graph at finite multiplicity must contain either two vertex-disjoint edges or a triangle. If there are exactly two forced diameters, they must cross properly.

## Peeling a collinear rod from the stress

Use the [summed equilibrium](forced-stress-core.md) that is strictly positive on every initial forced row, and zero on every other row. Let $`Z`$ be its diameter endpoints. By the [support argument](connected-positive-stress-support.md), every anchor is in its positive unit support; all stressed unit sites are in $`\mathop{\mathrm{conv}} Z`$ by harmonicity.

Here is a peeling rule that does not require a star: suppose $`ab`$ is a positive diameter, $`a`$ is a leaf in the positive diameter graph, and $`a,b`$ are adjacent in the convex hull of the positive diameter endpoints. The contact force at $`a`$ must balance just the cable $`ab`$, so it is along $`a-b`$. The edge line of $`ab`$ supports the entire positive unit support. Each unit contact force at $`a`$ has the same weak sign of projection on the normal to this line. Thus every positive contact at $`a`$ must be on that line. The only possible positive unit neighbor is the next point on the line toward $`b`$. If this point is not $`b`$, it is not a cable anchor (three distinct hull vertices of $`X`$ cannot be collinear), so harmonicity again forces all its positive contacts to lie on the same line. Force balance requires the next unit neighbor, with the same multiplier. Continue to reach $`b`$: since no site of the support can lie beyond $`b`$ on this line, the chain cannot continue indefinitely. The same conclusion for just two anchors follows from the elementary collinear support argument.

Consequently $`D`$ is an integer, and a full unit chain joins $`a`$ to $`b`$ along the diameter. Its constant contact multiplier equals $`D`$ times the coefficient of $`ab`$, by equilibrium at $`a`$. The chain and its cable are themselves an equilibrium, which can be subtracted leaving all other coefficients nonnegative and unchanged. At each intermediate chain site the only positive unit edges were its two chain edges, and subtraction also balances the force at $`b`$.

If the positive diameter graph is a star with center $`o`$, take a leaf adjacent to $`o`$ in the current anchor hull and peel its chain. The remaining positive diameters are again a star at $`o`$, so continue. When all cable coefficients have been removed, no positive unit coefficient can remain (evaluate on uniform scaling). The original positive unit support is therefore precisely the collection of straight unit rods from $`o`$ to the cable leaves. Distinct rods share only $`o`$, since distinct diameters cannot be collinear. This decomposition applies to every star-supported nonnegative equilibrium, not only the summed one at an optimizer.

## Lifting every relative-interior motion of the forced star

Let $`v`$ be a velocity in the relative interior of the initial feasible cone. Every forced length has zero derivative, all other active inequalities are strict, and initially slack inequalities remain slack. Move the hub with velocity $`v_o`$. For a rod leading to an anchor $`a`$, write its consecutive original sites as $`x_j=o+j d`$, $`j=0,\dots,D`$, with $`d`$ unit and $`x_D=a`$. The forced cable length gives $`v_a-v_o=\omega D Jd`$ for some scalar $`\omega`$. The forced unit derivatives in the rod give $`d\cdot(v_{x_j}-v_o)=0`$ for every $`j`$, so write
```math
             v_{x_j}=v_o+j\omega Jd+c_j Jd,\qquad c_0=c_D=0.
```
Set $`d(t)=R_{\omega t}d`$, and realize the motion of this rod by
```math
             x_j(t)=o+t v_o+j\,d(t)+t c_j\,Jd(t).
```
This has exactly the prescribed derivatives. The forced cable length stays $`D`$. Every consecutive unit pair on the rod has squared distance $`1+t^2(c_{j+1}-c_j)^2`$, so no forced unit constraint is broken, even when the length-preserving bar motion by itself would have been impossible. Different rods can use their own $`\omega,c_j`$. Move sites outside the rods linearly. All other active inequalities are strict in the needed direction to first order, so the full curve is feasible for small positive time.

If at least one active inequality was unforced, its distance changes along the curve, giving infinitely many congruence classes. If all active inequalities were forced and there are at least two rods, rotate just one entire rod about $`o`$, keeping the others fixed; all affected cross inequalities were slack and a cross distance changes. If there is just one rod and all active inequalities were forced, any other site has only slack constraints and may move; such a site exists because a planar exact optimizer for $`n\ge3`$ is noncollinear. This proves the proposition.

The argument leaves the triangle and the properly crossing two-cable case open; it also does not treat general cores in which no anchor-side leaf can be peeled. It is not a proof of the full multiplicity conjecture.

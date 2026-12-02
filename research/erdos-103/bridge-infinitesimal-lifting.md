# Lifting an infinitesimal motion across a unit bridge

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the [two-diameter calculation](two-diameter-bridge-flex.md) to any number of crossing diameters, under an explicit exception.

Let $`S,T`$ be two parts of an exact optimizer, each with at least two sites, with exactly one crossing unit edge $`xy`$, $`x\in S,y\in T`$. Write $`L_0`$ for the half derivative of the squared bridge length and $`L_f`$ for that of any crossing diameter $`f`$ under a relative infinitesimal rigid motion of $`T`$ with $`S`$ fixed. Suppose there is a **nonzero** such motion satisfying
```math
                      L_0=0,\qquad L_f\le0\ \text{for all crossing diameters }f.
```
If no crossing diameter lies on the bridge line with the opposite orientation (orient every edge from $`S`$ to $`T`$), then there is a genuine nonconstant relative motion preserving unit separation and not increasing diameter. Consequently the order has infinitely many incongruent exact minimizers. The only omitted case is a diameter chord on the bridge line with its $`T`$ endpoint on the far $`S`$ side of the bridge.

Call the diameter constraints with $`L_f=0`$ stationary for the chosen velocity. Strictly shortening constraints remain so on any smooth correction with that velocity, and initially slack inequalities survive. If no diameter is stationary, use any bridge-preserving curve with the given tangent. If only one $`f`$ is stationary and $`L_0,L_f`$ are independent on the three-dimensional space of relative rigid velocities, use the implicit function theorem for those two squared lengths. It gives a smooth local one-dimensional family holding both lengths exactly, with the prescribed nonzero tangent. Dependence of these two rows occurs only for a diameter on the bridge line: proportional translation coefficients force parallel supporting lines, and the rotation coefficients then force the lines to coincide.

## Two or more stationary diameters

Such a velocity cannot be a pure translation, because distinct diameter lines are nonparallel, and a translation orthogonal to both would be zero. It is therefore rotation with nonzero rate about a finite center $`c`$. The bridge condition puts $`c`$ on the bridge line; stationarity puts $`c`$ on each stationary diameter line. These diameter chords share or cross at $`c`$, so $`c`$ belongs to all their segments. If $`c`$ is not in the open bridge segment, bare rotation does not decrease the bridge and does not increase any stationary diameter, as in the two-diameter calculation.

If $`c`$ is inside the bridge, apply the same second-order translation that holds the bridge at unit length. For any stationary diameter with neither endpoint a bridge site, the bound $`r(D-r)\ge D/2-1/4>D/4`$ from that calculation still applies, with $`r`$ the distance from its $`S`$ endpoint to $`c`$. For a diameter containing a bridge endpoint, its line is the bridge line, and it points in the bridge direction. Write $`x=-s e,\ y=t e`$ about $`c`$, $`e=y-x,\ s+t=1`$. If its $`S`$ endpoint is $`x`$, then $`r=s`$ and its squared-distance quadratic coefficient is
```math
 -s(D-s)+Dst=-s^2(D-1)<0.
```
If its $`T`$ endpoint is $`y`$, exchange $`s,t`$ to obtain $`-t^2(D-1)<0`$. Thus every stationary diameter strictly shortens under the corrected rotation.

## A single stationary diameter collinear and co-oriented with the bridge

Now only that diameter needs a second-order check. Use coordinates $`x=0,\ y=e`$ with $`e`$ unit. Its endpoints must be $`a=-A e\in S`$ and $`b=(1+B)e\in T`$ with $`A,B\ge0`$: since both bridge sites belong to the packing, they must lie on the diametral segment when it is collinear with them, and the other orientation is excluded. Here $`D=1+A+B>1`$.

If the tangent is pure translation perpendicular to $`e`$, translate $`T`$ by $`\xi Je+(\sqrt{1-\xi^2}-1)e`$, matching the sign and rate of the given tangent by the parameter $`\xi`$. The bridge stays unit length, and the diametral squared distance is $`D^2+(1-D)\xi^2+O(\xi^4)`$, strictly decreasing for small nonzero $`\xi`$.

Otherwise the tangent is rotation about some $`c=u e`$ on the bridge line, where $`u`$ may be outside $`[0,1]`$. Use the same bridge-preserving translation formula with $`s=u,\ t=1-u`$; it is defined for sufficiently small angle, even when $`s`$ or $`t`$ is negative. The quadratic coefficient for this diametral pair is
```math
 (-A-u)(1+B-u)+Du(1-u)
    =-A(1-u)^2-Bu^2-AB.
```
It is negative except for $`A=0,u=0`$ or $`B=0,u=1`$, since $`A+B>0`$. In those exceptional cases bare rotation about the coincident bridge and diameter endpoint holds both lengths exactly. Thus the curve exists in all the stated cases.

Any curve constructed here actually moves the relative placement, since a nonzero infinitesimal rigid motion cannot vanish at two distinct sites of $`T`$, and $`S`$ supplies two fixed sites. As in the previous checkpoint, this gives infinitely many incongruent exact optimizers. Thus at a finite-multiplicity order every nonpendant unit bridge not subject to the reversed-collinear exception must already be first-order locked in the two-dimensional space of bridge-preserving relative motions. This is a test on those cuts only, not a proof that exact optimizers have such bridges or satisfy the test.

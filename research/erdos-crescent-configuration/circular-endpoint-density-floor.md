# High-rank endpoints bound the density floor of a circle limit

**Erdős #217, issue #1188. Partial obstruction.** For a nonuniform atomless circle limit, quotient by its exact rotational periods and normalize the quotient circumference to one. If $`f`$ is the quotient density and $`V`$ its total variation on the circle, then
```math
                       f(x)\ \ge\ V/2
                    \quad\text{for almost every }x\text{ with }f(x)>0 .
```
In the positive-floor case this improves the scalar cap $`V\le 2\int f^2`$ to $`V\le 2\mathop{\mathrm{ess\,inf}}f`$. For example $`f(x)=1+a\cos(2\pi x)`$, with $`0<a<1`$, is impossible for $`a>1/3`$. No assertion of realizability is made for smaller amplitudes.

## Keep the first endpoint in the rank measure

As in [the circular rank cap](circular-period-rigidity.md), remove $`o(n)`$ outliers and $`o(n^2)`$ edges so that each color has indegree and outdegree at most one when edges are oriented by the shorter clockwise angular displacement. One may additionally discard colors that lost more than $`\eta_n n`$ edges, $`\eta_n\to0`$, still losing $`o(n^2)`$ edges. Give mass $`1/n^2`$ to each order of every retained unordered edge. Record $`(x,t,r)`$, where $`x`$ is the first endpoint's angle, $`t`$ the signed difference from first to second endpoint, and $`r=j/n`$ is original normalized rank. A subsequential weak limit $`\Pi`$ is a probability. Its $`(x,t)`$ marginal is the product law of two angles pushed by $`(X,Y)\mapsto(X,Y-X)`$, and its $`r`$ marginal is $`2r\,dr`$.

Both directions together give at most two first-endpoint occurrences per vertex in every retained color. Summing continuous nonnegative tests of $`(x,r)`$ against the empirical measures and bounding by the full point/rank product therefore gives
```math
                    \Pi_{x,r}\le 2\,\mu(dx)\,dr ,
```
where $`\mu`$ is the angular law. In detail the empirical comparison is between the joint counting measure and $`2(n^{-1}\sum_i\delta_{x_i})\otimes(n^{-1}\sum_{j=1}^{n-1}\delta_{j/n})`$. The inequality passes to the limit. The circle matching argument also gives $`r\le C(t)`$ on this joint measure, where $`C`$ is the common-submeasure cap of $`\mu`$ with its rotate. Indeed along any surviving edge subsequence with limiting rank and angle, the associated color matchings give a limiting common-submeasure transport of mass $`r`$. Reversing signs leaves $`C`$ unchanged.

Project both $`x`$ and $`t`$ to the finite quotient by the exact periods of $`\mu`$. This preserves the endpoint bound, the joint product marginal described above, and the rank bound because overlap commutes with the invariant uniform lift. Write $`f`$ for the quotient density and $`\nu=f\,dx`$ for its probability law. The quotient has no nonzero exact periods.

## High ranks consume short-angle edges at typical endpoints

The [absence of singular circle limits](circular-no-singular-limits.md) gives bounded density, and [the circular variation bound](circular-period-rigidity.md) gives finite variation. Since the quotient is nonuniform, $`V=\mathop{\mathrm{Var}}(f)>0`$. The translate deficit has the exact first-order asymptotic
```math
              1-C(t)=\tfrac12\|f-f(\cdot-t)\|_1
                       =\tfrac V2 |t|+o(|t|)
              \qquad (t\to0).
```
The lower derivative estimate follows from smooth periodic tests bounded by one. The reverse bound $`\|f-f(\cdot-t)\|_1\le V|t|`$ follows by integrating the distributional derivative over translates, or first smoothing and applying the fundamental theorem of calculus.

Let $`c(s)=\max_{\mathop{\mathrm{dist}}(t,0)\ge s}C(t)`$. Then $`1-c(s)=Vs/2+o(s)`$: a maximizing shift approaches zero by the absence of nonzero periods, comparison with $`t=s`$ gives the upper estimate, and its distance being at least $`s`$ gives the lower estimate. Thus the mass of ranks $`r>c(s)`$ is $`1-c(s)^2=Vs+o(s)`$, and by the rank cap these ranks have $`|t|<s`$ modulo the circle.

Let $`\rho_s`$ be their first-endpoint marginal. The comparison $`\Pi_{x,r}\le2\nu(dx)\,dr`$ gives $`\rho_s\le2(1-c(s))\nu`$. The difference of these measures is positive of mass
```math
                      2(1-c(s))-(1-c(s)^2)=(1-c(s))^2.
```
Consequently $`\rho_s/s`$ converges in total variation to $`V\nu`$.

On the other hand every edge contributing to $`\rho_s`$ has short angular displacement, so
```math
             \rho_s(dx)\le f(x)\!\int_{-s}^{s} f(x+t)\,dt\,dx .
```
After division by $`s`$, the right-hand density tends to $`2f^2`$ in $`L^1`$ by translation continuity in $`L^2`$ and Cauchy–Schwarz. The domination therefore gives $`Vf\le2f^2`$ almost everywhere, as claimed.

## Consequences and limits

For $`f=1+a\cos(2\pi x)`$, $`0<a<1`$, the period group is trivial, $`V=4a`$, and the density floor is $`1-a`$. The obstruction requires $`a\le1/3`$; the scalar variation bound alone allows $`a\le 2-\sqrt{2}`$, by solving $`4a\le 2(1+a^2/2)`$. So amplitudes in $`(1/3,2-\sqrt{2}]`$ illustrate the strict improvement. More generally for a full-support density with positive floor and peak $`M`$, the cyclic variation bound $`V\ge 2(M-\mathop{\mathrm{ess\,inf}}f)`$ also gives $`M\le 2\mathop{\mathrm{ess\,inf}}f`$. If the density actually vanishes on a set of positive measure, the earlier zero-floor result still gives the more specific uniform periodic arc profile.

This is a constraint on atomless circle limits, not a reduction from arbitrary crescent configurations. It neither excludes uniform limits nor proves a finite realization of any nonuniform profile.

# Circle limits with a zero density floor are periodic uniform arcs

**Erdős #217, issue #1188. Partial obstruction.** Suppose a normalized unbounded sequence of planar general-position crescents has a weak limit on a circle with an $`L^2`$ density $`f`$ in angular coordinates. Normalize the circumference in these coordinates to one. If $`\mathop{\mathrm{ess\,inf}}f=0`$, then the law must be uniform on a finite union of equally wide arcs, with their starts equally spaced. Thus a nonuniform density that approaches zero cannot survive on a circle unless it is piecewise constant of this exact form. A strictly positive density and the uniform full-circle law are not excluded.

## Circular rank cap

Write $`\mathbb T=\mathbb R/\mathbb Z`$. Remove $`o(n)`$ points outside a shrinking annulus about the limiting circle and project the rest radially. Orient each edge along the shorter clockwise angular displacement, with arbitrary consistent orientation in a tie. If a retained apex has two equal-length outgoing edges, both angular displacements from that apex are in $`[0,1/2]`$, and their difference tends uniformly to zero: on the circle the chord function $`2R\sin(\pi t)`$ is strictly increasing there, and the discrepancy between actual and projected lengths tends uniformly to zero. The same holds for incoming edges. By atomlessness the corresponding potential unordered bases number $`o(n^2)`$, and each base has at most two apices by general position. Ties in angle at $`0`$ or $`1/2`$ obey the same closed angular displacement constraints. Removing $`o(n^2)`$ edges therefore makes each exact color a directed matching, with one allowed edge in and one out at each vertex.

Discard also colors losing more than $`\eta_n n`$ edges, with $`\eta_n\downarrow0`$ slowly, at another cost $`o(n^2)`$. For a sequence of retained colors with limiting chord corresponding to $`t\in[0,1/2]`$, the angular edge measure divided by $`n`$ has submarginals of the limiting law and lies on $`y=x+t`$ in every weak limit. Therefore the limiting normalized original rank is at most
```math
 C(t)=1-\frac12\|f-f(\cdot-t)\|_1.
```
The formula is the maximum common-submeasure mass of the law and its rotate. The cap is continuous by translation continuity in $`L^1`$, and $`C(-t)=C(t)`$.

In particular, for every nonempty closed symmetric $`T\subset\mathbb T`$,
```math
 \Pr(X-Y\in T)\le \left(\max_{t\in T} C(t)\right)^2
```
for independent $`X,Y`$ of density $`f`$. To obtain the inequality first count unordered edges with projected displacement in an open neighborhood of $`T`$. All their retained colors have normalized rank at most the maximum cap on the closed neighborhood, plus $`o(1)`$, by compactness and the matching reduction. A rank prefix through $`c n`$ contains at most $`(c^2/2+o(1))n^2`$ edges. Pass to the weak product limit for the open neighborhoods and shrink them. Symmetry of $`T`$ and the neighborhoods lets one use unoriented differences; the factor $`1/2`$ from unordered pairs cancels the one from the prefix.

## Cut around all exact rotation periods

Let $`H=\{t:C(t)=1\}`$, the closed subgroup of rotation periods of $`f`$ modulo equality almost everywhere. An infinite closed subgroup of the circle is the full circle (arbitrarily small nonzero steps give dense finite nets); in that case averaging the translation equality shows $`f=1`$ almost everywhere. Otherwise $`H=\{0,1/m,\ldots,(m-1)/m\}`$ for some $`m\ge1`$. For instance a nonzero least positive element of a finite subgroup divides 1 and generates it.

Put $`T_s=\{t:\mathop{\mathrm{dist}}(t,H)\ge s\}`$, for $`0<s<1/(2m)`$, and let $`c(s)=\max_{T_s}C`$. The difference law has continuous density $`\int f(x)f(x+t)\,dx`$ by $`L^2`$ translation continuity, and at each period this density equals $`\int f^2`$. Thus
```math
 1-c(s)^2\ \le\ \Pr(\mathop{\mathrm{dist}}(X-Y,H)\lt s)
 =2ms\int f^2+o(s).
```
Let $`t_s`$ attain the maximum in $`T_s`$. Then $`c(s)\to1`$, so by compactness $`\delta_s=\mathop{\mathrm{dist}}(t_s,H)\to0`$. Invariance under $`H`$ and evenness give $`C(t_s)=C(\delta_s)`$, with $`\delta_s\ge s`$. Testing $`f-f(\cdot-\delta_s)`$ against smooth periodic functions bounded by one gives
```math
 \mathop{\mathrm{Var}}_{\mathbb T}(f)
 \ \le\ \liminf_{s\downarrow0}\frac{2[1-C(\delta_s)]}{\delta_s}
 \ \le\ 2m\int f^2,
```
where the last inequality uses $`1-c(s)^2\le 2ms\int f^2+o(s)`$ and $`c(s)\to1`$. The use of the whole period set is important: attempting to cut only around zero gives a vacuous tail bound if the law has a nontrivial rotation period.

## Equality case at zero density floor

Finite variation implies boundedness. Put $`M=\mathop{\mathrm{ess\,sup}} f`$. A periodic BV function of period $`1/m`$ and essential infimum zero must rise from arbitrarily close to zero to arbitrarily close to $`M`$, then fall back, within each period considered as a circle. Thus $`\mathop{\mathrm{Var}}_{\mathbb T}(f)\ge 2mM`$. But $`\int f^2\le M\int f=M`$, so equality holds. In particular $`f`$ equals $`M`$ on its positive set almost everywhere, and zero elsewhere. Two distinct positive arcs separated by positive-measure zero regions on the quotient circle would make its variation at least $`4M`$: take alternating Lebesgue points of the two values in cyclic order. Equivalently a zero-one BV function on a circle with variation two has just two transitions. Thus on the quotient circle of circumference $`1/m`$ the positive set is a single interval up to null sets. Lifting it gives the asserted $`m`$ equally spaced arcs of common width.

## The surviving test case

The scalar prefix bound cannot eliminate these periodic arc laws on its own. In quotient angle of circumference $`p=1/m`$, for a uniform arc of width $`w<p`$ the cap at angular displacement $`\delta\in[0,p/2]`$ is
```math
 C(\delta)=\frac{(w-\delta)_++(w-p+\delta)_+}{w}.
```
The density of the folded difference $`\delta`$ is $`2C(\delta)/w`$ away from endpoints. The cap decreases linearly from 1 and is then constant (possibly zero). The folded difference mass between a threshold and the endpoint is exactly the square of its cap when the threshold is in the strictly decreasing region: the complementary mass is $`2\delta/w-\delta^2/w^2`$. Within the constant region the tail mass is at most that square. This verifies the scalar rank-prefix inequality for every symmetric set by enclosing it in the tail starting at its least folded displacement. These are limiting profiles only; they supply no finite planar general-position examples.

For positive density floor the same argument gives only $`\mathop{\mathrm{Var}}_{\mathbb T}(f)\le 2m\int f^2`$, without an equality mechanism. The proof neither removes the $`L^2`$ requirement nor reduces arbitrary planar limits to circle limits.

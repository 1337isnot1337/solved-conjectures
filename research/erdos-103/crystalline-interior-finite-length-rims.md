# A crystalline interior cannot have a rim organized in long constant-length runs

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Improves the range of the [near-unit rim obstruction](crystalline-interior-unit-rim-obstruction.md) by using the whole forbidden region of each boundary vertex rather than a uniform erosion. No finite-multiplicity hypothesis.

**Theorem.** Fix any finite nonempty set $`A\subset[1,\infty)`$ of nominal side lengths. Let $`X`$ be a sufficiently large exact diameter minimizer, $`\Lambda`$ any pose of the unit triangular lattice, and $`D=\mathop{\mathrm{diam}}X`$. Label the cyclic hull sides by arbitrary $`a_j\in A`$. Write $`\ell_j`$ for their lengths, $`E=\sum_j|\ell_j-a_j|`$, $`J=\#\{j:a_{j-1}\ne a_j\}`$, and $`b`$ for the number of points of $`X`$ not in $`\Lambda`$ other than the true hull vertices. Then
```math
                         b+E+J\gg_A D .
```
In particular this rules out a crystalline interior, without additional sites on hull edges, under any bounded fixed nominal length and sublinear total length error. It also rules out several such lengths when the changes of label are sublinear. At finite multiplicity, additional sites on hull edges cannot occur by the [hull endpoint condition](hull-endpoint-density.md), so $`b`$ only counts off-lattice interior sites. The theorem does not treat rapid length mixing, continuum resonances, nor unrestricted minimizers.

## Phase cancellation with a finite alphabet

Suppose for a contradiction that $`b+E+J=o(D)`$ along a sequence. Set $`K=\mathop{\mathrm{conv}}X`$, $`P=P(K)`$, let $`v_j`$ be its $`m`$ hull vertices, enumerated counterclockwise, and write $`v_{j+1}-v_j=\ell_j t_j`$, $`|t_j|=1`$. The near-disk comparison puts $`K`$ between centered disks of radii $`D/2\pm O(\sqrt D)`$. Thus $`P\sim\pi D`$; also $`P\le m\max A+E`$ and $`\ell_j\ge1`$, so $`m\asymp_A D`$. As in the near-unit note, all supporting normals at a boundary point make angle $`O(D^{-1/4})`$ with its radial unit vector. Along the counterclockwise boundary the polar angle advances at rate $`\gg1/D`$ per unit arclength. In particular the sides whose tangent directions lie in a fixed finite union of arcs of total measure $`\eta`$ have total length $`O(D\eta)+o(D)`$, enlarging the arcs by $`O(D^{-1/4})`$ to bound the corresponding radial directions.

Rotate to make the lattice direction fixed. Fix $`a\in A`$, a radial angle interval $`I`$, and a nonzero reciprocal lattice vector $`k`$. We claim
```math
 \sum_{\{j:\,a_j=a,\;\arg v_j\in I\}}e^{2\pi i k\cdot v_j}=o(D).
```
In this sum the nominal increments are $`\beta_j=a\,k\cdot t_j`$; the actual increment differs by at most $`|k|\,|\ell_j-a_j|`$. For fixed $`\eta>0`$, discard all nominal increments within $`\eta`$ of integers. These directions lie in a finite union of arcs of measure tending to zero with $`\eta`$, because a nonconstant cosine has finite level sets on a turn. Since each side has length at least one, the discarded indices number $`D\,o_{\eta\downarrow0}(1)+o(D)`$. The surviving indices break into $`O_{a,k}(1+J)`$ consecutive runs on which the cosine is monotone and the nominal increments stay in one interval $`[p+\eta,p+1-\eta]`$: both the tangent and radial angles are cyclically monotone. On each run the summation-by-parts estimate from the near-unit note gives $`O(1/\eta)`$ plus $`O_k(1/\eta)`$ times the sum of length errors on that run. Indeed, with $`z_j=e^{2\pi i k\cdot v_j}`$, rewrite $`z_j`$ as $`(z_{j+1}-z_j+R_j)/(e^{2\pi i\beta_j}-1)`$, where $`|R_j|\le2\pi|k|\,|\ell_j-a_j|`$. The reciprocal has total variation $`O(1/\eta)`$ on each monotone interval, by its cotangent expression. For fixed $`\eta`$, the total is $`o(D)`$ apart from discarded indices; send $`\eta`$ to zero. Lattice translations multiply phases by constants of modulus one. Removing a further $`o(D)`$ vertices from the sum does not affect the conclusion.

Consequently for any fixed bounded domain $`S\subset\mathbb R^2`$ with area-zero boundary, the sum of $`\#(\Lambda\cap(v_j+S))`$ over any such class of retained indices is
```math
       \frac{|S|}{q}\#\{\text{indices in the class}\}+o(D),
       \qquad q=\sqrt3/2.
```
This follows by summing the periodized indicator, approximating it from above and below using continuous periodic functions, then by trigonometric polynomials. The statement uses errors $`o(D)`$ even if a class has $`o(D)`$ vertices and does not need individual class frequencies to converge.

## Disjoint forbidden caps

Put $`r_j=v_j/|v_j|`$ and let $`\tau_j`$ be its counterclockwise quarter-turn. For a fixed sufficiently small $`\epsilon>0`$, use the open cap
```math
 S(a,\epsilon)=\{(u,d): |u|\lt a/2-\epsilon,\quad d>\epsilon,\quad
                                     u^2+d^2<(1-\epsilon)^2\},
 \qquad
 C_j=\{v_j+u\tau_j-d r_j:(u,d)\in S(a_j,\epsilon)\}.
```
As $`\epsilon`$ decreases to zero, the area for $`a=1`$ tends to
$`2\int_0^{1/2}\sqrt{1-u^2}\,du>q`$, since the integrand is strictly above $`q`$ away from the right endpoint. The caps are nested as $`a`$ increases. Fix $`\epsilon`$ and $`\gamma>0`$ small enough that every cap has area at least $`q+2\gamma`$. Discard vertices at a label change and vertices where either adjacent side has length error $`>\epsilon/2`$; the count discarded is $`O(J+E/\epsilon)=o(D)`$.

Every retained cap is strictly inside $`K`$, for sufficiently large $`D`$. For a supporting normal within $`\epsilon/4`$ of $`r_j`$, the shift into $`K`$ increases the slack by at least $`\epsilon\cos(\epsilon/4)-\sin(\epsilon/4)>0`$ (take $`\epsilon<.1`$). For a supporting normal outside this fixed angular interval the original slack at $`v_j`$ is $`\gg_\epsilon D`$ by the disk sandwich. And every cap is forbidden to all points of $`X`$ by distance less than one to $`v_j`$.

The retained caps are disjoint. Otherwise their vertices $`v_i,v_j`$ have Euclidean separation at most two. Their short radial angular separation is $`O(1/D)`$ and their boundary arc along that short angular interval has length $`O(1)`$, by the lower bound on angular advance per unit arclength. All tangents on that arc are within $`O(D^{-1/4})`$ of a common oriented tangent by the normal bound. Therefore the absolute projection of $`v_i-v_j`$ onto $`\tau_i`$ is the arc length minus $`o(1)`$, uniformly. If the endpoints are consecutive along this arc, they share the same nominal length (both are away from changes) and the length is at least $`(a_i+a_j)/2-\epsilon/2`$. If they are not consecutive, the arc includes a different incident side at each endpoint, so its length is at least $`a_i+a_j-\epsilon`$. In either case the projection is at least $`(a_i+a_j)/2-\epsilon/2-o(1)`$ since $`a_i,a_j\ge1`$ and $`\epsilon<.1`$. On the other hand, a point in both caps would make this projection at most $`(a_i+a_j)/2-2\epsilon+o(1)`$, from the two tangential half-widths and $`|r_i-r_j|=O(1/D)`$. This is impossible.

Partition the radial angles into finitely many intervals of small fixed width. For each interval and nominal label, there is a fixed cap shape $`S'`$ that is contained in every rotation of $`S(a,\epsilon)`$ in the interval, and whose area is at least $`q+\gamma`$. For example slightly tighten each of the three strict inequalities defining the cap and use the midpoint rotation, then make the interval narrow enough; continuity of area under tightening follows from the area-zero boundary. Apply the phase-counting statement to each fixed cap and its retained class. Since the caps are disjoint and $`m\asymp_A D`$, at least $`(1+\gamma/q)m+o(D)`$ *distinct* lattice sites strictly inside $`K`$ are forbidden by the retained vertices.

## Contradiction to optimality

The [uniform near-disk lattice discrepancy estimate](crystalline-interior-unit-rim-obstruction.md), used at erosion $`s=0`$, gives $`\#(\Lambda\cap K)=|K|/q+o(D)`$. A member of $`X`$ is either a hull vertex, an off-lattice nonvertex, or an available lattice site of $`K`$. Hence
```math
 n\le m+b+|K|/q-(1+\gamma/q)m+o(D)
    \le\pi (D/2)^2/q-(\gamma/q)m+o(D).
```
The possible overcount of on-lattice hull vertices in this inequality is harmless. Conversely, translating the unit triangular lattice over disks of radius $`r<D/2`$ gives $`n-1\ge\pi r^2/q`$ by averaging and exact optimality; take $`r\uparrow D/2`$. This is a contradiction and proves the theorem.

The cancellation step explains a specific remaining obstruction. A varying length can maintain nominal increment near an integer over a macroscopic range of tangent directions by tracking an inverse cosine; monotonicity of the tangent alone does not give oscillation in such a model. No claim is made that actual optimal rims exhibit this resonance.

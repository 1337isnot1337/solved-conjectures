# Locating the three summands on the circle

Use the [projective labels](labels.md) in the cyclic group of order $`M=q^4+q^3+q^2+q+1`$. Identify this group with the multiples of $`1/M`$ in $`\mathbb R/\mathbb Z`$ by **any** isomorphism. For a label $`[x]`$ write $`l(x)`$ for the resulting point. The following estimates are uniform also in this choice.

**Arc lemma.** An arc of length $`u`$ contains

```math
qu+O(\sqrt q\log q)
```

of the $`q+1`$ points. Fix any nonshort $`g`$. In the ordered six-distinct-label solutions

```math
\sum_{i=1}^3([x_i]-[y_i])=g
```

require $`l(x_i)-l(y_i)`$ for $`i=1,2`$ to lie in specified arcs of lengths $`u,v`$ respectively. Their count is

```math
q^2uv+O(q^{3/2}\log^2 q).
```

In particular, if the target has a specified real lift $`s`$ between $`q^{-1/10}`$ and $`1+q^{-1/10}`$, there are $`\gg q^2s^2`$ such solutions whose three positive differences, taken in $`(0,1)`$, sum to exactly $`s`$. Indeed take the first two in $`[(1/3-1/40)s,(1/3+1/40)s]`$. Their sum subtracted from $`s`$ lies strictly between zero and one, so is the required third difference.

## A character estimate on curves

We detail the uniformity in character order. Let $`X`$ be a smooth projective geometrically connected curve over $`k=\mathbb F_q`$ of bounded genus. Remove a bounded number of geometric points, stably under Frobenius, to obtain $`U`$. Let $`h_1,\ldots,h_r`$, with $`r=1`$ or $`2`$, be rational functions on $`X`$ over $`K=\mathbb F_{q^5}`$, regular and invertible on $`U`$. Include the five coefficient conjugates for each function in the following test. For each $`j`$ suppose there is a geometric point where $`h_j`$ has a simple zero and all the other entries in the list of $`5r`$ functions are units. Then for characters $`\chi_j`$ of $`K^\times`$, at least one nontrivial,

```math
\sum_{P\in U(k)}\prod_{j=1}^r\chi_j(h_j(P))=O(\sqrt q).
```

To see this use the torus obtained by restriction of scalars from $`K`$ to $`k`$, once per function. In split coordinates its $`q`$-power Frobenius $`F`$ has components $`w_{i-1}^q`$, indices modulo five, ordering the embeddings by successive $`q`$-powers. Pull back $`F(w)/w=h`$ for the vector of functions. This is an étale cover of $`U`$, with deck group $`H=(K^\times)^r`$ defined over $`k`$. At a rational point Frobenius acts on the fiber by multiplication by the vector of function values.

Over the algebraic closure, for any one function, write $`h^{(i)}`$ for its coefficient conjugates. Eliminating the other coordinates gives

```math
w_0^{q^5-1}=h^{(0)}(h^{(4)})^q(h^{(3)})^{q^2}(h^{(2)})^{q^3}(h^{(1)})^{q^4}.
```

At the test point the valuation is one for this equation and zero in the other factor if present. Hence geometric inertia contains the entire corresponding cyclic factor, by total ramification there and absence of ramification in the other equation. The geometric monodromy contains all factors. The smooth projective completion $`Y`$ is geometrically connected, with tame ramification only over the removed points.

Write $`n=|H|`$. Riemann–Hurwitz gives $`g_Y=O(n)`$. On first étale cohomology with characteristic-zero coefficients at a prime different from the field characteristic, **each** character space has bounded dimension. In fact for $`a\in H`$ different from the identity, the [curve trace formula](https://stacks.math.columbia.edu/tag/03TW) gives

```math
\mathop{\mathrm{Tr}}(a\mid H^1(Y))=2-\#\mathop{\mathrm{Fix}}(a).
```

A nonidentity tame stabilizer element has derivative different from one at a fixed point, so multiplicities are one. The sum of these fixed-point counts over all $`a\ne1`$ is $`\sum_{P\in Y}(e_P-1)=O(n)`$ by tameness and the bounded branch set. Apply the character projector, dividing by $`n`$ and including the identity trace $`2g_Y`$.

Now weight the fixed-point counts of $`a^{-1}F`$ by the product character at $`a`$ and average over $`a`$. Over $`U`$ this gives exactly the sum in question. Over each removed rational base point the contribution has absolute value at most one, by transitivity on the geometric fiber and the stabilizer size. All fixed points are simple since Frobenius has zero derivative. The constant and degree terms of the trace formula vanish on averaging. The remaining trace is on one character space, with Frobenius eigenvalues of absolute value $`\sqrt q`$ by [Weil's theorem for curves](https://stacks.math.columbia.edu/tag/03W2). This proves the estimate.

## Applying the estimate

The first assertion of the lemma uses $`X=\mathbb P^1`$ and $`h=\theta-x`$. The five conjugate roots are distinct. Any character of the projective quotient lifts to one of $`K^\times`$. The label at infinity costs at most one term.

For the second assertion use the quadratics, cubics and coordinates from [the family and geometric irreducibility argument](labels.md). A change of chart translates all label points by the same amount, harmless for both assertions. Choose a rational infinity avoiding the quadratic roots. With $`L=aX+b`$, the cubic roots are the preimages of $`b`$ under the two degree-three maps

```math
X\longmapsto f(X)-aX,\qquad X\longmapsto g_0(X)-aX.
```

For all but $`O(1)`$ slopes $`a`$ over the algebraic closure, both have degree three with full affine cubic equations, and the two sets of finite branch values are nonempty, simple and disjoint. Here are details of this specialization. Exclude the slopes canceling leading coefficients. The two distinct discriminant curves from the earlier argument are generically simple, and each projects separably and dominantly to $`a`$ since $`a=f'(X)`$ or $`g_0'(X)`$ with nonvanishing derivative as a rational function. Their intersections, singularities and exceptional fibers therefore exclude only boundedly many slopes, by bounded degrees. Poles common to numerator and denominator cannot arise, by the coprimality in that argument.

Each map is geometrically transitive, and a simple finite branch point supplies a transposition. The disjoint finite branch values rule out a shared discriminant field. Thus for each retained rational slope the simultaneous ordered-root cover of the $`b`$-line has geometric group $`S_3\times S_3`$ and is geometrically connected. Its smooth projective model has bounded genus by tame Riemann–Hurwitz, since the group has order 36, the characteristic is at least seven and the branch set has bounded size.

For each root $`\alpha`$ of $`D`$, also exclude slopes for which

```math
b_\alpha=f(\alpha)-a\alpha=g_0(\alpha)-a\alpha
```

is a branch value or coincides with $`b_\beta`$ for another root. The five lines are distinct. None is a discriminant component, since the generic tangent slope of either discriminant curve varies. Thus again only boundedly many slopes are lost.

On this curve take

```math
h_i=\frac{\theta-x_i}{\theta-y_i},\qquad i=1,2.
```

Remove points over infinity, branch values and the five $`b_\alpha`$. The remaining rational points record exactly the ordered solutions on this affine slice with six distinct roots. Indeed a shared root must be a root of $`D`$, and the normalized polynomial identity recovers the two cubics uniquely. At $`b_\theta`$ choose an ordering with $`x_i=\theta`$ and $`y_3=\theta`$. All roots within each cubic are simple and the other conjugates of $`\theta`$ are absent. Also $`x_i-\theta`$ has a simple zero since $`b=f(x_i)-ax_i`$ is unramified there. Thus $`h_i`$ passes the test for each $`i`$ separately. Using the third negative position here is important.

For each nontrivial character pair the resulting sum over all the ordered solutions is $`O(q^{3/2})`$, adding $`O(\sqrt q)`$ per slope. The omitted slopes cost $`O(q)`$ terms since each normalized cubic pair has at most 36 orderings. Tuples using infinity likewise cost $`O(q)`$ by the one-label estimate. The principal count is $`q^2+O(q^{3/2})`$ by the original label lemma.

Finally, a cyclic interval of length proportion $`u`$ has normalized Fourier coefficients with constant term $`u+O(1/M)`$ and sum of absolute values $`O(\log M)`$. Indeed the geometric series gives a bound $`O(1/j)`$ at frequency of least positive absolute value $`j`$. Expanding one or two intervals gives the asserted estimates.

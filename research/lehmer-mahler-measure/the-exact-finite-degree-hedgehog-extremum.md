# The exact finite-degree hedgehog extremum

Van Ittersum, Ringeling and Zudilin ask for the minimum $`C_n`$ of a product of arc maxima of a monic polynomial with $`n`$ roots on the unit circle. Their Theorem 3 gives a Chebyshev construction and hence an upper bound. In their notation the exact answer to Question 2 is
```math
             C_n=T_n(2^{1/n})^{1/n}\qquad(n\ge1),
```
where $`T_n(\cosh v)=\cosh(nv)`$. We prove the missing lower bound. With arbitrary angles and any number of segments the exact infimum of the product of the endpoint moduli truncated below at one, at prescribed logarithmic capacity at least $`T\ge1`$, is
```math
                 (\sqrt T+\sqrt{T-1})^2.
```
Here capacity is planar logarithmic capacity, normalized so the unit disk has capacity one. The quantity $`C_n`$ in the paper is the square root of the corresponding radial product for its equal-weight configuration. [Original questions, Theorems 3–4 and Section 4](https://doi.org/10.1017/S0004972721000654).

## One radial extension on a regular star

Let $`K_0`$ consist of the $`n`$ unit segments in the $`n`$th-root directions. Its capacity is $`4^{-1/n}`$ by taking the polynomial preimage of $`[0,1]`$ under $`z\mapsto z^n`$. The normalized exterior map onto the exterior of the unit disk satisfies
```math
 \Phi(z)^n=2z^n-1+2\sqrt{z^n(z^n-1)},\qquad
 \Phi(z)\sim4^{1/n}z .
```
The right side is the exterior map of the interval evaluated at $`z^n`$, with the square root positive above one. The normalized root exists because the right side has winding number $`n`$ around zero on a circuit of the star. It gives a conformal map since the interval map is univalent and rotation by $`2\pi/n`$ multiplies $`\Phi`$ by the same rotation. The extension of the positive ray from one to $`e^t`$ therefore maps to a radial segment from one to $`s`$, where
```math
          \log s=\frac{2}{n}\mathop{\mathrm{arcosh}}(e^{nt/2}).
```
The unit disk with the segment to $`s`$ has capacity $`(2+s+s^{-1})/4`$, by the Joukowski map to the interval $`[-2,s+s^{-1}]`$. Consequently the log capacity increase over $`K_0`$ upon extending any single ray is
```math
       f_n(t)=2\log\cosh\!\left(\frac{\mathop{\mathrm{arcosh}}(e^{nt/2})}{n}\right).
```

Renggli's inequality bounds the product of the capacities of a union and its intersection by the product of the individual capacities. For extensions of different rays of $`K_0`$, the intersection is the common base. For a star on this grid with radii $`r_i`$, put $`t_i=\log^+r_i`$ and $`L=\sum_i t_i`$, taking a zero radius to contribute zero. Enlarge short or missing rays to one and apply the inequality successively. This gives
```math
 \log\mathop{\mathrm{cap}} K\le-\frac{\log4}{n}+\sum_i f_n(t_i)
                           \le-\frac{\log4}{n}+f_n(L).
```
For the second inequality, $`f_n(0)=0`$ and $`f_n`$ is convex. Writing $`v=\mathop{\mathrm{arcosh}}(e^{nt/2})`$ gives $`f_n'(t)=\tanh(v/n)/\tanh v`$. The logarithmic derivative of that ratio in $`v`$ is nonnegative by $`\sinh(2v)\ge n\sinh(2v/n)`$. An increasing derivative gives superadditivity on the positive half-line. One extended ray with all other radii one attains the resulting bound for every $`L\ge0`$. [Renggli, *An inequality for logarithmic capacities*](https://msp.org/pjm/1961/11-1/pjm-v11-n1-s.pdf#page=315). [Disk and slit calculation](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md).

## The arc-maxima problem

The conformal correspondence in Section 2 of the cited paper assigns to $`n`$ cyclically ordered circle points $`z_k`$ with equal weights a capacity-one star. The radii are $`r_j=\max_{\mathrm{arc}\,j}\prod_k |z-z_k|^{2/n}`$. Its rays belong to a rotated regular $`n`$-grid. Indeed the exterior map has $`n`$th power
```math
        \prod_k (z-z_k)(z^{-1}-\overline{z_k}).
```
On the circle this product is nonnegative real, so the map takes all boundary values on the regular rays. It traverses a given radial slit along its two sides on a single arc between successive prevertices, as in that correspondence. Repeated points follow by continuity of the arc maxima, or by allowing missing rays. The objective of Question 2 for these points is $`\exp(L/2)`$.

The preceding bound at capacity one gives
```math
 \cosh\!\left(\frac{\mathop{\mathrm{arcosh}}(e^{nL/2})}{n}\right)
       \ge 2^{1/n},\qquad
                 e^{L/2}\ge T_n(2^{1/n})^{1/n}.
```
The construction of Theorem 3 in the paper gives equality. More generally the exact minimum radial product for a star on the regular grid with capacity at least $`T\ge1`$ is
```math
                   R_n(T)=T_n(2^{1/n}\sqrt T)^{2/n}.
```
Equality for one extended ray applies with the required radius $`R_n(T)`$.

## Arbitrary angles

Fill the unit disk and apply Renggli's inequality to the separate extensions over that disk. A single extension has log capacity increment $`2\log\cosh(t/2)`$, a convex function vanishing at zero. Thus every radial tree satisfies
```math
            \mathop{\mathrm{cap}} K\le\cosh^2(L/2).
```
This lower-bounds the radial product at capacity $`T`$ by $`\exp(2\mathop{\mathrm{arcosh}}\sqrt T)`$. It is sharp as an infimum, since $`R_n(T)`$ tends to precisely this value as $`n\to\infty`$. Indeed $`v_n=\mathop{\mathrm{arcosh}}(2^{1/n}\sqrt T)`$ tends to $`\mathop{\mathrm{arcosh}}\sqrt T`$ and $`|n^{-1}\log\cosh(nv_n)-v_n|\le(\log2)/n`$. The same argument at $`T=1`$ gives the infimum one.

For arbitrary angles but exactly $`n`$ segments at capacity at least one there is also a lower bound $`L\ge2/(\sqrt n+1)`$. Fill the disk of radius $`e^{-a}`$ instead, and use $`2\log\cosh(u/2)\le u^2/4`$. This gives $`4a\le na^2+2aL+L^2`$. When $`L<2`$, choose $`a=(2-L)/n`$. The regular-grid examples give $`L=O(n^{-1/2})`$, so the exponent for arbitrary angles is sharp. Fixed-degree Question 2 uses the regular directions coming from equal weights. The optimizing arbitrary angles at fixed $`n`$ remain undetermined here.

Dimitrov's arithmetic construction gives capacity at least one for the radial segments to the squared and fourth powers of conjugates when squaring preserves degree. Its finite star may have unrestricted directions. The analytic infimum above explains why that single capacity threshold permits logarithmic measures tending to zero. [Dimitrov's capacity criterion](https://arxiv.org/abs/1912.12545).

## Pooling the lengths when the angles can vary

For fixed $`n`$ and prescribed total $`L`$, the maximum capacity over **all directions** is attained with all but one of the radii equal to one. The directions of that configuration are still to be optimized. The same reduction holds for a relaxed version of the coupled power construction. Take inverse pairs $`z_i,z_i^{-1}`$ with $`|z_i|=e^{t_i}\ge1`$, allow each phase to vary independently, and draw all segments to $`z_i^{a}`$ for $`a`$ in a fixed nonempty finite set of nonzero signed integers. For example $`a\in\{-4,-2,2,4\}`$ includes both Dimitrov powers and both members of each reciprocal pair. At fixed $`\sum t_i=L>0`$, the maximum over this family is attained with only one $`t_i`$ positive. The inverse pairs and the common powers remain coupled throughout. Independent phases need not give a set closed under complex conjugation.

To prove both assertions, let $`H(t)`$ be the maximal log capacity over phases at the vector $`t`$. The ordinary unrestricted star uses only exponent one. Its short radii can first be increased to one, preserving the positive log sum. We show that $`H`$ is convex. At Fekete order $`b\ge2`$ choose $`b`$ points on the segments. Each is of the form $`u_\ell z_{i(\ell)}^{a(\ell)}`$ with $`0\le u_\ell\le1`$. For two radius vectors $`s,t`$ put
```math
     z_i(w)=\exp\big((1-w)s_i+w t_i+i\theta_i\big).
```
The product of all pair differences is holomorphic and bounded on $`0\le\mathop{\mathrm{Re}}w\le1`$. On each boundary line the actual radii equal the corresponding prescribed radii, with phases allowed to vary. The three-lines theorem bounds its absolute value inside by the geometric interpolation between the two boundary maxima. Taking the supremum over all point choices and phases and raising to $`2/(b(b-1))`$ proves log convexity of the maximal finite transfinite diameter.

These finite diameters decrease to capacity. The maxima commute with this limit since the phase torus is compact and each finite diameter is continuous in the phases. In detail, take a convergent subsequence of maximizing phases of increasing orders. For every fixed lower order, its finite diameter at the limiting phases bounds the limit of the maxima from above. Sending the lower order to infinity proves the assertion as well as attainment. Passing to the limit gives convexity of $`H`$. Its maximum on the simplex $`\sum t_i=L`$, $`t_i\ge0`$, occurs at a vertex. The analytic reduction to a single nonunit pair uses optimization over angles. Arithmetic integrality and conjugation constraints still apply to Lehmer's problem. [A test using initial Newton sums](how-many-initial-newton-sums-can-hide-a-salem-pair.md).

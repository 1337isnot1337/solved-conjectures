# The first trace hull of a primitive reciprocal unit in every signature

Let $`\alpha`$ be a reciprocal algebraic unit of degree $`2n`$, put $`E=\mathbb Q(\alpha)`$, $`t=\alpha+\alpha^{-1}`$ and $`F=\mathbb Q(t)`$. Assume $`\alpha`$ is reduced, meaning that distinct conjugates have nontorsion quotients. Call it primitive on its line if its image modulo torsion is primitive in the rank-one saturation of its powers in the group of relative norm-one units of $`E/F`$. Write $`\sigma`$ for the vector of all $`n`$ trace-field embeddings into $`\mathbb C`$. For $`k\ge1`$ let $`P_k`$ be the convex hull of all coordinate permutations of $`\sigma(\alpha^k+\alpha^{-k})`$ in $`\mathbb C^n`$, taking ordinary real convex combinations. Thus the real and imaginary coordinates of a point use the same convex weights. The lattice being counted is the native image of $`\mathcal O_F`$ in its real Minkowski subspace.

Fix a ceiling $`M(\alpha)\le V`$. For sufficiently large $`n`$, the **complete first-hull count** of any such primitive unit is
```math
 P_1\cap\sigma(\mathcal O_F)=
 \begin{cases}
 \{\sigma(t)\},&\mathrm{Tr}_{F/\mathbb Q}(t)\ne0,
 \\ \{\sigma(t),0\},&\mathrm{Tr}_{F/\mathbb Q}(t)=0.
 \end{cases}
```
This applies to all archimedean signatures of $`F`$. More generally, fix $`\varepsilon>0`$ and put $`L=\log(3n)`$. At every power with $`M(\alpha)^k\le n/L^{78+\varepsilon}`$, the only possible torsion trace in $`P_k`$ is zero. It occurs exactly when the native trace is zero. All other competitors come from strictly earlier primitive exponents with a norm-one root-of-unity twist. This gives a finite list for the ordinary count and a first-occurrence criterion below.

## Torsion traces in every signature

Write $`H=\log M(\alpha)`$. Every proper subfield of $`F`$ has degree $`O_V(L^{26})`$. To see this, use two inverse pairs over the same restricted embedding and the explicit two-height inequality. Their conjugates are independent because equality of positive heights forces any dependence to be equality up to inversion and torsion, excluded for different inverse pairs by reducedness. The proof also shows $`F`$ has no nonidentity automorphism for all sufficiently large $`n`$. Such an automorphism would give distinct trace conjugates in $`F`$ itself, hence two independent conjugates of $`\alpha`$ in joint degree at most $`4n`$. Their common height is $`H/(2n)`$, contradicting the two-height inequality. In particular $`F`$ is not an abelian extension of $`\mathbb Q`$. [Proper-subfield argument and the exponent 26](the-solid-angle-and-volume-of-a-salem-trace-permutohedron.md#the-combined-contribution-of-all-proper-subfields). [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

Suppose $`y=\zeta+\zeta^{-1}`$ is in $`F`$, where $`\zeta`$ has order $`q>2`$. Its field is real abelian of degree $`\varphi(q)/2`$, so $`\varphi(q)\ll_V L^{26}`$. Consequently $`q\le L^{26+o(1)}`$. Indeed $`q/\varphi(q)\le2^{\omega(q)}=q^{o(1)}`$, since a product of $`j`$ distinct primes is at least $`j!`$. The estimate is uniform over all the torsion traces in this field.

The real parts of the native trace values approximate the arcsine distribution for testing every real one-Lipschitz function, with error
```math
 O\left(\frac{L}{\sqrt n}+\frac{M(\alpha)^k}{n}\right).
```
Here and in the rest of the argument $`kH\le\log n`$. To prove the estimate, take the $`2n`$ distinct roots of the minimal polynomial of $`\alpha^k`$, reflect the exterior roots into the unit disk, and write $`w_i`$ for the resulting points. With $`a=1-1/(2n)`$, the [discriminant energy inequality](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#reflected-roots-and-the-trace-upper-bound) gives
```math
 \sum_{j\ge1}\frac{a^j}{j}\left|\frac1{2n}\sum_i w_i^j\right|^2
        \ll \frac{L+kH}{n}.
```
The difference between a reflected $`j`$th moment and its angular moment has modulus at most $`jkH/n`$, using $`1-e^{-v}\le v`$ and the sum of the absolute log radii. Apply Cauchy–Schwarz up to $`J=\lfloor\sqrt n\rfloor`$ to the energy, then use the Erdős–Turán discrepancy inequality with the same cutoff. This gives angular interval discrepancy $`O(L/\sqrt n)`$. Pushing forward by twice the cosine and integrating distribution functions bounds every one-Lipschitz test on $`[-2,2]`$ with that error. On an inverse pair write $`u_i`$ for the absolute log radius of the original root. The actual real part differs from twice the cosine of the powered argument by at most $`2(\cosh(ku_i)-1)`$. These differences sum over pairs to at most $`2(\cosh(kH)-1)\le M(\alpha)^k`$ by superadditivity, which proves the assertion. [Erdős–Turán discrepancy inequality, Theorem 4.2](https://brandonhanson.github.io/Fourier_minicourse.pdf#page=41).

Membership in $`P_k`$ implies convex domination of the real parts. For every $`q\ge3`$ other than four, the distribution of the real conjugates of $`\zeta+\zeta^{-1}`$ exceeds arcsine measure on some one-Lipschitz convex hinge by at least $`c/q^3`$ for an absolute $`c>0`$. For even $`q>4`$ use the upper atom $`2\cos(2\pi/q)`$ and for odd $`q\ge3`$ the lower atom $`-2\cos(\pi/q)`$. Integrating the hinge from twice the corresponding angle gives the bound from $`\cos\theta(\theta-\sin\theta)`$. [Endpoint test with constants](which-cyclotomic-traces-can-lie-in-a-salem-permutohedron.md#the-endpoint-test). In the stated window the native error is $`o(q^{-3})`$ uniformly, so such a torsion trace is impossible. The native mean tends to zero, excluding orders one and two with means $`2`$ and $`-2`$. Order four gives zero, which is the barycenter exactly at trace zero.

## The finite list and the first occurrence of a trace

Let $`U`$ be the saturation of $`\langle\alpha\rangle`$ in the relative norm-one units. It is a finitely generated abelian group of rank one because it spans just the line of $`\alpha`$ after tensoring with $`\mathbb Q`$. Write $`U=\mu^-\langle\eta\rangle`$, where $`\mu^-`$ consists of its roots of unity and $`\alpha=\xi\eta^a`$ for some $`a\ge1`$ and $`\xi\in\mu^-`$. Each $`\omega\in\mu^-`$ has $`\omega+\omega^{-1}\in F`$. Applying the torsion-order bound to a generator of the cyclic group gives $`|\mu^-|\le L^{26+o(1)}`$.

For any integral $`y`$ in the hull, let $`\beta+\beta^{-1}=y`$. The function $`z\mapsto(|z-2|+|z+2|)/4`$ is convex and at each trace equals the hyperbolic cosine of the absolute log radius of its reciprocal lift. A common doubly stochastic mixing bounds the mean hyperbolic cosine for $`y`$ by that for the native input. Since $`\beta`$ is an algebraic unit, Jensen's inequality and $`\cosh v\ge1+v^2/2`$ give
```math
 2h(\beta)\le \sqrt{\frac{2(\cosh(kH)-1)}{n}} .
```
Indeed $`2h(\beta)`$ is the mean absolute log radius, also when the lift splits over $`F`$. If $`\beta`$ were independent of $`\alpha`$, their joint degree at most $`4n`$ and Pontreau's theorem would give $`h(\beta)\gg 1/(H L^{26})`$, impossible in the given window. If dependent and nontorsion, clearing roots of unity gives $`\beta^v=\alpha^u`$ with $`uv\ne0`$. Every nonzero power of $`\alpha`$ generates $`E`$ by reducedness. It follows that $`E\subseteq F(\beta)`$, and the degree bound over $`F`$ gives equality. The involution of $`E/F`$ takes $`\beta`$ to its distinct reciprocal since $`y\in F`$. Hence $`\beta\in U`$.

Write $`\beta=\omega\eta^l`$, taking $`l>0`$ after inversion. Put $`u_* = \max_\sigma |\log|\sigma\eta||>0`$. All native input coordinates lie in the closed ellipse with foci $`\pm2`$ and major axis length $`4\cosh(ak u_*)`$. By convexity the same holds for every output coordinate, giving $`l\le ak`$. At equality at least one coordinate of $`y`$ lies on the boundary of the ellipse. This ellipse is strictly convex, so its averaging row can use only that same native value. Thus $`y`$ is a conjugate of the native trace in $`F`$. The trace generates $`F`$ by reducedness and $`F`$ has trivial automorphism group, hence $`y`$ is the native trace. [All-signature ellipse bounds and the common permutation hull](the-real-and-imaginary-order-polytopes-of-complex-reciprocal-traces.md).

The remaining possible nonzero points are therefore the traces of $`\omega\eta^l`$ with $`1\le l<ak`$ and $`\omega\in\mu^-`$. Retain just those with the same field trace as the native input. For the exact count, test whether a doubly stochastic matrix takes the source to the proposed output simultaneously on real and imaginary parts. This is a finite system of real linear inequalities with algebraic coefficients. It follows immediately that whenever the native field trace has never occurred at any strictly smaller positive primitive exponent, even allowing all these twists, the complete count is one at nonzero trace and two at zero trace. At $`a=k=1`$ the smaller-exponent list is empty, which proves the first-hull theorem.

There is a larger polytope with the same exact first-hull count. Write $`X=\sigma(\alpha^k+\alpha^{-k})`$ and let $`K`$ be the planar convex hull of its $`n`$ complex values. For a vector $`Y=\sigma(y)`$ impose just
```math
 \mathop{\mathrm{Re}} Y\ \preceq\ \mathop{\mathrm{Re}} X,\qquad
 \sum_i|\mathop{\mathrm{Im}}Y_i|\le\sum_i|\mathop{\mathrm{Im}}X_i|,\qquad
 Y_i\in K\quad(1\le i\le n),
```
where the first condition is ordinary real majorization, including equality of sums. Every common doubly stochastic mixing satisfies these conditions. The first condition alone gives the torsion exclusions above. For the two nonnegative convex functions $`v\mapsto(|v|-2)_+`$ and $`v\mapsto |v|`$, the first two conditions give
```math
 \frac1n\sum_i\mathop{\mathrm{dist}}(Y_i,[-2,2])
 \le\frac1n\sum_i\big((|\mathop{\mathrm{Re}}X_i|-2)_+ + |\mathop{\mathrm{Im}}X_i|\big)
 \le\frac{2(M(\alpha)^k-1)}{n}.
```
The last bound uses $`2(\cosh(ku_i)-1)`$ and $`2\sinh(ku_i)`$ on each inverse pair and superadditivity. For a reciprocal lift of any $`z`$ with absolute log radius $`v`$, the ellipse identity gives $`4\cosh v=|z-2|+|z+2|\le 4+2\mathop{\mathrm{dist}}(z,[-2,2])`$. Thus $`v^2\le\mathop{\mathrm{dist}}(z,[-2,2])`$. Cauchy–Schwarz again bounds the height sufficiently to force dependence in the given window. Finally $`Y_i\in K`$ suffices for both the largest-exponent bound and its strict equality case, since $`K`$ lies in the native ellipse and meets its boundary only at native values. The same strictly earlier list therefore contains every additional nontorsion integer in this larger polytope. For a primitive unit and $`k=1`$ the list is empty, and both actual first-hull points when present lie in the larger polytope. The ordinary lattice counts coincide exactly. This larger region can be tested by sorting one real list, a single absolute-sum inequality and planar polygon membership.

The primitive hypothesis still covers a hypothetical counterexample sequence to Lehmer. The usual factor and nonreciprocal reductions and descent to a reduced unit preserve or decrease positive logarithmic measure. Choosing $`\eta`$ as above decreases it further to $`H/a`$. If $`w`$ is the order of $`\xi`$, then $`\alpha^{wm}=\eta^{awm}`$ for each $`m\ge1`$. Hence every power $`\eta^m`$ generates $`E`$, so $`\eta`$ is itself reduced. It is reciprocal since its relative norm is one, and primitive on the same line. Consequently a proof that such a sequence must have an extra first-hull integer, different from both the native point and the scalar barycenter at trace zero, would settle Lehmer. The counting theorem supplies the arithmetic classification on such a sequence. The geometric existence of that extra integer remains open. [Reciprocal reduction and torsion descent](mahler-gap-for-solvable-splitting-fields.md#descent-to-a-unit-without-torsion-quotients). [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169).

## Three exact mixed-signature counts

For a cubic with one real root $`t_0`$ and the other two roots $`a\pm ib`$, the actual permutation hull in the Minkowski slice is a trapezoid. In coordinates $`w=(y_0-a)/(t_0-a)`$ and $`h=\mathrm{Im}(y_+)/b`$, its inequalities are $`0\le w\le1`$ and $`2|h|\le1+w`$. To see this, average each coordinate permutation with its conjugate under conjugation of values and labels together. This projection fixes the native slice, and its six images generate the slice. Their distinct coordinates are $`(1,\pm1)`$ and $`(0,\pm1/2)`$.

For $`X^3-X-1`$ the integral points are $`0,t`$. For both $`X^3+X^2-1`$ and $`X^3-X^2-1`$ only $`t`$ occurs. The verifier certifies that the reciprocal sextics define primitive units and that distinct roots have nontorsion quotients. It exhausts the maximal orders using an integral power basis and bounds for the three integral trace pairings. The sign of a nonzero element at the real embedding equals the sign of its norm in a cubic of this signature. [PARI/GP verification](verify_primitive_complex_trace_hull.gp).

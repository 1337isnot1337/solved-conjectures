# Integral points in the conjugate hull of an arcsine limit

Let $`\tau`$ be an algebraic integer, let $`\tau_1,\ldots,\tau_m`$ be its distinct conjugates, and let $`L`$ be their splitting field. Embed the actual field elements in the real vector space $`L\otimes_{\mathbb Q}\mathbb R`$ and form
```math
 \mathcal P(\tau)=\mathrm{conv}_{\mathbb R}\{\tau_1,\ldots,\tau_m\}.
```
Let $`\mu_\tau`$ be their uniform law in the complex plane. Suppose its Wasserstein distance $`W_1`$ for ordinary Euclidean distance is at most $`1/400`$ from a probability measure supported on $`[-2,2]`$ with mean zero and second moment at most two. Then
```math
 \mathcal P(\tau)\cap\mathcal O_L=
 \begin{cases}
 \{\tau_1,\ldots,\tau_m\},&\mathrm{Tr}_{\mathbb Q(\tau)/\mathbb Q}\tau\ne0,
 \\ \{\tau_1,\ldots,\tau_m\}\cup\{0\},&\mathrm{Tr}_{\mathbb Q(\tau)/\mathbb Q}\tau=0.
 \end{cases}
 \tag{1}
```
In particular (1) holds eventually for every sequence of conjugate laws converging in $`W_1`$ to the arcsine law of $`2\cos\theta`$, with $`\theta`$ uniform. The conclusion is uniform in degree, coefficient denominators, field signature and Galois group. The proof uses norms of the field-point differences and of the competitor and its quadratic translate. There is no assumption on the height of an integral competitor.

For reciprocal power-reduced units of degree $`2n`$, the last section gives the explicit power window $`M(\alpha)^k\le1+n/4000`$ for all $`n\ge10^5`$, and a larger range when radial displacements are distributed over many embeddings. The polytope here has one set of convex coefficients on the *field elements*. Under every embedding the same coefficients move with those elements. The [complex permutation hull of a trace vector](the-real-and-imaginary-order-polytopes-of-complex-reciprocal-traces.md#the-common-hull-and-its-two-projections) permits a doubly stochastic mixture without this requirement of Galois consistency. Formula (1) concerns the first construction.

## A martingale coupling and a unit separation

If $`y\in L`$ lies in $`\mathcal P(\tau)`$, its convex coefficients can be chosen rational. In a rational basis of $`L`$, the equations $`\sum a_i\tau_i=y`$, $`\sum a_i=1`$ and $`a_i\ge0`$ define a nonempty rational polytope and hence have a rational solution. This is where the embedding in the full real scalar extension matters. A relation between complex numbers at one chosen place need not give an identity of rational field elements.

Choose $`I`$ with probabilities $`a_i`$ and independently choose $`g`$ uniformly in $`\mathrm{Gal}(L/\mathbb Q)`$. Set $`X=g\tau_I`$ and $`Y=gy`$. The marginals are the corresponding uniform conjugate laws and $`\mathbb E(X\mid g)=Y`$. Consequently $`\mathbb E(X\mid Y)=Y`$. For every convex function the mean at $`Y`$ is no greater than at $`X`$. If $`y`$ is integral and different from every $`\tau_i`$, each $`y-\tau_i`$ has nonzero integer norm. The arithmetic–geometric mean inequality gives the separation
```math
 \mathbb E|X-Y|
 =\sum_i a_i\mathbb E_g|g(\tau_i-y)|
 \ \ge\sum_i a_i|N_{L/\mathbb Q}(\tau_i-y)|^{1/[L:\mathbb Q]} \ \ge1 .
 \tag{2}
```

There is an exact untruncated test in any complex signature. If $`y\ne0`$ is integral and is not a conjugate, conditional expectation and its norm give
```math
 \mathbb E|X|^2=\mathbb E|Y|^2+\mathbb E|X-Y|^2\ge1+1 .
```
Thus mean squared conjugate modulus strictly below two already rules out any such point, without a reference measure. At equality, the two arithmetic–geometric mean inequalities force $`|Y|=|X-Y|=1`$ almost surely. Kronecker's theorem makes $`y`$ and each $`\tau_i-y`$ with positive coefficient roots of unity. The following truncation retains control when a few large conjugates spoil the ordinary second moment.

## Two norms force the only possible extra integer

Write $`\delta\le1/400`$ for the Wasserstein distance in the theorem and use the convex six-Lipschitz function on the complex plane
```math
 f(z)=\begin{cases}|z|^2,&|z|\le3,\\6|z|-9,&|z|\ge3.\end{cases}
```
The assumptions give $`\mathbb E f(X)\le2+6\delta`$, $`|\mathbb E X|\le\delta`$, $`\mathbb E|\Im X|\le\delta`$ and $`\mathbb E(|X|-2)_+\le\delta`$. The last two bounds also hold at $`Y`$ by convexity. Put $`B=\{\max(|X|,|Y|)>3\}`$. Then $`\Pr(B)\le2\delta`$ and
```math
 \mathbb E[|X-Y|\mathbf 1_B]\le
 4\Pr(B)+\mathbb E(|X|-2)_++\mathbb E(|Y|-2)_+\le10\delta .
```
The difference $`f(X)-f(Y)-\nabla f(Y)\cdot(X-Y)`$ is nonnegative everywhere and equals $`|X-Y|^2`$ if both moduli are at most three. The linear term has mean zero. Using (2) and Cauchy–Schwarz on the complement of $`B`$ gives
```math
 \mathbb E f(Y)\le \mathbb E f(X)-(1-10\delta)^2\le1+26\delta .
 \tag{3}
```

Suppose first $`y\ne0`$. Its norm gives $`\mathbb E\log|Y|\ge0`$. For $`t>0`$ put $`D(t)=f(t)-1-2\log t`$. On $`0<t\le3`$ one has $`D(t)\ge(t-1)^2`$ by $`t-1\ge\log t`$. For $`t\ge3`$, $`D(t)\ge2(t-1)`$ since $`4t-8-2\log t`$ is positive and increasing there. Hence
```math
 \mathbb E\big||Y|-1\big|\le \sqrt{26\delta}+13\delta .
```
Choosing the sign of $`\Re Y`$ shows that $`\min(|Y-1|,|Y+1|)\le\big||Y|-1\big|+2|\Im Y|`$. The maximum of these distances is at most $`|Y|+1`$. If $`y\ne\pm1`$, the nonzero integer norm of $`y^2-1`$ and a separate arithmetic–geometric mean bound on each distance factor give
```math
 1\le |N_{L/\mathbb Q}(y^2-1)|^{1/[L:\mathbb Q]}
 \le(\sqrt{26\delta}+15\delta)(3+\delta)<1.
 \tag{4}
```
The last bound is less than $`0.88`$ at $`\delta=1/400`$ and decreases with $`\delta`$. The remaining choices $`y=\pm1`$ contradict $`|\mathbb E Y|=|\mathbb E X|\le\delta`$. Thus every extra integer is zero. It requires mean zero by the same equality. When the trace vanishes the equal-weight average of all conjugates is indeed zero. This proves (1).

## A fixed radial window for reciprocal powers

Let $`\alpha`$ be a reciprocal power-reduced algebraic unit of degree $`2n`$, $`H=\log M(\alpha)`$, and take $`\tau=\alpha^k+\alpha^{-k}`$ for $`k\ge1`$. Put $`u_i=|\log|\alpha_i||`$ for one member of each inverse pair and
```math
 \Delta_k=\frac2n\sum_{i=1}^n(e^{ku_i}-1).
```
For $`n\ge10^5`$ the description (1) holds whenever $`\Delta_k\le1/2000`$. Since $`\sum_i u_i=H`$ and the sum of $`e^{ku_i}-1`$ is at most $`e^{kH}-1`$, this implies the stated uniform power window. With $`\max u_i\le C H/n`$ the radial condition includes $`kH\le(n/C)\log(1+1/4000)`$.

To prove it, write $`T=2\cos\theta`$ for the radial projection of each inverse-pair trace, where $`\theta`$ is the argument of $`\alpha_i^k`$. Couple $`T`$ with its actual trace $`X`$. The real displacement is at most $`2(\cosh(ku_i)-1)`$, and the imaginary part has modulus at most $`2\sinh(ku_i)`$. Therefore $`\mathbb E|X-T|\le\Delta_k`$. Let $`m_j`$ be the average of $`e^{ij\theta}`$ over the full powered roots, so that $`\mathbb E T=2\Re m_1`$ and $`\mathbb E T^2=2+2\Re m_2`$. For $`j=1,2`$, $`\alpha^{jk}`$ has degree $`b=2n`$ and Weil height $`v=jkH/(2n)\le\Delta_k/2`$. The quantitative [first angular coefficient bound, equation (3)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power) gives
```math
 |m_j|\le\sqrt{e^{1/b}\left(2v+\frac{\log(2b)+1/2}{b}\right)}+2v
 \lt 1/40 .
 \tag{5}
```
The last bound uses $`b\ge200000`$, monotonicity of $`(\log(2b)+1/2)/b`$ and $`2v\le1/2000`$.

Now $`|\mathbb E X|\le 2/40+\Delta_k`$, the mean imaginary part in absolute value and the mean excess past radius two are at most $`\Delta_k`$, and $`\mathbb E f(X)\le2+2/40+6\Delta_k`$. Apply the same martingale estimate with these bounds. Equation (3) becomes $`\mathbb E f(Y)\le1+a`$ where $`a=2/40+26\Delta_k\le0.063`$. For $`y\ne0,\pm1`$ the upper bound for its final norm in (4) becomes
```math
 (\sqrt a+a/2+2\Delta_k)(3+\Delta_k)\lt0.86.
```
The mean again excludes $`\pm1`$, and equal weights supply zero exactly when the trace is zero. The theorem gives a lattice-point classification at a macroscopic range of powers. It does not give an absolute lower bound on $`H`$.

## Balanced transports and denominators of algebraic weights

Fix $`V>0`$ and $`kH\le V`$ in the power-reduced reciprocal setting above. Let $`X`$ be uniform on the $`n`$ input trace conjugates, and $`Y`$ uniform on the conjugates of an arbitrary **nonzero algebraic integer** $`y`$, of any degree. Suppose they admit a coupling with $`\mathbb E(X\mid Y)=Y`$. With $`\ell_n=\log(12n)`$, every such coupling satisfies
```math
 \mathbb E|X-Y|^2=\mathbb E|X|^2-\mathbb E|Y|^2
 \ll_V n^{-1/3}\ell_n^2.
 \tag{6}
```
This also gives a lower bound on the *weights* of any arithmetic realization. In a finite normal field $`K/\mathbb Q`$ containing the source conjugates $`t_i`$ and the weights, suppose
```math
 y=\sum_i\omega_i t_i,\qquad \sum_i\omega_i=1,\qquad
 g\omega_i\ge0\quad(g\in\mathrm{Gal}(K/\mathbb Q)).
```
Choose $`g`$ uniformly and then choose label $`i`$ with probability $`g\omega_i`$. Require that $`X=g t_i`$ be uniform on the source conjugates; this column-balance requirement is additional to the row sum. Now $`Y=gy`$ is uniform on its conjugates and $`\mathbb E(X\mid g)=Y`$. Suppose $`y`$ differs from every source receiving nonzero weight, and let $`s`$ be the number of such sources. Every positive integer $`Q`$ for which all $`Q\omega_i`$ are integral satisfies
```math
 Q\gg_V \frac{s\,n^{1/3}}{\ell_n^2}.
 \tag{7}
```
The estimate does not depend on $`[K:\mathbb Q]`$. If $`y`$ is a source conjugate then the two marginal second moments agree, so balance forces each positive weight to select precisely the matching source. The exclusion of zero in (6) is necessary, since the barycenter is zero at trace zero and then the transport variance tends to two.

To prove (6), for $`z=w+w^{-1}`$ with $`w=e^{u+i\theta}`$ use $`|z|^2=4\cos^2\theta+4\sinh^2 u`$. At the input the mean of the last term is $`O_V(1/n)`$, since $`\sum_i(ku_i)^2\le V^2`$. The first angular coefficient estimate (5) applied to $`\alpha^{2k}`$ bounds the input second phase moment by $`O_V(\sqrt{\ell_n/n})`$. Hence $`\mathbb E|X|^2=2+O_V(\sqrt{\ell_n/n})`$.

Let $`\beta+\beta^{-1}=y`$. If $`\beta`$ is nontorsion it is a unit. The [endpoint estimate for the repeated hull, equation (3)](the-degree-cost-of-an-independent-point-in-a-repeated-complex-trace-hull.md#how-much-green-function-can-a-convex-average-gain) gives $`h(\beta^2)=\mathbb E G(Y)\ll_V n^{-2/3}`$. Indeed its proof only uses the two marginals and conditional Jensen; equivalently one can repeat both finite lists to a common size and split the coupling into a doubly stochastic matrix. Put $`b=[\mathbb Q(\beta^2):\mathbb Q]`$. Voutier gives $`b h(\beta^2)\gg\log^{-3}(3b)`$ for nontorsion units. For $`b\le n`$ we get $`b\gg_V n^{2/3}/\ell_n^3`$, and for $`b>n`$ this lower bound also holds. Thus $`\log(2b)/b\ll_V n^{-2/3}\ell_n^4`$ by monotonicity in $`b`$. The first angular coefficient bound at $`\beta^2`$ now gives
```math
 \mathbb E|Y|^2\ge 2+2\Re\mathbb E e^{2i\arg\beta}
 \ge2-O_V(n^{-1/3}\ell_n^2),
```
where the phase average is taken over the conjugates of $`\beta`$; either inverse lift gives the same real part. [Voutier's height bound](https://doi.org/10.4064/aa-74-1-81-95).

If $`\beta`$ is a root of unity of order $`q`$, the orders one and two are excluded for large $`n`$ by the input mean tending to zero, and order four gives the excluded output zero. For even $`q>4`$ use the positive-part test $`(t-2\cos(2\theta))_+`$ on the real part with $`\theta=2\pi/q`$. For odd $`q\ge3`$ reflect the real part and use $`\theta=\pi/q`$. The [cyclotomic endpoint inequality](which-cyclotomic-traces-can-lie-in-a-salem-permutohedron.md#the-endpoint-test) gives a mean exceeding the arcsine mean by at least $`c/q^3`$ on the cyclotomic output. Its value on $`[-2,2]`$ ranges over an interval of length $`O(q^{-2})`$. Applied to twice the cosine its total variation on the circle is also $`O(q^{-2})`$, so the angular discrepancy of the powered input costs $`O_V(\ell_n/(q^2\sqrt n))`$. Moving the input real part from twice the cosine to $`\Re X`$ costs $`O_V(1/n)`$ by $`\sum_i(\cosh(ku_i)-1)=O_V(1)`$. Conditional Jensen then implies
```math
 c/q^3 \ll_V \ell_n/(q^2\sqrt n)+1/n,\qquad q\gg_V n^{1/3}.
```
The cyclotomic second phase moment is the Ramanujan sum $`c_q(2)/\varphi(q)`$, with $`|c_q(2)|\le2`$. If $`p_j`$ denotes the $`j`$th distinct prime factor of $`q`$ in increasing order, $`p_j\ge j+1`$ gives $`q/\varphi(q)\le\omega(q)+1\le1+\log_2 q`$. Thus $`\mathbb E|Y|^2\ge2-O_V(n^{-1/3}\ell_n)`$. Subtracting the output second-moment lower bound in either case proves (6) by conditional expectation.

Finally put $`D=[K:\mathbb Q]`$. For each supported index, the uniform conjugates of its nonzero weight are positive. Applying arithmetic–geometric mean **to the squared-distance transport cost** gives
```math
 \mathbb E|X-Y|^2
 \ge\sum_{i:\omega_i\ne0}|N_{K/\mathbb Q}\omega_i|^{1/D}
                         |N_{K/\mathbb Q}(y-t_i)|^{2/D}
 \ge s/Q .
```
The difference norms are nonzero integers, and integrality of $`Q\omega_i`$ bounds every weight norm from below by $`Q^{-D}`$. Combining with (6) proves (7). More generally the common denominator ideal $`\mathfrak a=\{a\in\mathcal O_K:a\omega_i\in\mathcal O_K\text{ for all }i\}`$ satisfies the same bound on $`(N\mathfrak a)^{1/D}`$, since each supported $`(\omega_i)\mathfrak a`$ is an integral ideal. These are weight-denominator bounds for an integral output.

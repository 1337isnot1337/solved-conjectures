# Sharp extension bounds for products of Euclidean nets

OpenAI Codex developed this proof for Cinna Davis. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3040.

Let $`m,k`$ be positive integers. Consider Cartesian products $`A=\prod_{i=1}^m A_i`$ with Euclidean distance, where $`A_i`$ is a net in a closed convex set $`K_i\subseteq\mathbb R^{n_i}`$ and $`1\le n_i\le k`$. Here a net is a nonempty subset that is $`r_i`$-separated and covers $`K_i`$ to distance $`r_i`$, for some $`r_i>0`$. The scales $`r_i`$ can be different. Put $`d=\sum_i n_i`$.

Write $`e(A)`$ for the least loss, taking the infimum, in extending arbitrary 1-Lipschitz maps from $`A`$ into arbitrary Banach spaces to all of $`\mathbb R^d`$. Write $`w(A)`$ for the infimum of the Lipschitz constants of maps assigning to every point of $`\mathbb R^d`$ a probability measure on $`A`$ of finite first moment, fixing the point masses at the anchors. On measures use

```math
 W_1(\mu,\nu)=\sup_{\mathop{\mathrm{Lip}}(f)\le1}\left|\int f\,d(\mu-\nu)\right|
```

with real tests on $`A`$. Such a map of measures gives linear extension operators into any Banach space by integration, with the same bound by scalar duality.

**Theorem.** Over all the products above,

```math
 c L\ \le\ \sup_A e(A)\ \le\ \sup_A w(A)\ \le\ C L,\qquad
 L=\max\big(k^{1/4}m^{1/8},\, k^{2/9}m^{1/6}\big). \qquad (1)
```

The constants are universal. The lower bound uses identical finite nets in unit balls of dimension $`k`$. The first term governs when $`m\le k^{2/3}`$ and the second when $`m\ge k^{2/3}`$.

At the endpoints the formula gives the fourth root for a single net and the sixth root for products of one-dimensional nets. For comparison with the known results for nets and the integer grid see https://arxiv.org/pdf/2112.11523v5#page=141. The question at https://arxiv.org/pdf/2112.11523v5#page=11 asks about **arbitrary** subsets. The present result is partial for that question. It sharpens the upper bound of order $`k^{1/4}m^{1/6}`$ obtained when the center and width are smoothed at the same scale in https://github.com/1337isnot1337/solved-conjectures/blob/dcf4d588b0634929b4e9d86b719c8e6da32b4027/research/naor-euclidean-extension/WIDTH-PRODUCTS.md.

## 1. A lower bound using a ball and short segments

Let $`0\lt r\le1/4`$ and $`0\lt p\le1/4`$. Choose a maximal $`r`$-separated subset $`N`$ of the closed unit ball in $`\mathbb R^k`$. It is finite and is an $`r`$-net by maximality. Put $`A=N^m`$. For each unit vector $`\theta`$ choose a nearest $`b(\theta)\in N`$ with ties broken by a fixed ordering. Then

```math
 |b(\theta)-\theta|\le r,\qquad \langle\theta,b(\theta)\rangle\ge1-r.
```

Use the Banach space of signed measures on $`A`$ of total mass zero, with norm given by the same Lipschitz supremum as for $`W_1`$. Fix $`a_0\in A`$. The assignment $`a\mapsto\delta_a-\delta_{a_0}`$ is isometric by testing distance functions. Suppose it has an extension with Lipschitz constant $`K`$. Write $`\mu_x`$ for its value plus $`\delta_{a_0}`$. These measures have mass one and may be signed. Put

```math
 F_i(x)=\int a_i\,d\mu_x(a)\in\mathbb R^k .
```

Each $`F_i`$ is $`K`$-Lipschitz by testing against unit vectors.

### Two trace estimates

The square root of a signed sum will let us combine many directions before applying the Lipschitz bound. Write $`H(t)=\mathop{\mathrm{sgn}}(t)\sqrt{|t|}`$, with $`H(0)=0`$. For a set $`I`$ of $`q\ge1`$ indices let $`\xi_i`$ be independent fair signs. For any fixed signs $`\sigma_i`$,

```math
 \mathbb E_\xi\,\xi_i H\left(\sum_{j\in I}\xi_j\sigma_j\right)
 =c_q\sigma_i,\qquad
 c_q=q^{-1}\mathbb E_\xi\left|\sum_{j\in I}\xi_j\right|^{3/2}
 \ge c q^{-1/4}. \qquad (2)
```

The equality follows by sign symmetry and summing over $`i`$ after multiplying by $`\sigma_i`$. The sum of $`q`$ fair signs has second moment $`q`$ and fourth moment at most $`3q^2`$, so its magnitude reaches $`\sqrt{q/2}`$ with probability at least $`1/12`$ by Cauchy–Schwarz. This proves the bound.

For the first estimate, hold the inputs outside $`I`$ fixed and differentiate in the $`q`$ blocks indexed by $`I`$. Almost everywhere on that slice,

```math
 \left|\sum_{i\in I} \mathop{\mathrm{div}}_{x_i} F_i(x)\right|
 \le C K\sqrt k\,q^{3/4}/r . \qquad (3)
```

Indeed choose independent uniform unit vectors $`v_i\in\mathbb R^k`$, independent of the $`\xi_i`$. For each $`a\in A`$ take auxiliary random signs $`\sigma_i`$ of means $`|a_i|\mathop{\mathrm{sgn}}\langle v_i,a_i\rangle`$, using independent uniform thresholds. Average over these signs to form the scalar test

```math
 \Psi_{\xi,v}(a)=\mathbb E_\sigma H\left(\sum_{i\in I}\xi_i\sigma_i\right).
```

Couple two evaluations by the same thresholds. Changing $`j`$ blocks changes at most $`j`$ signs, and $`|H(s)-H(t)|^2\le2|s-t|`$. Thus the change in the test is at most $`2\sqrt j`$, and the input distance is at least $`r\sqrt j`$. The Lipschitz constant is at most $`2/r`$. By (2) and rotational invariance,

```math
 \mathbb E_{\xi,v}\,\xi_i v_i\Psi_{\xi,v}(a)
 =c_q \alpha_k a_i,\qquad
 \alpha_k=\mathbb E|v_{i,1}|\ge c/\sqrt k .
```

For the last estimate one can normalize a standard Gaussian vector and use independence of its length and direction, since its mean length is at most $`\sqrt k`$.

Integrate this identity against $`\mu_x`$ and differentiate on the slice. A common full-measure set suffices since the finite vector of masses is Lipschitz, so all derivatives in this linear calculation can be taken on that set. The scalar integral of the test has gradient norm at most $`2K/r`$. Pairing its gradient with $`(\xi_i v_i)_{i\in I}`$ and averaging bounds the absolute trace multiplied by $`c_q\alpha_k`$ by $`2K\sqrt q/r`$. This proves (3).

For the second estimate, take fixed unit vectors $`\theta_i`$ and let the selected blocks travel along short segments

```math
 x_i(t_i)=\theta_i+t_i(b(\theta_i)-\theta_i),\qquad 0\le t_i\le1,\quad i\in I,
```

with the other blocks fixed. Write $`x(t)`$ for the resulting point. Then almost everywhere on the parameter cube,

```math
 \left|\sum_{i\in I} \partial_{t_i}\langle\theta_i,F_i(x(t))\rangle\right|
 \le C K\sqrt r\,q^{3/4}. \qquad (4)
```

To prove this use signs of means $`\langle\theta_i,a_i\rangle`$ and the same test construction without $`v`$. With common thresholds, the expected number of mismatches at $`a,a'`$ is at most

```math
 \tfrac12\sum_{i\in I}|a_i-a'_i|\le |a-a'|^2/(2r)
```

by separation. The square-root inequality and Jensen now give a Lipschitz constant at most $`\sqrt{2/r}`$ for the test. The parametrization has Lipschitz constant at most $`r`$ in the Euclidean metric on the cube. Apply (2) to the scalar integral and pair its gradient in $`t`$ with $`(\xi_i)_{i\in I}`$. This gives (4). The separate Lipschitz bounds for the $`F_i`$ also give the upper bound $`Krq`$ in (4).

### From the traces to the lower bound

Draw the blocks $`X_i`$ independently by the following mixture. Draw independent uniform unit vectors $`\theta_i`$ also, using them for the last two choices.

* With probability $`p`$ use a uniform point of the unit ball, independently of $`\theta_i`$.
* With probability $`p`$ use the segment above with parameter uniform on $`[0,1]`$.
* With probability $`\beta=1-2p`$ use $`b(\theta_i)`$.

Call the respective sets of indices $`I,J,B`$. Write $`X^{i,y}`$ for $`X`$ with its $`i`$th block replaced by $`y`$. Set

```math
 D=\sum_i\mathbb E\langle \theta_i,F_i(X^{i,b(\theta_i)})\rangle .
```

Then $`\beta D=\mathbb E\sum_{i\in B}\langle\theta_i,F_i(X)\rangle`$ by conditioning on the other blocks. For a nearest anchor $`a`$ to $`X`$, all endpoint coordinates agree with $`X`$. Also $`\mathbb E|X-a|^2\le 2mpr^2`$, since both continuous choices lie in the ball. The test $`z\mapsto\sum_{i\in B}\langle\theta_i,z_i\rangle`$ has Lipschitz constant at most $`\sqrt m`$. It follows that

```math
 \beta D\ge \beta m(1-r)-C K m r\sqrt p . \qquad (5)
```

On the other hand, split each term in $`D`$ at $`X^{i,\theta_i}`$. The spherical average at that point is the ball average of $`\mathop{\mathrm{div}}_{x_i} F_i`$ divided by $`k`$, by the divergence theorem and the ratio of surface area to volume. For $`k=1`$ this is the fundamental theorem on an interval. The remaining difference is the integral of the segment derivative. All identities apply to Lipschitz functions, for example by integrating first in one coordinate along chords and using Fubini for the divergence theorem. Thus

```math
 D=\mathbb E\left[\frac1{kp}\sum_{i\in I}\mathop{\mathrm{div}}_{x_i} F_i(X)
 +\frac1p\sum_{i\in J}\partial_{t_i}\langle\theta_i,F_i(X)\rangle\right].
```

For each sum condition on the index sets and the draws outside its continuous parameters, keeping all the directions fixed for the segment sum. The remaining variables have densities on the respective slices, so (3) and (4) apply with empty sums interpreted as zero. Using $`\mathbb E|I|=\mathbb E|J|=mp`$ and concavity, we obtain from (5)

```math
 1\le C K\left(r\sqrt p+
 \frac{1}{r\sqrt k (mp)^{1/4}}
 +\min\left(r,\frac{\sqrt r}{(mp)^{1/4}}\right)\right). \qquad (6)
```

If $`m\le k^{2/3}`$ take $`p=1/4`$ and $`r=1/(4 k^{1/4}m^{1/8})`$. The first choice in the minimum suffices. If $`m\ge k^{2/3}`$ take

```math
 r=1/(4 k^{1/3}),\qquad p=k^{2/9}/(4m^{1/3}).
```

With the second choice in the minimum all three terms are at most a constant times $`k^{-2/9}m^{-1/6}`$. This proves the lower bound in (1).

## 2. An upper bound with two smoothing scales

Set

```math
 B=\min(k^{1/3},k^{1/4}m^{1/8}),\qquad P=\sqrt k/B .
```

We will use

```math
 1\le B\le L,\qquad B^2\sqrt m\le L^3,\qquad
 P\sqrt{mk}=L^3. \qquad (7)
```

These follow by considering $`m\le k^{2/3}`$ and $`m\ge k^{2/3}`$ separately. The main point is that there are at most $`mk`$ center coordinates but only $`m`$ width parameters. We can smooth the widths on a larger scale, even after accounting for their larger effect on the output.

### Rounding one block

Suppress the block index and write $`n,r`$ for its dimension and separation. Write $`Q`$ for projection to its closed convex set, and $`q`$ for a nearest-anchor map there. The projection is nonexpansive. The net is countable and locally finite, so a fixed enumeration to break ties gives a Borel map with $`|q(y)-y|\le r`$ on the convex set. Put

```math
 \ell=r/\sqrt n,\qquad
 J=\lceil\min(B,\sqrt n)\rceil,\qquad h=J\ell .
```

Then $`J\le2B`$, $`h\le 2r`$, $`h\sqrt n\le 2Br`$ and $`r^2/h\le Pr`$. Let $`\alpha(t)`$ be zero up to $`r/4`$, one from $`3r/4`$ onward, and linear between. For an independent standard Gaussian vector $`G`$ in this block and a uniform $`U`$ on $`[0,1)`$ set

```math
 R(z,t)=q\big(Q(z+\ell N(t)G)\big),\qquad
 N(t)=\lfloor J\alpha(t)+U\rfloor .
```

The following coupling bounds use the same rounding as in the earlier width estimate, with a different choice of $`J`$. At maximal width $`N=J`$, moving the center from $`z`$ to $`z'`$ a distance $`a`$ gives a coupling satisfying

```math
 \mathbb E|R(z,t)-R(z',t)|^2\le C(a^2+Pr a). \qquad (8)
```

Indeed match the orthogonal Gaussian coordinates identically. For $`0\lt a\le h`$ match the one-dimensional shifted Gaussian laws on their common mass and couple the remainders arbitrarily. The mismatch probability is at most $`Ca/h`$ and the input squared distance in expectation is at most $`Cah`$. For the density $`p_h`$ of the centered Gaussian of width $`h`$, both assertions follow from

```math
 \int(1+v^2/h^2)|p_h(v)-p_h(v-a)|\,dv\le C a/h
```

by integrating its derivative along the shift, bounding both unmatched second moments about the same origin. On mismatches projection and rounding increase the input distance by at most $`2r`$. For $`a>h`$ translate the same sample and use $`r^2\le Pr a`$. This proves (8), with identical coupling for zero distance.

For a fixed center use common $`U,G`$. Put $`b=|t-t'|`$ and $`v=J|\alpha(t)-\alpha(t')|\le 4B b/r`$. The absolute difference of the two integer widths is one of the bracketing integers of $`v`$, with mean $`v`$ and second moment at most $`v^2+v`$. It is nonzero with probability at most $`v`$. Since $`n\ell^2=r^2`$, the same projection and rounding bound gives

```math
 \mathbb E |R(z,t)-R(z,t')|^2\le C(B^2 b^2+B r b). \qquad (9)
```

### Preparing the centers and widths

In each block choose a smooth map $`b_i(x_i)`$ equal to the anchor $`a_i`$ in its ball of radius $`r_i/8`$ and equal to $`x_i`$ outside all balls of radius $`r_i/4`$. In the intervening annulus use $`a_i+\chi(|x_i-a_i|/r_i)(x_i-a_i)`$ with a fixed smooth cutoff between zero and one. Take a smooth scalar $`\tau_i(x_i)`$ equal to zero inside the balls of radius $`r_i/32`$ and to $`r_i`$ outside those of radius $`r_i/16`$, interpolating by a scaled cutoff. The balls of radius $`r_i/4`$ are disjoint within each block. These maps have derivatives bounded by universal constants.

For $`u>0`$ consider two scales

```math
 s=Lu/\sqrt{mk},\qquad t=Lu/(B\sqrt m). \qquad (10)
```

If $`t\ge r_i/8`$ freeze the width at its maximum $`N_i=J_i`$ regardless of its argument and set $`\tau_i`$ constant. In all other blocks keep both maps unchanged. Write $`c_u(x)=(b_i(x_i),\tau_i(x_i))_{i=1}^m`$, and let $`\delta_i`$ be the distance of $`x_i`$ to $`A_i`$ and $`\delta=(\sum_i\delta_i^2)^{1/2}`$.

For a real 1-Lipschitz test $`f`$ on $`A`$ define $`g(z,y)`$ as its expectation after independent rounding at centers $`z_i`$ and width arguments $`y_i`$. Take independent noise vectors $`Z,V`$ in dimensions $`d,m`$ with independent coordinates of density $`p(v)=\cos^2(\pi v/2)`$ on $`[-1,1]`$, zero elsewhere. Define

```math
 F_u(x)=\mathbb E\,g(c_u(x)+(sZ,tV)).
```

For any nearest anchor $`a`$ to $`x`$, we have

```math
 |F_u(x)-f(a)|\le C(B\delta+s\sqrt{mk}+Bt\sqrt m)\le C(B\delta+Lu).
 \qquad (11)
```

To see this, in each block $`|q(Q(z))-a_i|\le2|z-a_i|`$ by the nearest-point property and projection. The prepared center differs from $`a_i`$ by at most $`C\delta_i`$. The Gaussian perturbation has root mean square size at most $`2Br_i`$. In frozen blocks this is at most $`16 Bt`$. In the others it vanishes when $`\delta_i\le r_i/32`$, since then the perturbed width argument is at most $`t\lt r_i/8`$. Otherwise its root mean square size is at most $`64 B\delta_i`$. Sum the squared bounds across blocks, including the outer center perturbations, and use Cauchy–Schwarz.

### Derivatives and interpolation

Fix $`x`$. Call center blocks with $`D b_i(x_i)\ne0`$ active, and call scalar coordinates with $`D\tau_i(x_i)\ne0`$ active. A block can have only one kind of activity. Active centers have maximal width throughout the outer noise support, since the unperturbed argument in an unfrozen such block is $`r_i`$ and $`t\lt r_i/8`$. Every active block satisfies $`\delta_i\ge r_i/32`$.

When two inputs in the outer noise box differ only in active center coordinates, let $`a`$ denote their Euclidean distance. Apply (8) independently and match the other blocks identically. Since the sum of $`r_i^2`$ over active blocks is at most $`32^2\delta^2`$, Jensen and Cauchy–Schwarz give

```math
 |\Delta g|^2\le C(a^2+P\delta a).
```

When only active scalar coordinates differ, the same reasoning using (9) gives

```math
 |\Delta g|^2\le C(B^2 a^2+B\delta a).
```

We spell out the effect of smoothing either group of coordinates. Suppose the corresponding bound is $`|\Delta g|^2\le C(A_0^2 a^2+A_1 a)`$ and its scale is $`\rho`$. Condition on all other noise coordinates. In the remaining box,

```math
 |\Delta g|\le C M(a+\rho),\qquad M^2=A_0^2+A_1/\rho .
```

Consequently $`g`$ is within $`CM\rho`$ of a $`CM`$-Lipschitz scalar function on this box. Indeed take the infimum over points $`z'`$ of $`g(z')+CM|z-z'|`$, with the other coordinates held fixed. The product density scaled by $`\rho`$ has Poincaré constant at most $`\rho^2`$. In one unscaled coordinate use the second moment about the value at zero, the estimate $`|h(v)-h(0)|^2\le |v|\int_{[0,v]}|h'|^2`$ with unordered endpoints, and monotonicity of $`p`$ on each half away from zero. Integrating first over $`v`$ bounds the result by $`\int |h'|^2 p`$. The product estimate follows by successive conditioning and the variance bound by the sum of expected single-coordinate conditional variances. Thus the conditional variance of $`g`$ is at most $`CM^2\rho^2`$.

Differentiating the convolution in a unit direction $`w`$ supported on that group pairs $`g`$ with the score $`-\rho^{-1}\sum_j w_j p'(Z_j)/p(Z_j)`$, using $`V_j`$ instead of $`Z_j`$ in the scalar group. Its conditional mean is zero and conditional second moment is $`\pi^2/\rho^2`$. The derivative is bounded by $`CM`$ by Cauchy–Schwarz. Differentiation is justified by the compactly supported continuously differentiable density and local boundedness of $`g`$. The range of $`D c_u(x)`$ uses only active coordinates and its norm is bounded. Combining the two groups gives

```math
 \|D F_u(x)\|^2\le C\big(1+P\delta/s+B^2+B\delta/t\big)\le C L^2
 \qquad\text{when }\delta\le4u, \qquad (12)
```

where the last step uses (7) and (10).

Off $`A`$ choose a power of two $`u`$ with $`u\le\delta\le2u`$. Interpolate $`F_u`$ and $`F_{2u}`$ with weights $`2-\delta/u`$ and $`\delta/u-1`$. Set the value to $`f`$ on $`A`$. The bound (11) gives continuity at the data and shows that interpolation contributes at most $`CL`$ to the Lipschitz bound within each layer. For a local estimate take a ball in the complement on which the distance varies by a factor less than two. For two points in the same layer (12) applies along their chord for both scales. For adjacent layers split at a point of the chord having the common boundary distance, where the formulas agree. Thus the local Lipschitz bound is $`CL`$. It holds on compact segments away from $`A`$, and on any remaining segment one uses the first and last contacts, continuity and the Lipschitz bound of the data.

Every choice and weight is independent of the test. At each point the construction integrates against a probability measure of finite first moment by (11) and the displacement estimate proving it. Taking the supremum over tests proves the upper bound for $`w(A)`$ and completes (1).

## 3. Every product of full-space nets at a common scale

In fact, the lower order in (1) holds for **every** product of $`m`$ full-space 1-nets in $`\mathbb R^k`$, regardless of the arrangement of the points. The nets need not be copies of one another. Thus $`e(A)`$ and $`w(A)`$ both have order $`L`$ for every such product. One may rescale all factors together.

To prove this, fix $`r`$ as chosen at the end of Section 1 and dilate the 1-nets by $`r`$. Denote the resulting full-space nets by $`M_i`$ and put

```math
 N_i=M_i\cap (1+r)\mathbb B_2^k ,
```

where $`\mathbb B_2^k`$ is the closed unit ball. Each $`N_i`$ is finite, separated by $`r`$ and covers the unit ball to distance $`r`$. Use $`A'=\prod_i N_i`$ in Section 1. The nearest $`b_i(\theta)`$ can now lie outside the unit ball but is within $`r`$ of $`\theta`$. In both sign constructions divide the prescribed sign means by two, so they are in $`[-1,1]`$. This only halves the coefficient in each linear recovery identity and does not increase the mismatch bounds. For the mixture, an intermediate point on the short segment is within $`r`$ of its endpoint in $`N_i`$, and every point of the ball is within $`r`$ of $`N_i`$. The same proof of (5) therefore works. All other estimates persist up to universal constants, proving $`e(A')\ge cL`$.

Finally, let $`Q`$ be metric projection onto the unit ball. Map $`M_i`$ to $`N_i`$ by fixing each point of $`N_i`$ and otherwise choosing a nearest point of $`N_i`$ to $`Q(x)`$. In either case the output is within $`r`$ of $`Q(x)`$. Thus two distinct inputs have output distance at most $`|x-y|+2r\le3|x-y|`$. The product of these maps is a 3-Lipschitz retraction in the Euclidean distance. Every Lipschitz map on $`A'`$ can first be composed with this retraction, giving $`e(A')\le3e(\prod_i M_i)`$. This gives the claimed lower bound for the original full-space nets.

## Written checks

Two independent OpenAI Codex sessions examined the two bounds on 27 December 2026.

* The statement and Section 1 were checked at SHA256 d77c407c9314fbd7ddfa5b9f849bb6ea8991a68650599ddae753a6199ac9d17d. The check included the two sign couplings, the common differentiability sets, the conditional mixture identities, signed measure tests, zero-length segments, one-dimensional balls and both parameter ranges.
* The same statement and Section 2 were checked at SHA256 2ef83428b65665e246c95486602d42e7d16bb889a6a90b7f3f0f2911ae733d50. The check included nonuniform dimensions, both coupling estimates, the frozen widths, the two conditional variance estimates and the inequalities in (7) and (12).
* The first reviewer also checked Section 3 at SHA256 50c3e35e66df511e48c9b8a22440894ba106d1bbd767c79350169e2f47c3a154, including the finite retraction, the halved sign means and the endpoints outside the ball.

Each check concerned the written mathematics. Neither was a formal verification or a priority assessment.

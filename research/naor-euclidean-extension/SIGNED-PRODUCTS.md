# Sharp Lipschitz extension bounds for products of subsets of the line

OpenAI Codex developed this argument for Cinna Davis. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3040.

Let $`A=\prod_{i=1}^d A_i\subseteq\mathbb R^d`$, where the $`A_i`$ are nonempty closed subsets of the line. Use Euclidean distance. Write $`e(A)`$ for the least loss in extending every 1-Lipschitz map from $`A`$ into any Banach space to a Lipschitz map on $`\mathbb R^d`$ with values in that space, taking the infimum if necessary.

A rounding assigns a Borel probability measure $`\mu_x`$ on $`A`$ of finite first moment to every $`x\in\mathbb R^d`$, with $`\mu_a`$ the point mass at $`a`$ for every $`a\in A`$. Measure the Lipschitz constant using Wasserstein distance

```math
 W_1(\mu,\nu)=\sup_{\mathop{\mathrm{Lip}}(f)\le 1}
 \left|\int f\,d\mu-\int f\,d\nu\right|
```

with real test functions on $`A`$. This is the strong random projection problem in the terminology following Proposition 136 of https://arxiv.org/pdf/2112.11523v5#page=88.

**Theorem.** With universal positive constants,

```math
 c d^{3/16}\ \le\ \sup_{A_1,\ldots,A_d} e(A)
 \ \le\ \sup_{A_1,\ldots,A_d}\inf_{\mu}
 \mathop{\mathrm{Lip}}(\mu)\ \le\ C d^{3/16}. \qquad (1)
```

The lower bound holds for products of identical finite sets, each consisting of two evenly spaced grids separated by one large gap. It applies even to extensions whose range can leave the closed convex hull of the data.

The middle inequality follows by integrating Banach-valued data against the measures and testing against real linear functionals of norm one. This also gives linear extension operators with values in the closed convex hull of the data. Passing first to the closures by continuity gives the Banach extension upper bound also for nonclosed factors.

This is a **partial result** for the unrestricted choice of subset in https://arxiv.org/pdf/2112.11523v5#page=11. For comparison, the sixth-root estimate for the integer grid reported at https://arxiv.org/pdf/2112.11523v5#page=141 concerns a single choice of factors.

## 1. A Banach lower bound from weighted signs

Set $`R=2d^{1/16}`$ and $`N=\lceil R^3\rceil`$. Take all factors equal to

```math
 \left\{\pm\left(1+\frac{j(R-1)}{N}\right):j=0,\ldots,N\right\}.
```

Use the finite-dimensional Banach space of signed measures on $`A`$ of total mass zero, with norm $`\|\lambda\|=\sup_{\mathop{\mathrm{Lip}}(h)\le1}|\int h\,d\lambda|`$. Fix $`a_0\in A`$. The map $`a\mapsto\delta_a-\delta_{a_0}`$ is isometric, by testing with distances. Take any extension of Lipschitz constant $`K`$ and add $`\delta_{a_0}`$ back to its values, obtaining signed measures $`\mu_x`$ of mass one. They satisfy

```math
 \mu_a=\delta_a,\qquad
 \left|\int h\,d(\mu_x-\mu_y)\right|\le K |x-y|\mathop{\mathrm{Lip}}(h).
```

### The weighted trace

Write $`\sigma_i(a)=\mathop{\mathrm{sgn}}(a_i)`$. For any weight $`w`$ on $`A`$ with $`\|w\|_\infty\le C_0`$ and $`\mathop{\mathrm{Lip}}(w)\le C_0/\sqrt d`$ set

```math
 F_i^w(x)=\int w(a)\sigma_i(a)\,d\mu_x(a).
```

For any set $`I`$ of $`m\ge1`$ coordinates, on every slice with the other coordinates fixed we have almost everywhere

```math
 \left|\sum_{i\in I}\partial_i F_i^w(x)\right|
 \le C K m^{3/4}. \qquad (2)
```

Here $`C_0`$ is an absolute constant. To prove (2) take independent fair signs $`\xi_i`$ for $`i\in I`$ and set $`H(t)=\mathop{\mathrm{sgn}}(t)\sqrt{|t|}`$, with $`H(0)=0`$. The functions

```math
 \Psi_\xi(a)=H\left(\sum_{i\in I}\xi_i\sigma_i(a)\right)
```

have bounded Lipschitz constants. Indeed $`|H(t)-H(u)|^2\le2|t-u|`$ and changing $`j`$ signs of the input costs at least $`2\sqrt j`$ in Euclidean distance. As $`|\Psi_\xi|\le\sqrt m`$, also $`\mathop{\mathrm{Lip}}(w\Psi_\xi)\le C`$. By symmetry

```math
 \mathbb E_\xi\,\xi_i\Psi_\xi(a)=c_m\sigma_i(a),
 \qquad c_m=m^{-1}\mathbb E_\xi\left|\sum_{i\in I}\xi_i\right|^{3/2}
 \ge c m^{-1/4}.
```

For the last bound, the sign sum has second moment $`m`$ and fourth moment at most $`3m^2`$, hence its magnitude is at least $`\sqrt{m/2}`$ with probability at least $`1/12`$ by Cauchy–Schwarz. For the identity multiply each equality by the corresponding input sign and sum over $`i`$. Multiply the identity by $`w`$, integrate against $`\mu_x`$ and differentiate on the slice. The function $`x\mapsto\int w\Psi_\xi\,d\mu_x`$ has Lipschitz constant at most $`CK`$. Pair its gradient with $`\xi`$ and average over the finitely many sign choices. This bounds $`c_m`$ times the left side of (2) by $`CK\sqrt m`$. All the derivatives used here exist simultaneously almost everywhere on the slice.

### Weights that suppress distant sign changes

For a subset $`B`$ of coordinates with prescribed signs $`s_j\in\{-1,1\}`$ for $`j\in B`$, put

```math
 S_B(a)=\frac1{dR}\sum_{j\in B}s_j a_j,\qquad
 T_B(a)=\frac1d\sum_{j\in B}s_j\sigma_j(a),\qquad
 w_B(a)=\frac{(S_B(a)-5/8)_+}{\max(1/4,T_B(a))}.
```

The signs on any subset of $`B`$ are inherited. We have $`\mathop{\mathrm{Lip}}(S_B)\le1/(R\sqrt d)`$ and $`\mathop{\mathrm{Lip}}(T_B)\le1/\sqrt d`$ by Cauchy–Schwarz. Thus $`w_B`$ satisfies the hypotheses for (2), since the quotient is a bounded Lipschitz function of its two arguments in $`[-1,1]^2`$. Moreover $`|S_B-T_B/2|\le1/2`$ because $`|a_j/R-\sigma_j(a)/2|\le1/2`$. Consequently

```math
 T_B w_B=(S_B-5/8)_+ .
```

Consider the endpoint test

```math
 U_B(a)=\sum_{i\in B}s_i\sigma_i(a)\,w_{B\setminus\{i\}}(a).
```

Deleting one index changes the weight by at most $`C/d`$. Hence $`|U_B-d(S_B-5/8)_+|\le C`$ uniformly. We claim that

```math
 \mathop{\mathrm{Lip}}(U_B)\le C\sqrt d/R. \qquad (3)
```

For points with different sign patterns, their distance is at least two, so the bounded error is harmless since $`\sqrt d/R\ge1/2`$. The main term has the required Lipschitz bound. For points with the same sign pattern, every $`T_{B\setminus\{i\}}`$ is unchanged. Each summand in $`U_B`$ then changes by at most $`4/(R\sqrt d)`$ times the distance, proving (3).

### Averaging over three parts of each coordinate

Set $`p=R^{-4}`$, $`q=1/4`$ and $`r=1-p-q\ge11/16`$. Draw independent coordinates $`X_i`$ with the following law.

* With probability $`p`$ sample uniformly from $`[-1,1]`$.
* With probability $`q`$ sample uniformly from $`[-R,-1]\cup[1,R]`$.
* With probability $`r`$ take a uniformly chosen endpoint $`\pm R`$.

Let $`I,J,B`$ be the random sets selected by these alternatives, respectively, and put $`s_j=\mathop{\mathrm{sgn}}(X_j)`$ for $`j\in B`$. Write $`X^{i,t}`$ for $`X`$ with coordinate $`i`$ set to $`t`$. Define

```math
 D=\frac12\sum_{i=1}^d\mathbb E
 \left[F_i^{w_{B\setminus\{i\}}}(X^{i,R})-
       F_i^{w_{B\setminus\{i\}}}(X^{i,-R})\right]
 =\frac1r\mathbb E\int U_B\,d\mu_X .
```

The identity follows by conditioning on all draws except coordinate $`i`$, since its own draw does not enter its weight. For each realization choose a nearest anchor $`a`$ to $`X`$. Its endpoint coordinates coincide with those of $`X`$. The small mesh in the outer intervals gives

```math
 \mathbb E|X-a|^2\le d(p+R^{-4})=2pd .
```

Now $`S_B(a)=|B|/d`$, so $`\mathbb E U_B(a)\ge d(r-5/8)-C\ge d/16-C`$. By (3) and the Lipschitz bound on the signed measures,

```math
 r D\ge d/16-C-C K d\sqrt p/R .
```

In this step a pointwise comparison of the number of sign mismatches with distance would generally require positivity. The test (3) supplies the Lipschitz comparison directly.

On the other hand the fundamental theorem on each coordinate line gives

```math
 D=\mathbb E\left[\frac1p\sum_{i\in I}\partial_i F_i^{w_B}(X)
        +\frac{R-1}{q}\sum_{i\in J}\partial_i F_i^{w_B}(X)\right].
```

Indeed the two terms integrate against half of Lebesgue measure on the central and outer intervals respectively. For either continuous alternative $`i\notin B`$, so the weight in the coordinate difference becomes the common $`w_B`$. Conditional on the three index sets, the endpoint signs and the varying coordinates outside the chosen group, the remaining coordinates have a density and the weight is fixed. Hence (2) applies to each group separately, with the empty sum interpreted as zero. By concavity,

```math
 D\le C K d^{3/4}\big(p^{-1/4}+R q^{-1/4}\big).
```

Combining these bounds gives $`1/16\le C/d+C K(R^{-3}+R d^{-1/4})`$. This proves the lower bound in (1) for large $`d`$, and $`K\ge1`$ covers the remaining dimensions.

## 2. Rounding one coordinate

For the upper bound take arbitrary closed factors. Write $`\delta_i(t)`$ for distance to $`A_i`$. Keep a point of $`A_i`$ fixed and round an exterior ray to its finite endpoint. In a bounded gap $`(a,b)`$ put $`u=(t-a)/(b-a)`$ and round $`t`$ to $`b`$ with probability $`3u^2-2u^3`$, otherwise to $`a`$. Denote the result by $`R_i(t)`$. Use a common uniform threshold to couple different inputs.

For every $`c\in A_i`$,

```math
 \mathbb E |R_i(t)-c|^2\le C|t-c|^2. \qquad (4)
```

For $`c\le a`$ use $`(b-a)^2(3u^2-2u^3)\le3(t-a)^2`$, and reflect for $`c\ge b`$. For $`t\le t'`$ we also have

```math
 \mathbb E |R_i(t)-R_i(t')|^2
 \le C\left((t-t')^2+\int_t^{t'}\delta_i(v)\,dv\right). \qquad (5)
```

Within one bounded gap the left side equals the squared gap length times the probability difference. The derivative of that probability in the physical coordinate, multiplied by the squared gap length, is at most $`6\delta_i`$. If a point of $`A_i`$ intervenes apply (4) to it twice. On a single ray the output is constant.

Fix real 1-Lipschitz data $`f`$ on $`A`$. With independent thresholds across coordinates put $`g(y)=\mathbb E f((R_i(y_i))_i)`$. If $`y,y'`$ differ only in a set $`I`$ of coordinates, Jensen and (5) give

```math
 |g(y)-g(y')|^2\le C\left(|y-y'|^2+
     \sum_{i\in I}\int_{[y_i,y_i']}\delta_i(v)\,dv\right), \qquad (6)
```

where the interval integral has unordered endpoints. In particular $`g`$ is continuous and by (4) satisfies $`|g(y)-f(c)|\le C|y-c|`$ at every anchor $`c\in A`$.

## 3. A derivative estimate using mean distances

Let $`Z`$ have independent coordinates of density $`p_0(t)=\cos^2(\pi t/2)`$ on $`[-1,1]`$, zero elsewhere. For fixed $`s>0`$ put

```math
 H_s(z)=\mathbb E g(z+sZ),\qquad
 m_i(z_i)=\frac{1}{2s}\int_{z_i-s}^{z_i+s}\delta_i(v)\,dv.
```

For derivatives restricted to directions supported in $`I`$ we claim

```math
 \|D_I H_s(z)\|^2\le
 C\left(1+\frac{(\sum_{i\in I}m_i(z_i)^2)^{1/2}}s\right). \qquad (7)
```

Using the first power of distance inside the integral defining $`m_i`$ will be important.

### A one-dimensional coupling

Let $`P`$ be the law of $`a+sZ_1`$ and $`Q`$ have bounded density relative to $`P`$. Use the increasing quantile coupling $`Y,Y'`$ of $`P,Q`$. With $`D(Q\Vert P)=\int\log(dQ/dP)\,dQ`$, one has

```math
 \mathbb E|Y-Y'|^2\le C s^2 D(Q\Vert P),\qquad
 \Pr(v\text{ lies between }Y,Y')\le C\sqrt{D(Q\Vert P)}
 \quad\text{for every }v. \qquad (8)
```

For the second inequality the probability is the absolute difference of the two distribution functions. Relative entropy dominates the binary relative entropy for a half-line by Jensen on the two parts. Binary relative entropy is at least twice the squared difference of the probabilities by the second derivative bound in its first argument.

For the first inequality reduce to $`a=0,s=1`$. Initially take a smooth density ratio bounded above and away from zero and let $`T`$ be the increasing transport from $`P`$ to $`Q`$. For $`V=-\log p_0`$ on the open interval, $`V''\ge\pi^2/2`$. Changing variables gives

```math
 D(Q\Vert P)
 =\int [V(T)-V(t)-\log T']\,dP(t)
 \ge \frac{\pi^2}{4}\int |T(t)-t|^2\,dP(t).
```

Indeed use the quadratic lower bound for $`V`$ and $`-\log T'\ge1-T'`$. The integral of $`V'(t)(T(t)-t)-(T'(t)-1)`$ vanishes by integration by parts, since $`p_0`$ vanishes at the endpoints. The products are integrable since $`p_0'`$ is bounded, $`T`$ is bounded and $`T'`$ has finite integral. For a bounded nonnegative density ratio, approximate in $`L^1(P)`$ by uniformly bounded smooth positive ratios, adding a vanishing positive constant and normalizing. The entropies converge by continuity of $`u\log u`$ on a bounded interval with $`0\log 0=0`$. The quantiles converge at almost every quantile level by weak convergence, so the squared costs converge by boundedness. This proves (8).

### Conditioning on half the mass

Fix the coordinates of $`y=z+sZ`$ outside $`I`$ and work under the product law $`P`$ of the remaining coordinates, with factors $`P_i`$. Let $`M`$ be a median of $`g(y)`$. Couple $`y`$ to $`y'`$ with the conditional law $`Q=P(\cdot\mid g\le M)`$. This law has entropy at most $`\log 2`$ relative to $`P`$.

Generate the two samples sequentially by fresh independent uniforms. At coordinate $`i`$ use the increasing coupling of $`P_i`$ and the conditional distribution $`Q_i`$ of the next coordinate given the preceding coordinates of $`y'`$. Its density ratio is bounded for almost every past, by the reciprocal of the conditional probability of the event given that past under $`P`$. Write $`D_i=D(Q_i\Vert P_i)`$. Factoring the conditional densities and taking logarithms gives $`\sum_i\mathbb E D_i=D(Q\Vert P)\le\log 2`$.

By (8), the total expected squared displacement is at most $`Cs^2`$. Also, conditioning on the past and integrating the crossing probability in (8),

```math
 \mathbb E\sum_{i\in I}\int_{[y_i,y_i']}\delta_i(v)\,dv
 \le Cs\sum_{i\in I}m_i(z_i)\mathbb E\sqrt{D_i}
 \le Cs\left(\sum_{i\in I}m_i(z_i)^2\right)^{1/2}.
```

Since $`g(y')\le M`$, (6) bounds $`\mathbb E(g(y)-M)_+^2`$ by the sum of these two bounds up to constants. Conditioning instead on $`g\ge M`$ proves the same for the negative part. The derivative in any unit direction $`v`$ supported in $`I`$ pairs $`g(y)-M`$ with the score

```math
 -s^{-1}\sum_{i\in I}v_i p_0'(Z_i)/p_0(Z_i)
```

of mean zero and second moment $`\pi^2/s^2`$, by direct integration. Differentiation is justified by the continuously differentiable compactly supported kernel. Cauchy–Schwarz proves (7) conditionally, with a bound independent of the fixed coordinates. Integrate those out to obtain (7).

## 4. Centering the smoothing

Fix $`0\lt\epsilon\le1`$. In each coordinate suppress its index and put

```math
 w(t)=\epsilon s+\delta_i(t),\qquad
 W(t)=\int_0^t w(v)\,dv,\qquad
 \overline W(t)=\frac1{2s}\int_{t-s}^{t+s} W(v)\,dv.
```

The functions $`W,\overline W`$ are increasing bijections with positive continuous derivatives. Put $`b_i=\overline W^{-1}\circ W`$ and $`\beta_i=b_i'(x_i)`$. Then

```math
 |b_i(x_i)-x_i|\le s,\qquad
 \beta_i=\frac{\epsilon s+\delta_i(x_i)}
               {\epsilon s+m_i(b_i(x_i))}. \qquad (9)
```

The first bound follows by bracketing the average between its endpoint values. The averaging interval defining the denominator contains $`x_i`$, so on one side it extends by at least $`s`$ there. With $`a=\delta_i(x_i)`$ the distance stays at least $`a/2`$ for length $`\min(s,a/2)`$ on that side. Hence

```math
 m_i(b_i(x_i))\ge c a\min(1,a/s),
 \qquad 0\lt\beta_i\le C\epsilon^{-1/2}. \qquad (10)
```

For the second inequality use the floor in (9) for $`a\le\sqrt\epsilon s`$ and the first bound of (10) otherwise.

Put $`b=(b_i)_i`$, $`F_s=H_s\circ b`$ and $`\delta(x)=\mathop{\mathrm{dist}}(x,A)`$. Use groups $`I_\lambda`$ of indices with $`\lambda\le\beta_i<2\lambda`$ for dyadic $`\lambda`$. In each group the chain rule, (7) and (9) give

```math
 \|D_{I_\lambda} F_s(x)\|^2
 \le C\left(\lambda^2+\lambda\left(
          \epsilon\sqrt{|I_\lambda|}+\frac{\delta(x)}s\right)\right).
```

When $`\lambda\ge2`$ the floor in (9) forces $`\delta_i(x_i)\ge\epsilon s`$ throughout the group. Thus the cardinality term is absorbed into the distance term. When $`\lambda\le1`$ use $`|I_\lambda|\le d`$. Sum the squared group norms, using (10) and geometric series, to get

```math
 \|D F_s(x)\|^2\le C\left(
   \epsilon^{-1}+\epsilon\sqrt d+\frac{\delta(x)}{s\sqrt\epsilon}\right).
 \qquad (11)
```

Also, for $`c`$ a nearest anchor to $`x`$, (4), (9) and the support of $`Z`$ give

```math
 |F_s(x)-f(c)|\le C(\delta(x)+s\sqrt d). \qquad (12)
```

## 5. Interpolating to the trace

Take $`L=d^{3/16}`$ and $`\epsilon=d^{-1/8}`$. For $`x\notin A`$ choose a power of two $`u`$ with $`u\le\delta(x)\le2u`$ and put

```math
 s=Lu/\sqrt d,\qquad \theta=\delta(x)/u-1,\qquad
 F(x)=(1-\theta)F_s(x)+\theta F_{2s}(x).
```

Each fixed-scale map uses its own centers (9). Set $`F=f`$ on $`A`$. The layer formulas agree at their endpoints. The three terms in (11) at these scales are at most $`d^{1/8}`$, $`d^{3/8}`$ and $`2d^{3/8}`$, respectively. Also (12) bounds the difference of the two fixed-scale values by $`CLu`$, and $`\theta`$ is $`1/u`$-Lipschitz on the layer.

Thus the local Lipschitz bound off $`A`$ is $`CL`$. For clarity, take a ball on which the positive distance varies by a factor less than two. For points of the same layer the derivative estimates hold along their chord with $`\delta\le4u`$. For adjacent layers split at any point of the chord with the common dyadic distance. By (12) the extension is continuous at the trace. A compact segment away from $`A`$ inherits the local bound. When a segment meets $`A`$, use the first and last contacts and apply continuity and the trace bound.

All randomizations and interpolation coefficients are independent of the scalar data. At each point the output is exactly integration against a probability measure of finite first moment by (4). At anchors use point masses. Taking the supremum over scalar data gives the required Lipschitz bound for these measures and completes (1).

This is a written research argument without formal verification.

## 6. The price of unequal gaps

One can say exactly how much variation in the mesh is needed to obtain the exponent in (1). For $`\Lambda\ge1`$ restrict the suprema to products in which each factor has a scale $`r_i>0`$ such that different points are at distance at least $`r_i`$ and every bounded complementary gap has length at most $`\Lambda r_i`$. The scales need not agree. This includes intervals sampled on a uniform grid, one-sided and two-sided infinite grids, and singletons.

**Theorem.** Write $`M=\min(\Lambda,d^{1/8})`$. With this mesh restriction, the two suprema in (1) both have order

```math
 (dM)^{1/6}=\min\big((d\Lambda)^{1/6},d^{3/16}\big). \qquad (13)
```

Thus the equal-gap value grows as the sixth root of the dimension. The larger worst-case exponent in (1) is already attained at mesh ratio $`d^{1/8}`$.

### Lower bound

Use the signed construction of Section 1 with the following changes. Set $`n=\lceil M^{3/2}\rceil`$ and take identical factors

```math
 \left\{\pm(1+2j/M): j=0,\ldots,n\right\},
 \qquad R=1+2n/M .
```

The central gap has length two and the other gaps have length $`2/M`$. Now $`\sqrt M\le R\le 5\sqrt M\le5d^{1/16}`$. The proof of the signed estimate (3) uses only $`|a_i|\in[1,R]`$ and a uniform positive lower bound on $`\sqrt d/R`$, so it applies unchanged up to constants. Take

```math
 p=\tfrac18 d^{-1/3}M^{2/3},\qquad q=M^2p,\qquad r=1-p-q .
```

Then $`p\le q\le1/8`$ and $`r\ge3/4`$. The mean squared distance of the sample to a nearest anchor is at most $`d(p+q/M^2)=2dp`$. The endpoint and continuous estimates for $`D`$ in Section 1 give

```math
 \tfrac18\le C/d+C K\left(\sqrt p/R+
 d^{-1/4}(p^{-1/4}+R q^{-1/4})\right).
```

The parenthesis is bounded by $`C(dM)^{-1/6}`$, proving the lower bound as before.

### Upper bound

For $`\Lambda\ge d^{1/8}`$ use (1), so assume $`1\le\Lambda\le d^{1/8}`$. We first work on the product of the closed convex hulls of the factors. There $`\delta_i(x_i)\le\Lambda r_i/2`$. A final metric projection onto this closed convex product is 1-Lipschitz and fixes the data.

Keep Sections 2 and 3. For the centering construction in Section 4 replace the weight in each coordinate by

```math
 w(t)=\min(\delta_i(t),r_i)+\delta_i(t)/\sqrt\Lambda . \qquad (14)
```

With $`W,\overline W,b_i`$ defined as before, $`W`$ remains strictly increasing onto the line even though its derivative vanishes at the separated anchors. Indeed, the average of $`\min(\delta_i,r_i)`$ on any interval of length $`l`$ is at least $`c\min(l,r_i)`$. If $`l\le r_i`$, at most two anchors can be within $`l/16`$ of that interval and the portion within $`l/16`$ of them has length at most $`l/4`$. For $`l>r_i`$ partition into equal intervals with lengths between $`r_i/2`$ and $`r_i`$. This also shows $`\overline W'>0`$. In particular $`b_i`$ is continuously differentiable.

Write $`a=\delta_i(x_i)`$, $`m=m_i(b_i(x_i))`$ and $`\bar w=\overline W'(b_i(x_i))`$ for the uniform average of (14) on the same interval. We have

```math
 |b_i(x_i)-x_i|\le s,\qquad
 \beta_i=b_i'(x_i)=w(x_i)/\bar w,\qquad
 m\le\sqrt\Lambda\,\bar w .
```

There is a universal constant $`C_1`$ such that

```math
 \begin{aligned}
 0\le\beta_i&\le C_1\sqrt\Lambda,\qquad
       \beta_i m\le2\sqrt\Lambda\,a,
 \\ \beta_i>C_1&\quad\Longrightarrow\quad \beta_i m\le2a .
 \end{aligned} \qquad (15)
```

Indeed $`\bar w\ge c\min(s,r_i)`$. When $`s\le r_i`$ and $`a\le4s`$ this bounds $`\beta_i`$ by an absolute constant. For $`a>4s`$ all distances on the averaging interval are at least $`a/2`$, since its points are within $`2s`$ of $`x_i`$. This too bounds $`\beta_i`$ by a constant. When $`s>r_i`$, the denominator is at least $`c r_i`$. The numerator is at most $`r_i+\sqrt\Lambda\,r_i/2`$, and at most $`2r_i`$ if $`a\le\sqrt\Lambda\,r_i`$. Thus for $`\beta_i>C_1`$ we must have $`a>\sqrt\Lambda\,r_i`$, giving $`w(x_i)\le2a/\sqrt\Lambda`$. Multiplying the estimates for $`w(x_i)`$ by $`\sqrt\Lambda`$ proves the claims about $`\beta_i m`$.

Group the positive derivatives dyadically as in Section 4. Zero derivatives give zero columns. By (7) the squared derivative norm for a group $`I_\lambda`$ is at most

```math
 C\left(\lambda^2+\frac{\lambda}s
   \left(\sum_{i\in I_\lambda} (\beta_i m_i(b_i(x_i)))^2\right)^{1/2}\right).
```

For $`\lambda\le C_1`$ use the bound $`2\sqrt\Lambda\,\delta(x)`$ for the square root and sum this geometric series. For $`\lambda>C_1`$ the square root is at most $`2\delta(x)`$ and $`\lambda\le C_1\sqrt\Lambda`$. Together these give

```math
 \|D F_s(x)\|^2\le C\left(\Lambda+\sqrt\Lambda\,\delta(x)/s\right).
```

The value estimate (12) remains valid. Interpolate as in Section 5 with $`L=(d\Lambda)^{1/6}`$. On each layer $`\sqrt\Lambda\,\delta(x)/s\le2\sqrt{d\Lambda}/L=2L^2`$ and $`\Lambda\le L^2`$. All chords in the local argument stay in the convex product. This proves the matching probability-valued upper bound and finishes (13).

## Verification

Two independent OpenAI Codex sessions checked the statement, middle inequality and Section 1 on 27 December 2026. They checked the weight after deletion, the slice derivatives, the signed pairing and the exponents. The initial draft of Sections 1–5, before adding Section 6 or the review note, had SHA256 5d3567de288c67f990510245ce9b13d133bb5fbcc05fd45a5831104705090517.

A third session independently checked Sections 2–5 in an earlier version that only claimed the lower bound for probability rounding. The text from the heading of Section 2 through the formal verification disclaimer has SHA256 b4ca087a45f353548c6122eb4671808c73e78b70e2c602e4a0dfd0048a45c50c in both versions. The check covered the transport and entropy arguments, differentiation, the center map and interpolation. These mathematical checks did not address priority.

The lower-bound reviewer and the upper-bound reviewer independently checked the new parameters for the lower example in Section 6. The upper-bound reviewer also checked the new weight, grouping of derivatives and the boundary cases in that section. Section 6 by itself had SHA256 e4c29a03ecb46065b325e6b9859ee2a3180f08b70ffc1e8fe2c25ce8559a0b6b.

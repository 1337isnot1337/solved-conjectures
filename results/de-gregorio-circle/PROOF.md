# A necessary concentration at a single material zero

[ProofAtlas 475](https://www.proofatlas.ai/open-problems/#problem-global-regularity-of-the-de-gregorio-model-on-the-circle) · [Issue #2464](https://github.com/1337isnot1337/solved-conjectures/issues/2464) · 14 December 2026

Consider the [periodic De Gregorio equation](ARCS.md#statement) with arbitrary smooth real initial data. No condition on the mean, number of zeros, or signs is imposed. For a zero label $\alpha$ let $a(t)=X(t,\alpha)$ follow the flow and put

```math
A_\alpha(t)=\sup_{0<|x|\le\pi}
 \frac{1}{x^2}\left(\int_0^x\omega(t,a(t)+y)\,dy\right)_+ .
```

The integral is oriented, including for negative $x$. This quantity measures how far a primitive of negative vorticity falls below its value at the zero, relative to squared distance. It is locally bounded and continuous since the quotient has a continuous extension at zero.

**Theorem.** If the maximal smooth time $T$ is finite, there is a fixed initial zero $\alpha$ for which, throughout some final time interval,

```math
H\omega(t,X(t,\alpha))\ge \frac1{T-t},
\qquad
\limsup_{t\uparrow T}(T-t)\int_0^t A_\alpha(s)^2\,ds>0.
```

In particular it suffices for continuation that $`(T-t)A_\alpha(t)\to0`$ at every initial zero, with no uniformity in the label. Indeed, bound the last part of the integral by $`\varepsilon^2\int (T-s)^{-2}\,ds`$ and then send $\varepsilon$ to zero. At a finite singularity there must also be times tending to $T$ and arcs shrinking to that same material zero on which the oriented mean vorticity divided by arc length is at least a positive constant times $1/(T-t)$, provided the total absolute vorticity stays bounded. Indeed along a sequence with $(T-t)A_\alpha(t)$ bounded below by a positive constant, near-maximizing displacements have squared length at most a constant times $T-t$ by this mass bound.

The test allows a primitive to have a negative part on both sides of the label. This is a conditional criterion. For a claim of global regularity for all smooth real data on the circle, see [Sun’s subsequent preprint and our scope note](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/de-gregorio-circle/README.md). The [two-arc estimate](ARCS.md) gives an additional geometric obstruction for a particular sign pattern.

## Selecting the label for arbitrary mean

Write $m$ for the conserved spatial mean and $q=H\omega$. We use the pressure identity from [Sun, *Weak sign arcs*, v1, Section 8](https://hexagonmath.org/2612.01647v1). With $u_n$ the Fourier coefficients of velocity, it reads

```math
(\partial_t+u\partial_x)q
 =\tfrac12(q^2-\omega^2+m^2)-P,\qquad
 P(x)=2\sum_{k\ge1}(2k-1)
 \left|\sum_{n\ge k}u_n e^{inx}\right|^2 .
```

The argument below adapts the convexity proof for mean zero in [Sun, *Unique zero of positive strain*, v1, Section 3](https://hexagonmath.org/2612.00816v1). Take a starting time $s<T$ so close that $`c(t)=\cos(m(t-s)/2)`$ stays above $1/2$ up to $T$. For a trajectory starting at $z$ at time $s$, let $y$ be the inverse square root of its flow Jacobian relative to $s$. Along it,

```math
\omega=\omega(s,z)y^{-2},\qquad y_t=-qy/2,\qquad
y_{tt}+\tfrac14m^2 y=\frac{\omega(s,z)^2}{4y^3}+\tfrac12P y.
```

In time $`\xi(t)=\int_s^t c^{-2}`$ the function $Y=y/c$ satisfies

```math
Y_{\xi\xi}=\frac{\omega(s,z)^2}{4Y^3}+\tfrac12 c^4 P Y\ge0 .
```

On its initial decreasing segment the derivative of $`Y_\xi^2+\omega(s,z)^2/(4Y^2)`$ is nonpositive. Hence at labels with nonzero vorticity at $s$, throughout the interval,

```math
Y^2\ge \frac{\omega(s,z)^2}{q(s,z)^2+\omega(s,z)^2}.
```

This holds also if $Y$ never decreases, since $Y(0)=1$ in the new time. By [Hou, Qin and Song, Propositions 3.1 and 3.2](https://arxiv.org/html/2611.36523v1#S3), finite breakdown requires unbounded vorticity. The velocity normalization there differs by a time-dependent translation, which preserves the norms and the flow Jacobian. Consequently there are times tending to $T$ and labels $z_n$ along which $Y$ tends to zero. A subsequential limit $`z_*`$ has $`\omega(s,z_*)=0`$ by the lower bound. The convex chord bound from time zero to those times gives

```math
Y(\xi,z_*)\le 1-\xi/\xi(T).
```

The tangent inequality then gives $`Y_\xi/Y\le-1/(\xi(T)-\xi)`$. Thus $`q=-2c'/c-2c^{-2}Y_\xi/Y\ge(2+o(1))/(T-t)`$ along this trajectory. Pulling $`z_*`$ back to time zero gives a fixed initial zero. From now on $q,P$ denote values on this trajectory and we work on a final interval where $q>0$.

## Signed tails and pressure

Set $w(x)=\omega(t,a(t)+x)$. Fix a smooth $\psi$ of integral $2\pi m$ supported in $[\pi/4,\pi/2]$. Use the moment $Q$ and the vector field $`\mathcal N`$ in [the two-arc proof](ARCS.md#a-comparison-at-one-time) with $`7/4\le\beta<2`$ and $\delta=2-\beta$. Put

```math
v=w-\psi,\quad F(x)=-\int_0^x v,\quad
A=1+A_\alpha(t),\quad d(x)=\mathop{\mathrm{dist}}(x,0).
```

Here $F$ is periodic, has a double zero or higher order contact at zero, and may change sign. On $[-\pi,\pi]$ we have $`F_-\le C A d^2`$ since the correction is away from zero. Constants may depend on the fixed mean and bump, and are independent of the moment order. Define

```math
a_1(r)=F(2\mathop{\mathrm{arccot}} r),\qquad
a_2(r)=F(-2\mathop{\mathrm{arccot}} r),\qquad
M=\int_0^\infty r^{\beta-1}(|a_1|+|a_2|)\,dr .
```

In particular $`(a_i)_-\le C A\min(1,r^{-2})`$. Integration by parts gives $`Q(v)=\beta\int_0^\infty r^{\beta-1}(a_1+a_2)\,dr`$. As $Q(\psi)$ is bounded, this proves

```math
\delta M\le C\big((\delta Q(w))_+ + A\big),\qquad
\delta Q(w)\ge -C A.
```

We need three pressure estimates. With $`E=1+\sqrt P`$,

```math
\int_0^\infty(1+r^{\beta-2})(a_1^2+a_2^2)\,dr\le C E^2,
\qquad
\int_0^\infty (|a_1|+|a_2|)\,dr
 \le \varepsilon E+C_\varepsilon M ,
```

```math
|q|\le\varepsilon\sqrt P+C_\varepsilon(1+M).
```

To prove the first, use coordinates centered at $a(t)$ and define $`T_k=\sum_{n\ge k}u_n e^{ina(t)}`$. The difference $`Hu(a(t)+x)-Hu(a(t))`$ is twice the imaginary part of

```math
(e^{ix}-1)\sum_{k\ge1} T_k e^{i(k-1)x}.
```

Since $`(Hu)_x=m-\omega`$, $F$ differs from this real difference by a smooth periodic function vanishing at zero with bounded derivatives. Parseval bounds $`\int F^2/d^2\le C E^2`$. Also $`u_k e^{ika(t)}=T_k-T_{k+1}`$ gives $`\|F\|_{H^{1/2}}\le CE`$ including the constant term. For $r\ge1$ the change of variables has $`|dr|\le C d^{-2}|dx|`$. For $0<r<1$ its Jacobian is bounded and $`r^{\beta-2}\le r^{-1/4}`$. Apply Cauchy–Schwarz and the circle embedding $`H^{1/2}\subset L^4`$ to obtain the first bound. Splitting the second integral at a sufficiently small positive radius and using Cauchy–Schwarz on the small interval gives the second bound. The last follows by the cotangent formula $`2\pi Hv(0)=\int_0^\infty(a_1+a_2)\,dr`$ and boundedness of $H\psi(0)$.

## Bounding the terms of indefinite sign

We claim

```math
\delta Q(\mathcal{N}(w))\le
 C\delta^2 P+C\big((\delta Q(w))_+^2+A^2\big).
```

We give the kernel details because the sign assumption in Sun's moment growth proposition does not hold here. In [Sun, *Unique zero of positive strain*, v1, Section 5](https://hexagonmath.org/pdf/2612.00816v1), use the **exact split tail identity**, before the mixed terms are discarded. The identity and the bounds on its kernels apply to signed tails. Indeed for compact tails the integrations by parts are algebraic in the two tails, and the nonpositive diagonal finite parts are negatives of squared differences. Alternatively, add a sufficiently large nonnegative smooth primitive, flat near zero and positive on the support of the original primitive. The identity holds for every sufficiently large multiple by the nonnegative case, so equality of quadratic polynomials gives it for the original primitive. For general tails use the smooth truncation at large $r$ from Section 5.4. The primitive is $O(x^2)$ at zero, its derivative is $O(|x|)$, and the truncated profiles are uniformly Lipschitz and converge in every Hölder exponent below one. Their Hilbert transforms converge uniformly. Dominated convergence on the vector-field side uses the bound $`C_t |x|^{1-\beta}`$ for fixed order. All upper bounds below apply uniformly to the truncated tails using the same majorants $|a_i|$.

Here are the bounds on the remaining forms, with numerical prefactors absorbed in $C$.

* The low-degree remainders, including the mixed remainder, are bounded by $`C\delta\int r^{\beta-2}(a_1^2+a_2^2)\,dr\le C\delta E^2`$ by the log-coordinate kernel estimate and Young's inequality in Section 5.3. The high-degree remainders have kernel bounded by $`C\delta(r^{\beta-1}+s^{\beta-1})`$, so their total is at most $`C\delta M(E+M)`$.
* The two principal mixed kernels are nonpositive. For an upper bound keep only pairs of opposite signs. The absolute low kernel is bounded by $`C(rs)^{-\delta/2}/(r+s)`$. With $`f_i(r)=r^{-\delta/2}a_i(r)`$, the positive contribution is at most $`C\sum_{i\ne j}\|f_i\|_2\|(f_j)_-\|_2\le CEA`$. The operator with kernel $1/(r+s)$ is bounded on $L^2(0,\infty)$ by the Schur test with weight $r^{-1/2}$. The negative-part norm uses $`(a_j)_-\le CA\min(1,r^{-2})`$.
* The absolute high kernel is bounded by $`C(rs)^{\beta/2}/(r+s)\le C r^{\beta-1}`$ and also by its counterpart in $s$. Use the variable on the positive side for the power weight. Integrating the negative part on the other side costs at most $CA$, giving $CMA$.

Thus

```math
Q(\mathcal{N}(v))\le C\delta(E^2+M^2)+CA(E+M).
```

Replacing $v$ with $w$ adds at most $C(1+E+M)$. For clarity, the mixed term with velocity $U_\psi$ equals $`\int F(2gH\psi+g'U_\psi)'`$ as in [the moment calculation](ARCS.md#error-in-the-signed-moment). The differentiated weight is bounded by $`C d^{-\beta-1}`$ near zero and by $`C(1+(\pi-d)^{-1/4})`$ elsewhere. The former costs $CM$ and the latter $CE$ by Cauchy–Schwarz. For the other mixed term the kernel $L$ there has bound $`C(1+d^{-1})`$ since the support of $\psi$ is fixed away from zero and the antipode. This costs $CE$ by the weighted Parseval bound. The pure correction costs $C$. Multiplication by $\delta$, Young's inequality, and the bound for $\delta M$ prove the claim.

## The pressure term and the terminal interval

At the selected zero $`q'=(q^2+m^2)/2-P`$. Using the pressure estimates with sufficiently small $\varepsilon$ gives

```math
\delta^2 q'\le-\tfrac12\delta^2 P+
 C\big((\delta Q(w))_+^2+A^2\big).
```

Choose a sufficiently large fixed $L_0$ and set

```math
W=(\delta Q(w)+L_0\delta^2 q)_+.
```

Since $q>0$ on the final interval, $`(\delta Q(w))_+\le W`$. Since $`w_t=\mathcal N(w)`$, the two inequalities imply, uniformly in $\delta$,

```math
W'\le C(W^2+A^2)\quad\text{a.e.},\qquad
L_0\delta^2 q\le W+C A.
```

Suppose the claimed limsup vanishes. With $\tau(t)=T-t$, we then have $`\tau(t)\int_0^t A^2\to0`$. At any fixed regular time $s$ the Taylor expansion at zero gives $`\delta Q(w(s))\to -8w_x(s,0)`$ as $\delta$ decreases to zero. The slope on a zero trajectory is constant by $`(\partial_t+u\partial_x)\omega_x=\omega q_x`$. Choose $l>0$ with $Cl<1/4$. We may choose $s$ close enough to $T$ and then fix $\delta$ small enough that

```math
\tau(s)W(s)\lt l/4,\qquad
\sup_{s\le t\lt T} C\tau(t)\int_s^t A^2\lt l/4 .
```

Up to any first equality $\tau W=l$, integrating the differential inequality yields $`\tau(t)W(t)\le l/4+Cl^2+l/4<l`$, since $`\tau(t)\int_s^t\tau(u)^{-2}\,du\le1`$. Thus the barrier persists. Put $`p=\limsup_{t\uparrow T}\tau(t)W(t)\le l`$. Restart the integration at a later time when $\tau W\le p+\varepsilon$ throughout the remaining interval. Taking the limsup and sending $\varepsilon$ to zero gives $`p\le Cp^2`$, hence $p=0$.

But $`q\ge1/\tau`$ now forces $`\tau A\ge L_0\delta^2/(2C)`$ throughout a final interval. Integrating contradicts the assumed vanishing. Adding one to $A_\alpha$ does not change whether the limsup vanishes, proving the theorem.

## Scope

No independent mathematical review or Lean check has been performed. The argument uses the cited pressure and split kernel identities as inputs. A direct check of the signs is that a persistent global minimum of a mean-zero primitive of negative vorticity has $A_\alpha=0$ and is excluded as a breakdown label. The unresolved issue is whether another zero can sustain both the required positive strain and the oppositely oriented arc integrals. The estimates here do not bound those integrals for all smooth data.

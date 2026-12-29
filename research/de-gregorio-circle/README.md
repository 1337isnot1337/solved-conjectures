# A collapse condition for two sign arcs in the periodic De Gregorio equation

**Source update, 29 December 2026.** [Zhenyu Sun’s preprint](https://hexagonmath.org/pdf/2612.05437v1#page=1) of 21 December claims global regularity for arbitrary smooth real initial vorticity, including nonzero mean and nonisolated zeros. That is a broader claim than the earlier weak-sign-arc result cited below. The project has not independently checked it. [Catalogue entry and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/de-gregorio-circle/README.md).

[Campaign #2464](https://github.com/1337isnot1337/solved-conjectures/issues/2464) · [ProofAtlas importance rank 475](https://www.proofatlas.ai/open-problems/#problem-global-regularity-of-the-de-gregorio-model-on-the-circle), v36 correction 5 · 14 December 2026

See also the [single-zero concentration test](pressure.md), which applies to arbitrary smooth data.

This is a partial result for smooth data of **nonzero mean**. It gives a geometric obstruction to blowup even when no a priori bound on the total absolute vorticity is available. The general problem, and unconditional regularity even for the two arcs considered here, remain open in this note.

## Statement

Use the circle of length $2\pi$ and the equation

```math
\omega_t+u\omega_x=\omega H\omega,\qquad u_x=H\omega,\qquad
\int u=0,\qquad H(e^{inx})=-i\,\mathop{\mathrm{sgn}}(n)e^{inx}.
```

Take a smooth real solution on $[0,T)$, with $0<T<\infty$. Orient it to have positive integral, using $`\widetilde\omega(t,x)=-\omega(t,-x)`$, $`\widetilde u(t,x)=-u(t,-x)`$ if needed. Suppose there are two distinct material zeros dividing the circle into one nonpositive and one nonnegative arc, in this order starting at $a(t)$. Interior zeros, including intervals, are allowed. Write

```math
w(x)=\omega(t,a(t)+x),\qquad
w\le 0\ \text{on }[0,b],\quad w\ge 0\ \text{on }[b,2\pi],
\qquad D=\int_0^{2\pi}w>0 .
```

Here $b=b(t)$ is the length of the nonpositive arc. Define

```math
r(t)=\min\left(1,\max\left\{x\in[0,2\pi]:
                       \int_0^x w(s)\,ds\le0\right\}\right).
```

The primitive first decreases and then increases, so $`r\ge\min(b,1)`$. The radius includes the portion of the positive arc needed to balance the negative mass, up to a cap of one. It is measurable by continuity of the primitive and is bounded below on every compact regular time interval.

**Theorem.** Smooth continuation past $T$ holds if

```math
\limsup_{t\uparrow T}(T-t)\int_0^t r(s)^{-4}\,ds<\infty .
```

In particular, at a finite maximal time one must have

```math
\liminf_{t\uparrow T}\frac{r(t)}{\sqrt{T-t}}=0,
\qquad
\liminf_{t\uparrow T}\frac{b(t)}{\sqrt{T-t}}=0 .
```

Indeed a positive eventual lower bound on the first ratio would give the hypothesis by integrating $`(T-s)^{-2}`$. Along a sequence where the first ratio tends to zero we have $b\le r$. There is no lower bound required on the length of the positive arc. The same argument with the signs reversed by time reversal applies in the other time direction after orienting the reversed solution.

## Inputs and distinction from prior work

[Chen, JEMS, equation (1.2)](https://ems.press/content/serial-article-files/50203) gives the periodic model up to a rescaling of the period and choice of velocity constant. In [Zhenyu Sun, *Weak sign arcs and global regularity for periodic De Gregorio flows*, v1](https://hexagonmath.org/2612.01647v1), the unconditional two-arc theorem assumes zero mean. We use the finite sign partition theorem in the section *Continuation by the strain at downward transitions*. For our partition it suffices to prove

```math
\int_0^T |Hw(0)|\,dt<\infty .
```

That criterion permits arbitrary mean. The averages criterion in the same paper involves vorticity mass as well as length. Here we eliminate the need for an input mass estimate and allow either arc to be short.

We use static inequalities from [Zhenyu Sun, *Global regularity for periodic De Gregorio flows with a unique zero of positive strain*, v1](https://hexagonmath.org/2612.00816v1). We record the precise uses below. The two preprints are mathematical inputs. The proof does not assume that a time-dependent comparison profile solves the equation.

## A comparison at one time

The integral $D$ is conserved by skew-adjointness of $H$. Along the flow the sign is preserved and $`(\partial_t+u\partial_x)\omega_x=\omega (H\omega)_x`$, so $`\gamma=-w'(0)\ge0`$ is constant. In coordinates moving with the downward transition, put

```math
U_f(x)=\int_0^x Hf(s)\,ds,\qquad
{\cal N}(f)=f Hf-U_f f',\qquad w_t={\cal N}(w).
```

Let $K=1/r$ and $`B=D-\int_0^b w`$, the positive mass. Choose a nonnegative smooth bump $\psi$ of integral $D$ supported in one of

```math
[r/8,r/4],\qquad [r/2,3r/4]
```

at distance at least $r/10$ from $b$. The gap between the intervals makes this possible, also for circle distance. Use a fixed dilate of a smooth interior bump for each choice, so $`\|\psi^{(j)}\|_\infty\le C_j K^{j+1}`$. Constants below may depend on $D$ and these templates. Put

```math
v=w-\psi,\qquad F(x)=-\int_0^x v,\qquad q=Hv(0).
```

The function $v$ has mean zero, with $v(0)=v(b)=0$. On $[0,r]$ the original running integral is nonpositive, and after $r$ it is at most $D$. Thus $0\le F\le B$ everywhere and $F(b)\ge B-D$. In particular zero is a global minimum of $F$. Neither $b$ being a maximizer nor a sign restriction on $v$ inside either arc will be needed.

For $`3/2\le\beta<2`$ write $`\delta=2-\beta`$ and

```math
g(x)=-\mathop{\mathrm{sgn}}(x)|\cot(x/2)|^\beta
\quad(-\pi\lt x<\pi),\qquad
Q(f)=\int g f,\qquad Q=Q(v).
```

Use the tail interpolation lemma, the moment formula and Proposition 5.5 of [Sun, v1](https://hexagonmath.org/pdf/2612.00816v1). Their static hypotheses hold for $v$ because $F$ is nonnegative, periodic and vanishes at zero. They give

```math
4\pi q=\int F(x)\csc^2(x/2)\,dx,\qquad
(2\pi q)^\beta\le (2B)^{\beta-1}Q,\qquad
Q({\cal N}(v))\le C\delta(B^2+Q^2).
```

Here $Q\ge0$. Indeed $`Q=\int g' F`$ by parts, since $F=O(x^2)$ at zero. For $`d(x)=\mathop{\mathrm{dist}}(x,0)`$ this implies

```math
\int F d^{-\beta-1}\le C(B+Q),\qquad
\int F d^{-2}\le C q,\qquad
0\le q\le C(B+Q),\qquad
Q\le Q(w)_++C K^\beta .
```

The first inequality uses $`g'(x)\ge c d^{-\beta-1}`$ when $d\le1$. The last uses the location of the bump. All constants are uniform in $\beta$.

## Mass damping

We claim that the actual mass satisfies

```math
B'\le -c B^2+C Q^2+C K^2 .
```

In fact $`B'=-2\int_0^b w Hw`$ by the endpoint zeros. Replacing $w$ by $v$ on the right costs at most $CKB$. To see this, $`\|H\psi\|_\infty\le CK`$ by scaling the line kernel and bounding the smooth remainder. The term $`\int_0^b\psi Hv`$ vanishes when the support is beyond $b$, and otherwise equals $`-\int v H\psi`$ by skew-adjointness. Also $`\|v\|_1\le2B`$.

For the mean-zero profile $v$ use the flux $`R=\tfrac12\Lambda^{-1}((Hv)^2-v^2)`$ with $`\Lambda=H\partial_x`$ and mean-zero inverse. It satisfies $R'=v Hv$. The flux formula at a critical point in [Sun, v1, Section 2](https://hexagonmath.org/pdf/2612.00816v1), with the kernel bounds in Section 4, gives

```math
R(z)=\frac1{2\pi^2}\iint_{(0,2\pi)^2}
 h_z(x)h_z(y)\,k((x-y)/2)\,dx\,dy,\qquad
 h_z(x)=F(z+x)-F(z),
```

```math
k(s)=\frac{\sin s-s\cos s}{4\sin^3 s}\ge\frac1{12},
\qquad R(0)\le4q^2.
```

Only $v(z)=0$ is needed for the identity. In particular it holds at $b$. For $`h_b=h_+-h_-`$ with nonnegative parts,

```math
\int h_-\ge 2\pi(B-D)-\int F\ge2\pi(B-D-2q).
```

The positive part is at most $D$. In the region $d(x)<r/10$ there is no bump between $b$ and $b+x$ along the short path. Unless this path passes through zero, the signs of $w$ give $h_+(x)=0$. If it passes through zero, then $`d(b+x)\le d(x)`$ and $`h_+(x)\le F(b+x)`$. Consequently

```math
\int h_+(x)d(x)^{-2}\,dx\le C(K+q).
```

The explicit kernel has $`\int_0^{2\pi} k((x-y)/2)\,dy\le C d(x)^{-2}`$ since the corner singularities are at most cubic. Bound the mixed product using $h_-\le B$, discard the positive-positive product and use the constant lower bound for the negative-negative product. This gives

```math
R(b)\ge c(B-D-2q)_+^2-CB(K+q).
```

Combining with $`B'=2(R(0)-R(b))+O(KB)`$ yields $`B'\le-cB^2+Cq^2+CK^2`$. Tail interpolation gives $`q^2\le\varepsilon B^2+C_\varepsilon Q^2`$ uniformly by Young's inequality. Choosing $\varepsilon$ small proves the claim.

## Error in the signed moment

Differentiate $Q(w)$, with no time derivative of the auxiliary bump. The singular integrand stays locally integrable for fixed $\beta<2$, also after time differentiation by smoothness and $w_t(0)=0$. We will show

```math
\frac{d}{dt}Q(w)
\le C\delta(B^2+Q^2)
   +C(K+\delta K^\beta)(B+Q)+C K^{\beta+1}.
```

The factor $\delta$ on the highest power multiplying $B+Q$ matters for the limiting time estimate.

Write $`\kappa(x)=(2\pi)^{-1}\cot(x/2)`$ for the Hilbert kernel. We use $`|\kappa^{(j)}(x)|\le C_j d(x)^{-1-j}`$. A smooth function supported in the indicated bump intervals with sup norm $A$ and derivative bounded by $CAK$ has Hilbert transform bounded by $C'A$. This follows by subtracting the center value on a symmetric neighborhood of radius $r$ and using the support length on the rest. In particular

```math
|H\psi|\le CK,\qquad |(H\psi)'|\le C\min(K^2,d^{-2}),
\qquad |U_\psi|\le CKd .
```

Expand $`\mathcal N(v+\psi)`$. The pure $v$ term is controlled by the static estimate. The pure bump term has moment bounded by $`C K^{\beta+1}`$ by its support and the displayed bounds.

For the terms with velocity from the bump, integrate by parts twice to obtain

```math
\int g(v H\psi-U_\psi v')
 =\int v(2g H\psi+g'U_\psi)
 =\int F(2g H\psi+g'U_\psi)'.
```

The boundary terms at zero vanish by $F=O(d^2)$ and $v=O(d)$. At the antipode $g,g'$ vanish and $g''$ is uniformly integrable there, with size $`O((\pi-d)^{\beta-2})`$. On $d\le1$ the differentiated weight is bounded by $`CK d^{-\beta-1}`$ since $`\min(K^2,d^{-2})\le K/d`$. The integral is therefore at most $CK(B+Q)$ in absolute value.

For the other mixed terms use $`v=-F'`$ and $`U_v(x)=-HF(x)+HF(0)`$. We have

```math
\int g(\psi Hv-U_v\psi')=\int F(y)L(y)\,dy,
```

```math
L(y)=-\int g(x)\psi(x)\kappa'(x-y)\,dx
 +\int g(x)\psi'(x)\big(\kappa(x-y)-\kappa(-y)\big)\,dx .
```

The derivative kernel is distributional, equivalently move the derivative to the test function. For $0<d(y)\le 2r$ the Hilbert bounds applied to $`(g\psi)'`$ and $`g\psi'`$ yield

```math
|L(y)|\le C(K^{\beta+2}+K^{\beta+1}/d(y))
          \le C K d(y)^{-\beta-1}.
```

For $d(y)>2r$ Taylor expansion at $-y$ gives

```math
L(y)=-\kappa'(-y)\int\psi(x)(2g(x)+xg'(x))\,dx
      +O(K^{\beta-1}d(y)^{-3}).
```

Indeed the first integral uses the constant term of $\kappa'$, the second the linear increment of $\kappa$, and $`\int xg\psi'=-\int(g+xg')\psi`$. The errors use $`\int |xg\psi|+\int |x^2g\psi'|\le C K^{\beta-1}`$. Since $`xg'/g=-\beta x/\sin x`$ on the support, we have $`|2g+xg'|\le C(\delta+r^2)|g|`$. Also $`K^{\beta-1}d^{-3}\le Kd^{-\beta-1}`$ here. Integration against $F$ now gives a bound of $`C(K+\delta K^\beta)(B+Q)`$, proving the moment estimate.

## A scalar comparison uniform in the moment order

Set $`H_0=\delta Q(w)`$, $`Z=\delta B`$ and $`W=\max(H_0,\lambda Z)`$ for a fixed small $\lambda>0$. The mass estimate gives

```math
Z'\le -cZ^2/\delta+C(H_0)_+^2/\delta+C\delta K^{2\beta}.
```

Choose $\lambda$ so the first two terms sum to a nonpositive number when $W=\lambda Z$. When $W=H_0$, use the signed moment estimate with $`\delta Q\le (H_0)_++C\delta K^\beta`$. Therefore in both cases, almost everywhere,

```math
W'\le C W^2+C(K+\delta K^\beta)W+C\delta K^{2\beta}.
```

The maximum is locally absolutely continuous. At each fixed regular time $s$ we have

```math
\lim_{\delta\downarrow0}W(s)=8\gamma .
```

This follows by inserting $`w(x)=-\gamma x+O_s(x^2)`$ and using the two sides of zero. No bound on the Taylor remainder as $s$ approaches $T$ is used.

Write $\tau(t)=T-t$. By hypothesis there is a finite $A\ge1$ such that

```math
\tau(t)\int_0^t K^4\le A \qquad (0\le t\lt T).
```

Choose a small $l>0$ so $Cl<1/8$ in the scalar inequality. Take $s<T$ close enough to $T$ and then $\delta>0$ small enough that

```math
\tau(s) W(s)\lt l/4,\qquad
 C\left(A^{1/4}\sqrt{\tau(s)}+\delta\sqrt A\right)<1/4,\qquad
 C\delta A\lt l/4 .
```

We claim $`\tau(t) W(t)<l`$ thereafter. Up to a first equality, integration of the scalar inequality and Cauchy–Schwarz give

```math
\tau(t)W(t)
 \le \tau(s)W(s)+Cl^2+
 Cl\left(A^{1/4}\sqrt{\tau(s)}+\delta\sqrt A\right)+C\delta A .
```

Here $`\int_s^t \tau(u)^{-2}\,du\le1/\tau(t)`$, $`\int_s^t K^{2\beta}\le A/\tau(t)`$ and $`\int_s^t K^2\le(\tau(s)A/\tau(t))^{1/2}`$. The strict inequality on the right rules out a first equality.

Keep this $\beta<2$ fixed. On $`h/2\le\tau\le h`$ within the final interval we have $`\int K^4\le 2A/h`$. Hölder's inequality bounds the integrals of $K^\beta$ and $\tau K^{2\beta}$ there by $`C_A h^{1-\beta/2}`$ and $`C_A h^{2-\beta}`$ respectively. Summing the dyadic intervals shows that both are integrable. Multiply the scalar inequality by $\tau$ and differentiate the product. The barrier gives

```math
(\tau W)'\le -(1-Cl)W+Cl(K+\delta K^\beta)+C\delta \tau K^{2\beta}.
```

Integration and nonnegativity of $\tau W$ imply $`\int_s^T W<\infty`$. Finally,

```math
|Hw(0)|\le q+CK\le C_\lambda(W/\delta+K^\beta).
```

The strain criterion gives the asserted smooth continuation.

## Scope and checks

The radius condition is purely geometric if one uses $b$ in place of $r$. The version with $r$ can be stronger when a thin negative arc needs a long stretch of positive vorticity to balance its mass. The proof does not exclude a collapse faster than the square-root scale. With several negative arcs the corrected primitive need not stay nonnegative and the other transitions also enter the strain criterion.

This is a written argument with a self-check, without independent review or Lean verification. The main checks are the two possible locations of the bump relative to $b$, the part of the flux crossing the coordinate cut, the cancellation of $2g+xg'$ in the far field, and taking the time limit at fixed moment order only after the comparison closes. The sharp sign and pressure estimates of Sun are used as cited. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2464) records the source and overlap screen.

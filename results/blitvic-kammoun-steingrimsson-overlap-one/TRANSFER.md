# A positive third-order transfer on every interior interval

[Application to pattern packings](SIX.md) · [Source and checks](SIX-AUDIT.md)

## 1. Criterion

Let $`q`$ be holomorphic on $`S=\{z:0\lt\Re z\lt L\}`$ and real on its real interval. Put

```math
 C_\pm=\frac12\pm\frac{i}{2\sqrt3},\qquad
 Q(x)=\frac5{16}\big(x^{-2}+(L-x)^{-2}\big).
```

Suppose that for $`0\lt x\lt L`$ and $`0\le h\le\min(x,L-x)/\sqrt3`$ we have

```math
 \begin{split}
 |q(x+ih)|&\le Q(x),
 \\ \int_0^h \Re\big((1\pm i/\sqrt3)q(x+iy)\big)\,dy
 &\ge \frac{176}{675}\,h Q(x)
 \quad\text{for each sign}.
 \end{split} \tag{1}
```

In particular $`q(x)>0`$ by letting $`h`$ decrease to zero. The absolute bound also holds at negative heights by reflection.

**Theorem.** Fix $`0\lt u\lt v\lt L`$. For the solution in the right endpoint $`v`$ of

```math
 Y''(v)=q(v)Y(v)+w\int_u^v Y(t)\,dt,\qquad
 Y(u)=0,\quad Y'(u)=1,                                             \tag{2}
```

the sequence $`(3n+1)![w^n]Y(v)`$, $`n\ge0`$, is represented by a finite positive measure on $`[0,(v-u)^3]`$. It has a positive density in the interior and an atom of mass $`v-u`$ at the right endpoint.

We use the scalar reduction and one-insertion formula of [FlareZ123/sniper, Agent 22](https://github.com/FlareZ123/sniper/blob/5c530b143603d633caa805041921b9f0b0d6082b/problems/regular-packing-moment-positivity/im-results/overlap-one-t20-transmutation-agent22.md). We give the details to fix the phases. The new estimate controls the entire solution on two families of vertical segments by its real values. It is uniform even as the ends of the interval approach the edges of the strip.

## 2. One insertion

Define

```math
 F(w,r)=\sum_{n\ge0}\frac{w^n r^{3n+1}}{(3n+1)!}.
```

For $`U\le V`$ in the real interval, $`0\le D\le V-U`$ and $`f`$ holomorphic in the strip, take any primitive $`P`$ of $`f`$. Set

```math
 K_D^{U,V}(f)=\sum_{C\in\{C_+,C_-\}} C^2\big(P(V-CD)-P(U+CD)\big).
                                                                  \tag{3}
```

Then

```math
 \int_U^V F(w,V-t)f(t)F(w,t-U)\,dt
 =\int_0^{V-U}F(w,V-U-D)K_D^{U,V}(f)\,dD.                          \tag{4}
```

Set $`b=V-U`$, $`N=3n+2`$. The coefficient of $`w^n`$ on the left, multiplied by $`(3n+1)!`$, equals

```math
 \frac1{3N}\sum_{\omega^3=1}\omega^{-1}
 \int_U^V \big(b-(1-\omega)(t-U)\big)^N f(t)\,dt .
```

Indeed the sum keeps just the terms with exponent one modulo three on $`t-U`$ in the expansion of $`(V-t+\omega(t-U))^N`$. The term with $`\omega=1`$ contributes $`b^N K_0^{U,V}(f)/N`$. For each other root put $`C=1/(1-\omega)`$. In the variable $`r=b-(1-\omega)(t-U)`$ deform the segment from $`b`$ to $`\omega b`$ through zero. The corresponding segments for $`t`$ stay in the strip. On the second segment write $`r=\omega s`$ and use $`\omega^{N+1}=1`$. The two segments for this root contribute

```math
 \frac{\omega^{-1}C}{3N}
 \int_0^b r^N\big(f(U+C(b-r))-f(V-\overline C(b-r))\big)\,dr .
```

Since $`\omega^{-1}C/3=-C^3`$ and $`\overline C^3=-C^3`$, the sum for these two roots is $`1/N`$ times the integral of $`r^N`$ times the derivative in $`D`$ of (3) at $`D=b-r`$. Including the first term gives exactly the result of integration by parts on the right of (4). The series converge locally uniformly.

## 3. An integral equation in the lost length

Keep $`u`$ fixed. Write $`H(v,d)`$ for the continuous solution

```math
 H(v,d)=K_d^{u,v}(q)+
 \int_0^d K_{d-s}^{u+s,v}\big(q(\cdot)H(\cdot,s)\big)\,ds ,
 \qquad 0\le d\le v-u.                                             \tag{5}
```

Here $`d`$ is the length subtracted from $`v-u`$ in the free solution. Equation (5) also defines $`H(z,d)`$ holomorphically in $`z`$ for $`u+d\lt\Re z\lt L`$, continuously up to $`\Re z=u+d`$. To see this, take $`u+b_0\lt L`$, $`R\ge0`$ and work on

```math
 0\le d\le b_0,\qquad u+d\le\Re z\le u+b_0,\qquad
 |\Im z|\le R+(b_0-d)/(2\sqrt3).
```

In (3) integrate along the straight segment between the two arguments of the primitive. For loss $`s\le d`$ these segments stay in the corresponding domain at $`s`$, with uniformly bounded lengths. Thus the free term is bounded. The integral operator iterated $`m`$ times on a bounded function is bounded in absolute value by a constant times $`A^m d^m/m!`$ for fixed $`A`$. The series converges uniformly, giving holomorphy in the interior, reality on the real axis and uniqueness by the same estimate. Increasing $`b_0,R`$ gives the stated domain. This construction also justifies (4) on the boundary by continuity.

With $`\ell=v-u`$ we have

```math
 Y(v)=F(w,\ell)+\int_0^\ell F(w,\ell-d)H(v,d)\,dd .                 \tag{6}
```

Indeed the free function solves (2) with $`q=0`$, and (2) is equivalent to

```math
 Y(v)=F(w,\ell)+\int_u^v F(w,v-t)q(t)Y(t)\,dt .
```

One can differentiate twice to verify this and use uniqueness of the linear initial value problem. Substituting (6), interchanging bounded integrations and applying (4) on $`[u+s,v]`$ gives (5), with $`d=s+D`$.

Differentiating the upper argument in (3) gives

```math
 \partial_v H(v,d)=
 \sum_{C\in\{C_+,C_-\}} C^2 \left[
 q(v-Cd)+\int_0^d
 q(v-C(d-t))H(v-C(d-t),t)\,dt\right].                             \tag{7}
```

This also holds on the complex domain, with the derivative extending continuously to the stated closed boundaries.

## 4. Comparison along two lines

We show that $`H`$ cannot have a first zero. Fix $`u\lt v`$ and $`0\lt d\le v-u`$. Assume that $`H(z,s)\ge0`$ for real $`u+s\le z\le v`$ and $`0\le s\le d`$. We will get strict positivity at $`(v,d)`$.

In (5) take $`D=d-s`$. The two real parts in (3) and the vertical height are

```math
 x_-(s)=u+(d+s)/2,\qquad x_+(s)=v-(d-s)/2,\qquad
 h_s=(d-s)/(2\sqrt3).
```

For real $`U,V`$ and $`f`$ real on the real interval, integrate in (3) along the real axis between the two real parts, and vertically at each end. For $`U=u+s,V=v`$ this gives

```math
 K_{d-s}^{u+s,v}(f)
 =\frac13\int_{x_-(s)}^{x_+(s)} f(t)\,dt
 +\sum_{\epsilon=\pm1}\frac1{\sqrt3}\int_0^{h_s}
 \Re\big((1+\epsilon i/\sqrt3)f(x_\epsilon(s)+iy)\big)\,dy.          \tag{8}
```

The horizontal contribution in (5) is nonnegative, also for the first term. We estimate each vertical contribution including its share of that term.

Fix either sign and abbreviate $`x(s)=x_\epsilon(s)`$. The segments $`x(s)+iy`$, $`|y|\le h_s`$, are within (1), since both $`x(s)`$ and $`L-x(s)`$ are at least $`(d-s)/2`$. Also $`x(s)\ge u+s`$. Use the two positive measures on $`[0,d]`$

```math
 \begin{split}
 A(ds)&=\delta_0(ds)+H(x(s),s)\,ds,
 \\ B(ds)&=\delta_0(ds)+
 \sup_{|y|\le h_s}|H(x(s)+iy,s)|\,ds .
 \end{split}
```

The atom stands for the free insertion $`K_d^{u,v}(q)`$ in (5). For $`t\le s`$ the argument $`x(s)+iy-C(s-t)`$ in (7) has real part **exactly** $`x(t)`$ and height at most $`h_t`$ in absolute value. As $`|C|^2=1/3`$, vertical integration of (7) gives

```math
 |H(x(s)+iy,s)-H(x(s),s)|
 \le \frac23 |y|\int_{[0,s]} Q(x(t))\,B(dt).                     \tag{9}
```

Set $`W(s)=(d-s)Q(x(s))`$. For both lines we have

```math
 \int_t^d (d-s)^2 Q(x(s))\,ds
 \le C_0(d-t),\qquad C_0=5(1-\log 2).                              \tag{10}
```

In fact $`x(s)\ge(d+s)/2`$ and $`L-x(s)\ge(d-s)/2`$. Bound the integrand by

```math
 \frac54\left(1+\left(\frac{d-s}{d+s}\right)^2\right).
```

This decreases, so its average on the terminal interval is at most its average on $`[0,d]`$, which gives (10).

Use (9) with $`|y|=h_s`$ in the bound for the supremum. Multiplication by $`W(s)`$, integration and (10) give

```math
 \int W\,dB\le\int W\,dA+\frac{C_0}{3\sqrt3}\int W\,dB.             \tag{11}
```

These integrals are finite on each fixed interior interval. In the chosen vertical contribution of (8), first replace $`H(x(s)+iy,s)`$ by $`H(x(s),s)`$. Including the free term, the resulting quantity is at least

```math
 \frac{176}{4050}\int W\,dA                                      \tag{12}
```

by (1). The replacement error is bounded by

```math
 \begin{aligned}
 &\frac49 \int_0^d Q(x(s))\int_0^{h_s} y\,dy
             \int_{[0,s]} Q(x(t))\,B(dt)\,ds
 \\ &=\frac1{54}\int_{[0,d]}Q(x(t))
        \int_t^d (d-s)^2 Q(x(s))\,ds\,B(dt)
 \\ &\le\frac{C_0}{54(1-C_0/(3\sqrt3))}\int W\,dA .
 \end{aligned}                                                     \tag{13}
```

Here the two factors $`2/3`$ are the modulus of the vertical coefficient in (8) and the constant in (9). We used (10) and (11) in the last line. Since $`\log 2>0.693`$ and $`\sqrt3>1.73`$, the multiplier in (13) is below $`0.041`$ and that in (12) exceeds $`0.043`$. The atom gives $`\int W\,dA>0`$. Each vertical contribution is therefore positive.

## 5. Starting the comparison

For real $`v>u`$ we have $`H(v,0)=\frac13\int_u^v q(t)\,dt>0`$. Also, uniformly in $`0\le d\le v-u`$ as $`v\downarrow u`$,

```math
 H(v,d)=(v-u)q(u)/3+O((v-u)^2).
```

Indeed (8) on a constant gives the length times that constant divided by three. The variation of $`q`$ over the small segments is $`O(v-u)`$ by holomorphy. In the integral term of (5) the bounded input is integrated over segments of length $`O(v-u)`$ and over losses of length at most $`v-u`$.

Fix any upper bound $`v_0\lt L`$ on the real endpoint. A nonpositive value with $`v>u`$ on the closed triangle $`u+d\le v\le v_0`$ would have a smallest loss $`d>0`$, by the preceding uniform estimate and compactness. At this loss all real values are still nonnegative by continuity from below at each fixed endpoint. Section 4 excludes a zero there.

Finally (6) represents the required moments by the pushforward under $`r\mapsto r^3`$ of

```math
 \ell\,\delta_\ell(dr)+r H(v,\ell-r)\,dr,\qquad 0\le r\le\ell.
```

This proves the theorem.

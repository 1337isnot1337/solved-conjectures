# Regularity for every odd order above 100

**Theorem.** For every odd $`n\ge101`$ and every set of $`n`$ planar
points of diameter at most two,

```math
\prod_{i\ne j}|z_i-z_j|\le n^n\sec\left(\frac{\pi}{2n}\right)^{n(n-1)}.
```

Equality requires the regular polygon of diameter two, which attains
the bound.

This is a partial resolution of
[Cambie, Decadt, Dong, Hu and Tang, Conjecture 4(i)](https://arxiv.org/pdf/2603.07088).
[Boyang Hu](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf)
proved eventual regularity. We lower the [previous cutoff here](thousand.md)
using the [arclength localization](localization.md) and a joint bound
on transport and gap variation. The latter allows a larger cost from
uneven gaps in the perimeter calculation. All decimal bounds denote
rationals. The [arithmetic check](check_hundred.py) uses fractions.

## 1. Geometry and centering

Take a maximizing configuration and fix any diameter-two completion
$`K`$ of constant width two, as in [the area argument](large-orders.md).
Write $`h=\pi/n`$, $`p=1-1/n`$ and $`R=\sec(h/2)`$. We use $`n\ge100`$
in the estimates, so $`p\ge0.99`$ and $`h\lt0.03142`$.
Use normalized measure $`d\sigma=d\theta/(2\pi)`$ on the circle
and index means $`\langle\cdot\rangle`$. Write $`1+f`$ for the support
function of $`K`$ with its first harmonic removed. Let $`a`$ be the
angular log loss on the arclength mesh of the completion with divisor
$`n^2`$, as in [the localization proof](localization.md).

In this range we have

```math
a\lt0.31 h^2,\qquad
X=\int(f'^2-3f^2)\,d\sigma\lt1.8h^2.
\tag{1}
```

Indeed apply (7) there with $`63/64`$ replaced by $`0.99`$
and $`H_*=0.03142`$. We have $`Y=0.4`$ and can take
$`A_*=1.039`$ since $`X\lt2.2h^2`$. With $`y=a/h^2`$ and $`b=X/h^2`$
the coefficients on the left of both $`y`$ and $`b`$ are positive.
At $`\lambda=0.164`$ the inequality fails for $`0.31\le y\le0.4`$
even with $`b=0`$. At $`\lambda=0.105`$ it fails for
$`0\le y\le0.4`$ with $`b=1.8`$. As there, bound the left side at
the left endpoint and the right at the right endpoint on each interval
of length $`1/1000`$. The check covers all 490 intervals.

Let $`s_j`$ be a successive arclength gap divided by $`2h`$.
By the same gap bound as in the localization proof,

```math
\langle(s-1)^2\rangle\le2na,\qquad
s_j\le1+n\sqrt{2a}\lt3.475,\qquad
\langle s^3\rangle\lt1.34.
```

For the last inequality use
$`s^3=1+3(s-1)+(s+2)(s-1)^2`$ and $`\langle s\rangle=1`$.
By (1), the support estimates and the two triangles for $`f'`$ in
[Section 2 of the area argument](large-orders.md),

```math
\begin{aligned}
\int f'^2\,d\sigma&\le2.7h^2,&
\int f^2\,d\sigma&\le0.3h^2,
\\ \|f\|_\infty&\le\sqrt{2X/3}\lt1.096h,&
\|f'\|_\infty^3&\le\tfrac32\pi(1+1.096h)(2.7h^2)\lt0.236^3 .
\end{aligned}
```

Translate the origin by $`b`$ with $`|b|\le0.4h`$. Use $`H`$ for
the shifted support function and $`r`$ for the radial function.
Both lie between $`1-\delta`$ and $`1+\delta`$ by disk comparison,
where $`\delta=0.0471`$. The origin remains inside the polygon.
Indeed every boundary point of $`K`$ is within $`3.475h`$ of some
vertex, so separation from the vertices by a line through the origin
would contradict $`H\ge1-\delta`$ on the other side.

Put $`q=\log(r/R)`$. The support-to-angle identities in that same
section give

```math
\begin{aligned}
\|q\|_\infty&\le0.05,\qquad
\|q'\|_\infty\le(0.236+0.4h)/(1-\delta)\lt\tau=0.262,
\\ \int q'^2\,d\sigma&=\int (H'/H)^2\,d\sigma
\le\frac{2.78 h^2}{(1-\delta)^2}\lt3.07h^2 .
\end{aligned}
```

Use polar angles $`\theta_j`$ about this origin and set
$`g_j=\theta_{j+1}-\theta_j=2h a_j`$. The derivative of polar angle
in arclength is at most $`1/(1-\delta)`$ almost everywhere. Hence

```math
a_j\le s_j/(1-\delta)\lt3.65,\qquad
\langle a_j^3\rangle\lt1.56.
\tag{2}
```

Let $`U`$ interpolate $`q`$ linearly in the angle between nodes.
We can fix the translation so $`U_1=0`$ with Fourier convention
$`e^{-ik\theta}`$. In detail, by orthogonality, the support area
formula and the polar area formula,

```math
\int(H-1)^2\,d\sigma\le0.38h^2,\qquad
\int(H^2-r^2)\,d\sigma=\int H'^2\,d\sigma\le2.78h^2 .
```

Since $`H\ge r`$, subtracting the two squared deviations shows
$`\int(r-1)^2\,d\sigma\le(0.38+2.78\delta/(1-\delta))h^2`$.
By $`\log R\le0.126 h^2`$ and
$`1-\mathop{\mathrm{area}}(K)/\pi\le4X/3`$, Taylor's bound for
$`(r^2-1)/2-\log r`$ gives

```math
0\le\int(H-1-q)\,d\sigma
\le 1.2 h^2+\tfrac12(1+(1-\delta)^{-2})\int(r-1)^2\,d\sigma
+0.126h^2\lt 1.88h^2 .
```

Here $`1+q\le H`$ pointwise. Use the fixed point argument of that
section with the disk $`|b|\le0.4h`$. The map
$`b\mapsto b+2\int Ue^{i\theta}\,d\sigma`$ takes values of modulus
at most

```math
2\left(1.88h^2+(7.3h/\pi)\sqrt{3.07}\,h\right)\lt0.4h
```

by (2) and the interval Wirtinger inequality. This proves the
centering assertion. The bounds on $`q`$ and its derivative also
hold for $`U`$ by interpolation. In particular
$`D=\int U'^2\,d\sigma\le0.00304`$.

## 2. Transport with a gap term

Write $`\theta_j=2jh+y_j`$ with $`\langle y\rangle=0`$ after rotation.
Let $`A`$ be the angular log loss from [the transport lemma](transport.md)
for these polar angles, with divisor $`n(n-1)`$. In particular, $`A`$ and
the arclength loss $`a`$ refer to different meshes. Use

```math
\begin{aligned}
u_j&=U(\theta_j),\quad G=\sum_k |k|\,|U_k|^2,\quad
V=\sum_{k\ne0}|U_k|^2,
\\ E&=\frac1n\langle(a_j-1)^2\rangle,\qquad A_0=A-0.115 E .
\end{aligned}
```

We have $`E\le2A`$ by [equation (3) of the earlier proof](thousand.md).
We claim

```math
A_0\ge0.77A,\qquad
\langle u\rangle-U_0\le\sqrt{2A_0(G+0.059D)}.
\tag{3}
```

For the image measure $`\nu`$ of the linear angular transport use
the weights

```math
W_k=0.4+0.6e^{-3kh},\qquad
d_k=1-0.4c_k(0)-0.6c_k(3/2),
```

with $`c_k`$ as in the transport proof. We have $`d_1\ge0.26`$,
$`d_2\ge0.13`$ and all $`d_k\ge0`$. Indeed
$`c_1(0)=2\log2\lt1.387`$ and $`c_1(3/2)\le4/13`$ by concavity
of $`s/(s^2+9/4)`$ on $`[0,2]`$. For $`k\ge2`$ use the paired
bound on $`c_k(0)`$ and Jensen on the difference as in that proof,

```math
d_k\ge0.6\frac{9}{4k^2+9}-\frac1{6(k^2-1)} .
```

Consequently, by rounding and the line identity in the transport proof,

```math
\sum_{k\ge1}\frac{W_k}k|\widehat\nu_k|^2
\le p A - \frac2n\sum_{k\ge1}d_k\langle\psi(p_{j,k})\rangle_j,\qquad
\psi(v)=v-1-\log v .
```

Here $`p_{j,k}`$ is the mean of $`k`$ consecutive $`a_j`$.
By superadditivity of $`\psi(\max(1,v))`$ on the nonnegative ray,
the sum after $`2/n`$ is at least the mean of $`F(a_j)`$, where

```math
F(v)=0.26\psi(v)+0.26\psi(\max(1,v/2)).
```

We have $`2F(v)\ge0.115(v-1)^2`$ for $`0\lt v\le3.65`$.
For $`v\le1`$ use $`\psi(v)\ge(v-1)^2/2`$. On $`v>1`$ the ratio
$`F(v)/(v-1)^2`$ is decreasing. Indeed the continuous function
$`(v-1)F'(v)-2F(v)`$ vanishes at one and has derivative
$`-0.26(v-1)^2/v^2`$ before two and
$`1.04/v-0.52/v^2-0.39\le0`$ after two. At the upper endpoint
use $`\log(3.65)\lt1.295`$ and $`\log(3.65/2)\lt0.602`$.
This gives the bound $`A_0`$ for the weighted Fourier sum.

As a function of $`kh`$ the reciprocal $`1/W_k`$ has derivative
at most $`15/8`$ by arithmetic–geometric mean on the two terms
of $`W_k`$. Hence $`1/W_k\le1+(15/8)kh`$ and
$`(15/8)h\lt0.059`$. Apply Fourier Cauchy–Schwarz as in the
transport lemma to prove (3).

## 3. Product and perimeter

Define

```math
B=\frac1{n(n-1)}\sum_{i\ne j}
\frac{(u_i-u_j)^2}{4\sin^2((\theta_i-\theta_j)/2)} .
```

The product comparison from [Section 3 of the area argument](large-orders.md)
gives $`2\langle u\rangle\ge2A-B`$.
We use its perimeter calculation with the following constants,

```math
2U_0+0.932D+0.98V\le0.196 E+0.012\sqrt{AD}.
\tag{4}
```

Indeed the perimeter is at most $`2nR\sin h`$. For an edge put
$`m=(u_j+u_{j+1})/2`$. In twice the perimeter divided by that bound
the derivative term contributes at least
$`2(0.9527)D/(1+\sqrt{1+\tau^2})`$ since $`e^m\ge(1-\delta)/R>0.9527`$.
The other term is the mean of $`2e^m\sin(h a_j)/\sin h`$.
Use $`e^m\ge1+m+0.49m^2`$ and
$`\langle a_j m^2\rangle\ge V-(7.3h)^2 D/12`$ on replacing the
sine ratio by $`a_j`$. These give the coefficients on the left of (4).

For the error of that replacement apply the expansion there. In the
linear term use $`1-h\cot h\le0.335h^2`$ by integrating
$`x\sin x\le x^2`$. Subtract $`e^{U_0}`$ since
$`\langle a_j-1\rangle=0`$. The magnitude of the mean correction
is at most

```math
2(0.335 h^2)\sqrt{2nA}(1+\delta)(1.136)\sqrt D
\le0.012\sqrt{AD}.
```

Here $`\|U-U_0\|_\infty\le\sqrt{\pi^2/3-2}\sqrt D`$ by Fourier
Cauchy–Schwarz and $`U_1=0`$. For the remainder use
$`e^m h/\sin h\le1.048`$. The loss is at most

```math
\frac{1.048 h^2}{3}(3.65+2)n E\le0.196 E .
```

This proves (4).

## 4. Radial contribution

We prove

```math
B\le0.556 G+0.304 V+0.252 D+0.251 A+0.098\sqrt{AD}.
\tag{5}
```

Use the [radial pair argument](radial-pairs.md) with its regularization
length now $`\lambda=3/n`$. We give the estimates that depend on
the length and the bounds on the mesh and function. The variational
identities there hold for all $`\lambda>0`$.

### Short angular intervals

For $`x\ge0`$ and $`v>0`$ we have

```math
\frac1{1+xv^2}\le\frac{2v}{1+x}+2\psi(v).
```

When $`2v^3\ge1`$ the first term suffices. Otherwise the supremum
in $`x`$ of the difference of the two fractions is
$`(1-\sqrt{2v^3})^2/(1-v^2)`$ by differentiation.
Convexity gives $`\sqrt2(v^{3/2}+(1-v)^{3/2})\ge1`$. Thus the
supremum is at most $`2(1-v)^2/(1+v)\le2\psi(v)`$, by the first
term of the log series in $`(1-v)/(1+v)`$.

As in Section 1 of the radial pair argument take $`v=p_{j,k}`$ and
$`x=(2\pi k/n)^2/(6\lambda^2)`$ after Jensen's inequality on the
line kernels. The mean squared slope times $`v`$ is bounded by $`D`$
and each squared slope by $`\tau^2`$. Therefore, in the notation there,

```math
pB-B_\lambda
\le\frac{4D}{n}\sum_{k\ge1}\frac1{1+2\pi^2 k^2/27}
 +2\tau^2 A
\le\frac{5.4D}{n}+2\tau^2 A.
\tag{6}
```

### Harmonic extension

Use $`L^2`$ and $`J`$ from Sections 3 and 4 there. With this choice
of length,

```math
L^2\le A+\frac1n\sum_{k\ge1}\frac1{k(1+3k)^2}\le A+0.081/n.
```

For this series and the one in (6) sum through 16 and bound their
tails by integrating $`1/(9x^3)`$ and $`27/(2\pi^2 x^2)`$ from
16, respectively. Equations (4) and (6) of the radial pair argument
give

```math
\begin{aligned}
B_\lambda
&\le G+2\sqrt2\,L\sqrt{D(D-3G+2V)}+J
\\ &\le G+0.15(D-3G+2V)+\frac{2}{0.15}D(A+0.081/n)+J .
\end{aligned}
```

For $`J`$ split the empirical angular measure minus $`\sigma`$
at $`\nu`$ as in Section 4 there. For $`\nu-\sigma`$ retain
the multiplier of the regularization. By

```math
(1+3k/n)^{-2}\le(1+kh)^{-1}\le(1+e^{-2kh})/2
```

and the original [transport lemma](transport.md), this contribution
to $`\sqrt J`$ is at most $`\tau\sqrt A`$. For the empirical measure
minus $`\nu`$ use the primitive estimate there, giving a contribution
of at most $`\pi\sqrt{D/(\lambda n^2)}\le0.182\sqrt D`$.
Thus

```math
J\le(\tau\sqrt A+0.182\sqrt D)^2 .
```

Combining with (6), inserting $`D\le0.00304`$ in the term multiplying
$`A`$ and dividing by $`p\ge0.99`$ proves (5).

## 5. Eliminating the second harmonic

By the product comparison and (3)–(5),

```math
0.68D+0.676 V-0.556 G+1.745 A_0
\le 2\sqrt{2 A_0(G+0.059D)}+0.126\sqrt{A_0D}.
\tag{7}
```

Indeed $`(2-0.251)A-0.196 E\ge1.745 A_0`$ since
$`1.745(0.115)>0.196`$. The remaining term
$`0.110\sqrt{AD}`$ is at most $`0.126\sqrt{A_0D}`$ by (3).
If $`D=0`$ we obtain $`A=0`$. Suppose $`D>0`$ and put
$`x=G/D`$, $`z=\sqrt{A_0/D}`$. We have $`x\le1/2`$
and $`V/D\le1/4`$ since $`U_1=0`$. Also $`V/D\ge x^2`$
by Cauchy–Schwarz. Since
$`0.68+0.676x^2-0.556x>0.565`$, (7) requires

```math
0.565+1.745z^2
\le \left(2\sqrt{2(x+0.059)}+0.126\right)z
\le2.242z .
\tag{8}
```

This forces $`z\lt0.95`$ and $`\sqrt{A/D}\lt1.1`$.
In particular (5) gives

```math
B\le0.606D+0.251 A+0.098\sqrt{AD}\le1.02D.
\tag{9}
```

We prove $`|U_2|\le0.14\sqrt D`$, with two estimates as in
[Section 3 of the previous cutoff proof](thousand.md).

### Case $`\sqrt D\ge0.013`$

The support function has $`H_2=0`$ and $`H''\le1+\delta`$.
By concavity on each gap after the quadratic correction there,

```math
|U_2|\le-U_0+\frac{1+\delta}{6}\langle a_j g_j^2\rangle
\le-U_0+1.1 h^2 .
```

We used (2) for the last step. By (3), the product comparison and
the first estimate in (9),

```math
\begin{aligned}
-U_0&\le B/2-A+\sqrt{2A_0(G+0.059D)}
\\ &\le0.303D-0.874 A+1.107\sqrt{AD}\le0.66D.
\end{aligned}
```

Use $`\sqrt D\lt0.056`$ for this term and the case assumption on
the other to get

```math
|U_2|/\sqrt D\le0.66(0.056)+1.1(0.03142)^2/0.013\lt0.14.
```

### Case $`0\lt\sqrt D\lt0.013`$

Put $`l=(n-1)/2`$, $`b_j=y_{j+l}-y_j`$ and
$`w_j=u_j+u_{j+l}`$. From the diameter constraint,

```math
w_j\le0.4 b_j^2+0.6 h |b_j|.
```

Indeed for $`|b_j|\le1`$ bound the second derivative of
$`-2\log(\cos((b_j-h)/2)/\cos(h/2))`$ by $`0.8`$ and its
derivative at zero in absolute value by $`0.6h`$. The diameter
constraint bounds $`w_j`$ above by this log expression since the
chord length in these radii is at least
$`2R e^{w_j/2}\cos((b_j-h)/2)`$. For $`|b_j|>1`$ use
$`|u_j|\le0.05`$.

The original transport lemma gives $`\langle y^2\rangle\le2.275 A`$,
so $`\langle b^2\rangle\le9.1 A`$. With $`u_2^*`$ the second
Fourier coefficient in the vertex index,

```math
\begin{aligned}
2\cos h\,|u_2^*|&\le\langle |w|\rangle
=2\langle(w_j)_+\rangle-2\langle u\rangle
\\ &\le5.28 A+0.115\sqrt A+B.
\end{aligned}
```

Here we again used the product comparison. The comparison of the
uniform and polar interpolants at the end of Section 3 of the previous
cutoff proof gives

```math
|U_2|\le |u_2^*|+\sqrt{2(1+h)DA}.
```

Use (9) and $`\sqrt{A/D}\lt1.1`$. We obtain

```math
\frac{|U_2|}{\sqrt D}
\le0.501\left((5.28(1.1)^2+1.02)(0.013)+0.115(1.1)\right)
 +1.44(1.1)(0.013)\lt0.14 .
```

### Conclusion

In both cases the remaining frequencies give

```math
x\le\frac13+\frac{4|U_2|^2}{3D}\lt0.36 .
```

But then the middle expression of (8) is at most $`1.958z`$,
and $`1.958^2\lt4(1.745)(0.565)`$. Thus (8) is impossible.
We have $`D=A=0`$, so $`U`$ is constant and $`E=0`$ makes
all polar gaps equal. The diameter is two by maximality. This proves
the theorem.

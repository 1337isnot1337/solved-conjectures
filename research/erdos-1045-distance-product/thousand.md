# The diameter product for every odd order above 1,000

**Partial resolution of [Cambie, Decadt, Dong, Hu and Tang, Conjecture 4(i)](https://arxiv.org/pdf/2603.07088).**
For odd $`n\ge1001`$ and $`n`$ planar points of diameter at most two,

```math
\prod_{i\ne j}|z_i-z_j|\le n^n\sec(\pi/(2n))^{n(n-1)} .
```

Equality holds precisely for a regular polygon of diameter two.
[Boyang Hu](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf)
established eventual regularity with cutoff $`2^{100\,000\,000}`$.
The [first effective reduction here](large-orders.md) used $`100\,000`$.
This proof adds an upper bound on angular gaps by polynomial
interpolation and an estimate for the radial part by
[harmonic extension](radial-pairs.md).

The proof uses Sections 1–3 of the [earlier argument](large-orders.md)
with constants changed explicitly below, and the [angular transport
lemma](transport.md). No assumption on a relative minimum gap is needed.
All decimals in bounds are exact rationals.

## 1. Geometry at the lower cutoff

Fix an odd $`n\ge1000`$, put $`h=\pi/n`$, $`R=\sec(h/2)`$ and consider a
maximizing configuration. As in Section 1 of the earlier argument, the
points are vertices of their convex hull $`P`$, the perimeter satisfies
$`L(P)\le 2nR\sin h`$, and the leading coefficient $`c`$ of the exterior
map of the outer parallel body of radius $`1/n`$ satisfies
$`1\le c\le1+1/n`$. The area calculation there gives

```math
n\left(1-\frac{\mathop{\mathrm{area}}(P)}{\pi}\right)
\le(2\sqrt{1+1/n}+1/\sqrt n)^2+2+1/n<6.2 .
```

Take a diameter-two completion $`K`$, with support function $`H_0=1+f`$
having zero first harmonic, as in Section 2 there. Its width is two,
all vertices are on its boundary, and $`f`$ has only odd frequencies
of absolute value at least three. Write $`d\sigma=d\theta/(2\pi)`$ and
use the support area identity and the two triangles for the derivative
in that section. Now

```math
\begin{aligned}
n\int f'^2\,d\sigma&\le 6.975,& n\int f^2\,d\sigma&\le0.775,
\\ \|f\|_\infty&\le\sqrt{3.1/n}<0.056,&
\|f''\|_\infty&\le1.056,
\\ \|f'\|_\infty^3&\le \tfrac32\pi(1.056)(6.975)/n<0.327^3 .
\end{aligned}
```

Translate the origin by any $`b`$ with $`|b|\le0.7/\sqrt n`$. The new
support function $`H`$ and radial function $`r`$ of $`K`$ lie in
$`[0.922,1.078]`$ by disk comparison, since
$`(\sqrt{3.1}+0.7)/\sqrt n<0.078`$. The origin stays inside $`P`$ by the
area bound. Let $`q=\log(r/R)`$. The support-to-angle calculation in
Section 2 of the earlier proof gives

```math
\begin{aligned}
\|q\|_\infty&\le0.082,
&\|q'\|_\infty&\le(0.327+0.7/\sqrt n)/0.922<0.38,
\\ \int q'^2\,d\sigma&\le
\frac{6.975+0.245}{0.922^2 n}<\frac{8.6}{n}.
\end{aligned} \tag{1}
```

### A bound for the largest gap

For a vertex $`z_j`$ take the Lagrange polynomial that is one there
and zero at the other vertices. Its absolute value on $`K`$ is at most
one, since replacing $`z_j`$ by any point in $`K`$ preserves the diameter
constraint and cannot improve the product. Thus every polynomial $`p`$
of degree at most $`n-1`$ satisfies

```math
|p(z)|\le\sum_j |p(z_j)|\qquad(z\in K).
```

Let $`z`$ be the boundary point on the angular bisector of a gap $`g`$
between consecutive vertices. Choose $`w\in K`$ at distance two from $`z`$.
Put $`\xi(x)=(x-w)/(z-w)`$ and $`m=1+\lfloor(n-1)/7\rfloor`$. Use

```math
p(x)=\left(\frac{1+\xi(x)+\cdots+\xi(x)^{m-1}}{m}\right)^7.
```

This polynomial has the required degree, is one at $`z`$ and has modulus
at most $`(4/(m|x-z|))^7`$ elsewhere in $`K`$ by the geometric series.
Consequently some vertex is within $`4n^{1/7}/m`$ of $`z`$. All vertices
are at distance at least $`2(0.922)\sin(g/4)`$ by their angular separation.
Since $`m\ge n/7`$ and $`g<\pi`$,

```math
\sin(g/4)\le(14/0.922)n^{-6/7},
\qquad g<0.165. \tag{2}
```

### Centering

The following mean estimate improves the crude radial bound for this
purpose. We have $`\int(H-1)^2\,d\sigma\le1.02/n`$ by orthogonality.
Since $`H\ge r`$,

```math
\int(H^2-r^2)\,d\sigma
= \int H^2\,d\sigma-\mathop{\mathrm{area}}(K)/\pi
\le 7.22/n.
```

Subtracting the two squares of deviations from one now gives

```math
n\int(r-1)^2\,d\sigma\le1.02+(0.078/0.922)(7.22).
```

On the radial interval, $`(r^2-1)/2-\log r\le1.09(r-1)^2`$
by Taylor's formula. Hence $`1+q\le H`$ and

```math
n\int(H-1-q)\,d\sigma
\le3.1+1.09(1.02+(0.078/0.922)(7.22))+n h^2<5.
```

Let $`U`$ be the linear interpolant of $`q`$ on the angular intervals
between the vertices. The same fixed point argument as in Section 2
of the earlier proof applies on this smaller disk of centers. Indeed
by (1), (2) and the interval Wirtinger inequality the image is within

```math
2\left(5/n+(0.165/\pi)\sqrt{8.6/n}\right)<0.7/\sqrt n
```

of zero. Fix a center with $`U_1=0`$. We use $`U_k`$ for the continuous
Fourier coefficients with $`e^{-ik\theta}`$. The estimates in (1) hold
for $`U`$ since slopes are averages.

## 2. The two necessary inequalities

Write $`\theta_j=2jh+y_j`$ for the lifted angles with $`\langle y\rangle=0`$,
where brackets denote an index mean. Set $`u_j=U(\theta_j)`$,
$`g_j=\theta_{j+1}-\theta_j=2ha_j`$. Use $`A`$ from the
[transport lemma](transport.md), and $`B,D,G,V`$ from the
[radial pair bound](radial-pairs.md).

We can use the slightly sharper gap estimate

```math
\langle(a-1)^2\rangle\le2n A. \tag{3}
```

Indeed the function $`F`$ near the end of the transport proof satisfies
$`F(a)\ge(a-1)^2/4`$ for $`a\ge1`$. On $`m\lt a\lt m+1`$ with $`m\ge1`$,
direct differentiation gives

```math
F'(a)-(a-1)/2=\frac{(a-m)(1-(a-m))}{2a}\ge0 .
```

This suffices by continuity and $`F(1)=0`$. The estimate for $`a\le1`$
in that proof already has coefficient $`1/2`$. We also use
$`\langle y^2\rangle\le2.03 A`$ and
$`\langle u\rangle\le U_0+\sqrt{2A(G+hD)}`$.

The product comparison from Section 3 of the earlier proof gives
$`2\langle u\rangle\ge2A-B`$. We claim that the perimeter comparison
now gives

```math
2U_0+0.88D+0.96V\le0.21A. \tag{4}
```

Here are the changed estimates, with $`m=(u_j+u_{j+1})/2`$ and $`t=ha_j`$.
The derivative term in twice the normalized perimeter contributes at
least $`2(0.921)D/(1+\sqrt{1+0.38^2})`$ since $`e^m\ge0.922/R>0.921`$.
In the other term $`e^m\ge1+m+0.48m^2`$ by Taylor's formula, and
$`\langle a m^2\rangle\ge V-(0.165)^2D/12`$.

Expand $`\sin(ha)/\sin h`$ as in Section 3 there. The linear correction
after multiplication by $`2e^m`$ has mean of magnitude at most

```math
2h^2\sqrt{2nA}\,(1.078)(\pi/\sqrt3)\sqrt D
\le0.001(A+D).
```

For the remainder use $`e^m h/\sin h\le1.079`$ and (3). The loss in the
mean is at most

```math
\frac{1.079h^2}{3}(0.165/(2h)+2)\,2nA\le0.204 A .
```

These give (4) after rounding down the coefficient of $`D`$.
Combining the product, transport and perimeter bounds gives

```math
0.88D+0.96V+1.79A\le B+2\sqrt{2A(G+hD)}.
```

The hypotheses of the radial pair bound hold by (1) and centering, so

```math
B\le0.402(G+V)+0.25 D+0.41A. \tag{5}
```

It follows that

```math
0.63D+0.558V-0.402G+1.38A\le2\sqrt{2A(G+hD)}. \tag{6}
```

## 3. Removing the second harmonic

If $`D=0`$, then $`G=V=0`$ and (6) forces $`A=0`$. Suppose $`D>0`$.
Since the first harmonic is zero, $`G\le D/2`$ and $`V\le D/4`$.
In particular (5) implies $`B\le0.552D+0.41 A`$.
Set $`z=\sqrt{A/D}`$. From (6) we have
$`1.38 z^2\le2\sqrt{1+2h}\,z`$, so $`z<1.5`$.
We prove

```math
|U_2|\le0.11\sqrt D. \tag{7}
```

### When $`D\ge10^{-7}`$

The support function $`H`$ about the chosen center satisfies
$`H''\le 2-H\le1.078`$ and has no second harmonic by constant width.
On a gap $`[\theta_j,\theta_{j+1}]`$ we have $`u_j\le H(\theta_j)-1`$
and the corresponding inequality at the other endpoint. Thus

```math
U(\theta)\le H(\theta)-1+
\frac{1.078}{2}(\theta-\theta_j)(\theta_{j+1}-\theta).
```

Indeed the right side is concave. Using the mean and bounding the
positive part of $`U-H+1`$ gives

```math
|U_2|\le\int |U-H+1|\,d\sigma
\le -U_0+\frac{1.078}{6}\langle a g^2\rangle .
```

Since $`a^3=1+3(a-1)+(a+2)(a-1)^2`$, by (2) and (3),

```math
\langle a g^2\rangle\le4h^2+4\pi(0.165+4h)A .
```

The last term after multiplication by $`1.078/6`$ is at most $`0.41 A`$.
By the product and transport estimates,

```math
\begin{aligned}
|U_2|&\le B/2-A+\sqrt{2A(G+hD)}+0.41A+0.72h^2
\\ &\le 0.276D-0.385A+1.004\sqrt{AD}+0.72h^2
\\ &\le 0.931D+0.72h^2.
\end{aligned}
```

For the last step maximize the quadratic in $`\sqrt A`$.
Divide by $`\sqrt D`$, using $`\sqrt D<0.093`$ on the first term and
$`\sqrt D\ge\sqrt{10^{-7}}`$ on the second. This gives (7).

### When $`0\lt D<10^{-7}`$

We need a bound with no additive $`h^2`$ term. Put $`l=(n-1)/2`$,
$`x_j=y_{j+l}-y_j`$ and $`w_j=u_j+u_{j+l}`$. As in Section 5 of the earlier
proof, the diameter inequality yields

```math
w_j\le -2\log\frac{\cos((x_j-h)/2)}{\cos(h/2)}
\le0.4 x_j^2+0.6 h |x_j|
\quad (|x_j|\le1).
```

The second derivative on this interval is below $`0.8`$. For $`|x_j|>1`$
the polynomial bound holds by $`|u_j|\le0.082`$.
Since $`\langle x^2\rangle\le 8.12 A`$, we obtain
$`\langle(w_j)_+\rangle\le3.25A+0.006\sqrt A`$.
Let $`u_2^*`$ be the second discrete Fourier coefficient in the vertex
index. Then

```math
2\cos h\, |u_2^*|\le 2\langle(w_j)_+\rangle-2\langle u\rangle
\le4.5 A+B+0.012\sqrt A.
```

For a comparison with the continuous coefficient let $`T`$ be the angle
map from the transport lemma, $`Y=T-\mathop{\mathrm{id}}`$ and $`W=U\circ T`$.
Since $`W`$ is the linear interpolant of the $`u_j`$ on the uniform grid,
integration of the triangular basis gives
$`W_2=(\sin(2h)/(2h))^2u_2^*`$. Integrating by parts and changing
variables in the integral for $`U_2`$ yields

```math
\begin{aligned}
|W_2-U_2|&\le\int |U'(T)|T' |Y|\,d\sigma
\\ &\le\sqrt{D\int Y^2 T'\,d\sigma}
\le\sqrt{2(1+h)DA}.
\end{aligned}
```

We used $`|e^{-2it}-e^{-2is}|\le2|t-s|`$ and the displacement moment
identity in the transport proof. Hence

```math
\frac{|U_2|}{\sqrt D}
\le0.501\left((4.91 z^2+0.552)\sqrt D+0.012z\right)
+\sqrt{2(1+h)}z\sqrt D<0.02
```

by $`z<1.5`$. This completes (7).

## 4. Conclusion

Put $`X=G/D`$. By (7) and the absence of the first harmonic,

```math
X\le1/3+(4/3)|U_2|^2/D\le0.35 .
```

Also $`V/D\ge X^2`$ by Cauchy–Schwarz. Divide (6) by $`D`$ and optimize
the right side minus $`1.38z^2`$ over $`z`$. This requires

```math
0.63+0.558 X^2-0.402 X\le\frac{2(X+h)}{1.38}.
```

On $`[0,0.35]`$ the left side is decreasing and exceeds $`0.55`$. The
right side is increasing and below $`0.512`$ there. This is impossible.
Thus $`D=A=0`$. By (3) all the gaps are equal, and all radii are equal
since $`U`$ is constant. The regular comparison attains the diameter
bound, proving both maximality and uniqueness in the claimed range.

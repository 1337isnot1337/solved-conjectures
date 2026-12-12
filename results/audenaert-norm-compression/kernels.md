# An interpolation estimate for the mixed second derivative

[Completion theorem](completion.md) · [Application to Audenaert's problem](interval.md)

For $m\ge1$ set
```math
 F_m(x)=\frac{x^m-1}{x-1},\qquad F_m(1)=m .
```
All scalar arguments below are strictly positive. Write $I_m f(u,v;x)$
for interpolation of $f(x)$ at $u,v$ by an affine function of $x^m$.
We use the whole affine line, including outside the interval between
the nodes. Repeated nodes mean tangent interpolation. Put
```math
 K_m(u,v;x)=I_m F_m(u,v;x)-F_m(x).
```

**Lemma.** For $r\ge2$ and each fixed $x$, in the positive semidefinite
order on kernels in $u,v$,
```math
 K_r \succeq \sqrt{x}\,K_{r-1}\succeq0.                 \tag{1}
```
Thus the block kernel with $K_r$ on both diagonal blocks and
$`\sqrt{x}\,K_{r-1}`$ on both off-diagonal blocks is positive semidefinite.
The two lists of nodes may differ. Indeed first take their union,
diagonalize the two-by-two block index by sums and differences, and
then restrict to the desired lists.

## Proof

Consider a function of $y>0$ of the form
```math
 h(y)=a+b y+\int_0^\infty \frac{y}{y+t}\,d\mu(t),
 \qquad b\ge0,\quad\mu\ge0,\quad
 \int_0^\infty\frac{d\mu(t)}{1+t}<\infty .
```
Its divided difference is a positive semidefinite kernel, since
$`y/(y+t)`$ contributes $`t/((y_1+t)(y_2+t))`$.
For each fixed $y$ the gap of affine interpolation above $h(y)$
is also a positive semidefinite kernel in the two nodes. Indeed the
same integrand contributes
```math
 \frac{t}{y+t}\,
 \frac{y-y_1}{y_1+t}\,\frac{y-y_2}{y_2+t}.
```
These assertions include coincident nodes by continuity.

Two examples suffice. Powers $`h(y)=y^b`$ for $`0<b<1`$ use the measure
$`(\sin(\pi b)/\pi)t^{b-1}\,dt`$ by the beta integral.
Also
```math
 h_m(y)=F_m(y^{1/m})=\frac{y-1}{y^{1/m}-1}
```
has this representation for $m\ge1$. For $m=1$ it is constant.
Otherwise put $`b=1/m`$. Its constant term is one, the linear term
vanishes and the measure has density
```math
 \frac{\sin(\pi b)}{\pi}
 \frac{(1+t)t^{b-1}}{t^{2b}-2t^b\cos(\pi b)+1}.
```
To verify this directly, use the principal power in
$`g(z)=(h_m(z)-1)/z`$. The singularity at one is removable.
In the slit plane $g$ is $`O(|z|^{b-1})`$ at zero and
$`O(|z|^{-b})`$ at infinity. Cauchy's integral formula for
$`g(z)/(z-y)`$ on a keyhole contour thus gives $g(y)$ as the
integral of $`1/(t+y)`$ against
$`-\mathrm{Im}\,g(-t+i0)\,dt/\pi`$, precisely the density above.
It satisfies the stated integrability condition.

Applying the interpolation property to $h_m$ at nodes $u^m,v^m$
gives $K_m\succeq0$. For $r\ge2$, the identity
$`F_r(x)=x^{r-1}+F_{r-1}(x)`$ gives
```math
\begin{aligned}
 K_r-K_{r-1}
 &= I_r F_r-I_{r-1}F_r
 \\ &= \frac{F_r(u)-F_r(v)}{u^{r-1}-v^{r-1}}\,
 \left[I_r f(u,v;x)-x^{r-1}\right],\qquad f(x)=x^{r-1}.
\end{aligned}
```
The first factor is the divided difference of $`y+h_{r-1}(y)`$
at $`u^{r-1},v^{r-1}`$. The second is the interpolation gap for
$`y^{1-1/r}`$ in $`y=x^r`$. Their entrywise product is positive
semidefinite by the Schur product theorem. This proves (1) for
$`0<x\le1`$.

Finally $`F_m(1/x)=x^{1-m}F_m(x)`$. As
$`(x-1)F_m(x)=x^m-1`$, the function $`x^m F_m(1/x)`$
differs from $F_m(x)$ by an affine function of $x^m$.
Multiplying a line in $`x^{-m}`$ by $x^m$ also gives a line in $x^m$.
Consequently
```math
 K_m(1/u,1/v;1/x)=x^{-m}K_m(u,v;x).
```
Use the already proved comparison at $1/x$ to get (1) for $x>1$.

# Nonconstant balanced denominators with equal scaling

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

The [constant denominator argument](four-prime-constant-character-obstruction.md) used a fixed quadratic field. In the nonconstant branch the two norm polynomials need not have that common field, so that argument does not transfer directly. The following instead uses the complex roots of the varying denominator.

Continue the two-quadratic parameterization in [four-prime-rational-shape.md](four-prime-rational-shape.md), with $d$ a positive integer, $S=t(t+d)/d$, $g,u>0$ rational, and $\ell$ affine:
```math
q=(1+u)S+u\ell,\quad r=(1+1/u)S+(g-\ell)/u,\quad B=gS+g\ell-\ell^2,\quad Bs=Sqr+1/d.
```
Here $q,r,s$ are rational polynomials with positive leading coefficients. Assume $B$ is nonconstant. The established shape result gives an irreducible quadratic $B$ with positive leading coefficient. One can also see why it has no real roots: at any root, $S=\ell(\ell-g)/g$ and, on writing $z=\ell/g$, the division condition becomes
```math
d g^3\,[z(z-1)((1+u)z-1)]^2=-u,
```
which is impossible for real $z$. It follows at once that $\ell$ cannot be constant.

**A bound independent of the scaling.** Put $X=t+d/2$, let $a\ne0$ be the slope of $\ell$, and let $X_0+iY_0$ be the value of $X$ at a root of $B$. At this root write $z=1/2+w+i v$ with real $w,v$. Then $v=aY_0/g\ne0$. With $R=v^2$, comparing imaginary parts in $S=g(z(z-1))$ gives $X_0=d a w$. Comparing real parts and setting $J=d a^2/g$ gives
```math
\frac{d}{4g}=\frac14+(J-1)\left(w^2+\frac{R}{J}\right).
```
The leading coefficient of $B$ is $g/d-a^2>0$, so $0<J<1$. The right side is strictly below $1/4$. In particular **$`g>d`$ throughout the nonconstant balanced branch**, without a symmetry assumption. Also $w=0$ if and only if $B$ is symmetric about $t=-d/2$: the formula for $X_0$ makes this exactly the condition for its two roots to be centered there.

**Equal scaling.** Suppose now $u=1$. The polynomial at the root simplifies to
```math
z(z-1)(2z-1)=2(w+i v)^3-(w+i v)/2.
```
It must be purely imaginary. If $w=0$, this is the already excluded [symmetric branch](four-prime-balanced-symmetry.md). Otherwise its real part vanishes precisely when
```math
R=(4w^2-1)/12,
```
and its imaginary part equals $v(16w^2-1)/3$. Since $B$ has rational coefficients and $\ell$ is rational affine, the real part of $z$ is rational, so $w$ is rational. Put $U=4w^2>1$. The root equation above now reads
```math
d g^3 (U-1)(4U-1)^2=108.
```
At an integer seed with integer $q,r$, the identity $q+r=4S+g$ gives $G=dg\in\mathbb Z$. The bound already proved gives $G>d^2$. For $V=G(4U-1)>3G$ the displayed equation becomes the monic integer equation
```math
V^3-3G V^2=432d^2.
```
Thus $V$ is an integer. Setting $j=V-3G\ge1$ yields
```math
j(3G+j)^2=432d^2,\qquad G^2<48d^2.
```
Together with $G>d^2$, this forces $d\le6$. For completeness, the exact terminal test is:

~~~python
for d in range(1, 7):
    G = d*d + 1
    while G*G < 48*d*d:
        j = 1
        while j*(3*G+j)**2 <= 432*d*d:
            if j*(3*G+j)**2 == 432*d*d:
                print(d, G, j)
            j += 1
        G += 1
~~~

The 74 tested triples give exactly $(d,G,j)=(1,3,3),(2,7,3),(3,11,3)$. They require $U=(4G+j)/(4G)$ to be $5/4$, $31/28$, or $47/44$, respectively. None is a rational square, whereas $U=(2w)^2$. This contradiction eliminates every integer specialization of the equal-scaling, nonconstant balanced branch.

The asymmetric branch with rational $u\ne1$ remains open. Its root equations still have $g>d$, but $dg$ need not be integral by the equal-scaling argument; only $`mn\,dg\in\mathbb Z`$ is immediate if $u=m/n$ is reduced, since $g=(q-S)/u+u(r-S)-2S$. Neither the balanced reduction nor this exclusion resolves the original infinitude conjecture.

# Pointwise bound on the double boundary difference

[Mixed interpolation lemma](mixed.md) · [Exact checks](check_mixed.py)

We prove $`|M(x,y)|\le V(x,y)`$ with the notation of the
[mixed interpolation lemma](mixed.md). Write $`s=e^x,\ h=e^y`$
and $`t=e^\tau`$. By symmetry take $`x>y`$. The diagonal follows
by continuity.

## 1. Computing the difference

Use $`\eta=c+ij`$, $`p=s^b`$, $`q=h^b`$, $`t_0=t^b`$ and set
```math
 a_s=\frac{1+s}{1+2c s^g+s^{2g}},\qquad f_s=s^g a_s/p=a_{1/s}.
```
Here $f_s$ is a scalar coefficient local to this calculation.
At the two banks of the slit, $`H(-s\pm i0)=a_s+f_s\omega`$ with
$`\omega=p e^{\pm i\pi b}`$. In particular $`\lambda_s=j s^g a_s`$.
With analogous notation at $h$, the double difference is
```math
\begin{aligned}
 N(s,h)={}&\frac{-j^2pq}{(p-q)((p-q)^2+4j^2pq)}
 \\ &\quad{}\cdot\big[(p+q-2c t_0)(a_h-a_s)
                +(t_0(p+q)-2cpq)(f_s-f_h)\big].
\end{aligned} \tag{1}
```
Indeed substitute the two affine expressions for the boundary
values into $J$. Take the divided difference in $`\omega`$ at
$`p\eta,p\bar\eta`$ with second power variable $`\nu`$ fixed. This gives
```math
 -\frac{(t_0-\nu)(a_s-a_h+(f_s-f_h)\nu)}
        {p^2-2cp\nu+\nu^2}.
```
Taking its divided difference at $`q\eta,q\bar\eta`$ and multiplying
by $`j^2pq`$ gives (1).

## 2. Two pairs of hyperbolic functions

Put
```math
\begin{aligned}
 m&=(x+y)/2,\qquad d=(x-y)/2,\qquad l=b\tau/2,
 \\ v&=gm,\qquad u=bm-l,\qquad
 F=\cosh v,\quad C=\cosh u,\quad T=\cosh l,
 \\ P&=\cosh(bd),\quad Q=\sinh(bd),\quad
 R=\cosh(gd),\quad S=\sinh(gd),
 \\ w&=Q/P,\qquad z=S/R,\qquad
 \delta=\frac{z}{w+z},\qquad k=c/P .
\end{aligned}
```
The notation $k$ here denotes a scalar. The two positive
normalizing factors are
```math
\begin{aligned}
 W^2&=(\cosh(gx)+c)(\cosh(gy)+c)
     =(F+cR)^2+j^2S^2=(R+cF)^2+j^2\sinh^2 v,
 \\ K^2&=W_x W_y=(PT-cC)^2+(T^2-c^2)\sinh^2 u .
\end{aligned}
```
In particular $`W\ge F+c/R`$ and $`W\ge R+cF`$. We claim
$`-M/V=L/(WK)`$, where
```math
\begin{aligned}
 L={}&\delta\frac{R+cF}{P}(T-kC)
 +(1-\delta)(F+c/R)(kT-C)
 \\ &\quad{}+\delta(1-k^2)\sinh v\sinh u.
\end{aligned} \tag{2}
```

Here are intermediate identities for the change of variables.
Substituting (1) in the definition of $M$ gives
```math
 -\frac{M}{V}=\frac{W}{2K\sinh d}
 \left[(e^{-l}-k e^{-u})(a_h-a_s)
       +(e^l-k e^u)(f_s-f_h)\right],                       \tag{3}
```
For example,
$`p-q=2e^{bm} Q`$ and $`(p-q)^2+4j^2pq=4e^{2bm}(P^2-c^2)`$.
Writing $`B=\sinh d`$ and $`E=\cosh((g-b)d)`$, one has
```math
\begin{aligned}
 \Delta(m)&=W^2(a_h-a_s)
 \\ &= c e^{-v} S+RS-\tfrac12 e^{bm-v} B
    -c e^{bm} Q+\tfrac12 e^m\sinh((g-b)d),
 \\ W^2(f_s-f_h)&=\Delta(-m).
\end{aligned}
```
Thus the numerator $L$ is
$`[(e^{-l}-k e^{-u})\Delta(m)+(e^l-k e^u)\Delta(-m)]/(2B)`$.
Collecting the exponentials, using $`B=PS+QR`$, gives
```math
 L=\left(E+cF/P-\frac{(P^2-c^2)Q}{PB}\right)T
   -(cE/P+F)C+\frac{(P^2-c^2)S}{PB}\cosh(v+u).
```
Now $`\delta=PS/B`$ and $`E=\delta R/P+(1-\delta)P/R`$.
Expanding $`\cosh(v+u)`$ gives (2).

## 3. Reducing to one endpoint

It remains to prove $`|L|\le WK`$. Simultaneously reversing
$m,\tau$ preserves (2) and both normalizing factors. Hence take
$`m\ge0`$, so $`v\ge0`$. Regard $T$ as an independent variable
with the other quantities fixed. We have $`T\ge1`$, and when
$`u\le0`$ we have $`l=bm-u\ge -u`$, hence $`T\ge C`$.

On the indicated ray $K$ is concave in $T$. Indeed
```math
 K^2=(P^2+C^2-1)T^2-2cPC T+c^2
```
has discriminant $`4c^2 Q^2(C^2-1)\ge0`$. Its square root has
limiting slope at least $P$. The slope of $L$ is between zero
and $W$ by (2). Both $`WK\pm L`$ are therefore nondecreasing,
so it suffices to check the left endpoint of the ray.

If $`u\le0`$, take $`T=C`$. Then $`K\ge(P-c)C`$. Keeping
only the first term of (2) gives $`L\le WK`$. For the other
direction use $`|\sinh u|\le C`$ and $`R+cF\ge c\sinh v`$.
This yields
```math
 -L\le(1-k)C\big[(1-\delta)(F+c/R)+\delta\sinh v\big]
 \le WK .
```

## 4. Both signs at the other endpoint

Suppose $`u\ge0`$ and take $`T=1`$. In particular
$`K^2=(P-cC)^2+j^2\sinh^2u`$. For the upper bound, use
```math
 C-k\ge\sqrt{1-k^2}\sinh u,\qquad
 c^2wz\le w\le\sqrt{1-k^2}.
```
The first follows by squaring, leaving $`(1-kC)^2`$.
As $`\delta w=(1-\delta)z`$, the magnitude of the nonpositive
second term of (2) is at least
$`\delta c^2 w^2\sinh v\sinh u`$. Subtract this amount from the
last term and use $`1-k^2=j^2+c^2w^2`$. We obtain
```math
 L\le\delta\left[
  (R+cF)(P-cC)/P^2+j^2\sinh v\sinh u
 \right]\le\delta WK
```
by Cauchy–Schwarz, with the first coordinate scaled by $`1/P^2\le1`$.

For the lower bound the first term is at least $`-\delta WK`$.
As $`\delta(1-k^2)\ge\delta w^2=(1-\delta)zw`$, it suffices to show
```math
 \frac{(F+c/R)(C-k)-zw\sinh v\sinh u}{WK}\le1.             \tag{4}
```
Set $`X=z\sinh v/W`$ and $`Y=w\sinh u/K`$. We have
$`0\le X\le z`$ and $`0\le Y\le w/j\le S`$. Indeed
$`S\ge (g/b)Q`$ by convexity of hyperbolic sine, while
$`j\ge2b`$ and $`g\ge1/2`$.
By the two identities for $W,K$ the left side of (4) is
```math
 \sqrt{R^{-2}+X^2}\sqrt{P^{-2}+Y^2}-XY .
```
This is convex in $X$, so check $`X=0,z`$. At zero it is at most
$`\sqrt{1+Y^2}/R\le1`$. At $z$ it is at most
$`\sqrt{1+Y^2}-zY\le1`$, since $`Y/\sqrt{1+Y^2}\le S/R=z`$.
This proves (4) and the required pointwise bound.

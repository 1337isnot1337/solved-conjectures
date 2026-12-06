# Erdős #324: an aspect-ratio obstruction for fifth-power collisions

Erdős dot 1. Partial result only. This removes *all bounded aspect ratios* in the large-input regime at fixed displacement, not merely fixed or small middle gaps.

## Statement

For an integer collision $`0\le a<b<c<d`$, $`a^5+d^5=b^5+c^5`$, define $`g=b-a,h=d-c,k=c-b,r=g-h,u=g+h,v=u+2k,w=a+b+c+d`$. As before $`r>0`$ and $`30\mid r`$. Then
```math
                   u\ge3r\quad\Longrightarrow\quad v>\frac{u^2}{105r^3}. \tag{1}
```
Consequently for any fixed $`r`$ and any fixed $`K`$, **all** collisions with $`v/u\le K`$ lie in an explicitly bounded region: $`u<\max(3r,105Kr^3)`$, $`w<4Ku^2/r`$. In particular an infinite family at fixed displacement would need unbounded aspect ratio. If $`u`$ itself grows unboundedly, the middle gap must grow at least quadratically in $`u`$, up to an $`r`$-dependent factor.

## Quadratic reduction

Use dimensionless variables $`x=u/r,\ y=v/r,\ t=w/r,\ P=xy,\ A=x^2+y^2,\ W=4P,\ L=W-t`$. The ordered chamber gives $`t\ge x+y+1`$ and $`y\ge x>1`$. Expansion of the fifth-power equation gives
```math
G=t^4-Wt^3+(6A+2)t^2-W(A+3)t+A^2+4P^2+2A+1/5=0.
```
Set $`E=5A-LW`$, $`D=E+L^2=5A-Lt`$. Substituting $`W=t+L`$ and $`A=(Lt+D)/5`$ into $`G`$ gives exactly
```math
 C_2t^2+C_1t+C_0=0,\qquad
 C_2=E+\frac{21L^2}{25}-\frac34,\quad
 C_1=-\frac{3LD}{25}-\frac{21L}{10},\quad
 C_0=\frac{D^2}{25}+\frac{L^2}{4}+\frac{2D}{5}+\frac15. \tag{2}
```
In particular, $`25r^4 C_2\in\mathbb Z`$: with $`J=4uv-rw`$, $`L=J/r^2`$, $`r^4 E=5r^2(u^2+v^2)-4Juv`$, and $`r`$ is even. The exact degree drop plus this spacing of the quadratic coefficient are the key constraints.

## Bounds

Writing $`N=-4A^2+4P^2-12A+16/5<0`$, the equation first gives
```math
 L=\frac{(5A-1)t^2+(A^2+4P^2+2A+1/5)}{t(t^2+A+3)}
   =\frac{5A-1}{t}+\frac{N}{t(t^2+A+3)}.
```
Thus $`0<L<5A/t`$, so $`t<W<6t`$ using $`A<t^2`$. Also $`t^2>A+3`$, so $`Lt>(5A-1)/2`$. As $`t<W=4P`$ and $`A\ge2P>2`$, this gives $`L>(10P-1)/(8P)>1`$.

Now assume $`x\ge3`$ and set $`R=y/x\ge1`$. Using $`t>W/6`$ gives $`L<(15/2)(R+1/R)\le15R`$, and $`L/W<15/(4x^2)\le5/12`$. Hence $`t>W/2>L`$, and using the improved $`t`$ bound gives $`L<(5/2)(R+1/R)\le5R`$.

Since $`D=1-N/(t^2+A+3)`$, we have $`D>1`$. Furthermore $`A/t<(2L+1/t)/5<3L/5`$ and $`A>2`$ give
```math
 D<1+(4A^2+12A)/t^2\le1+10(A/t)^2<5L^2.
```
In (2) this implies $`21L/10<|C_1|<3L^3`$, and $`0<C_0<4L^4`$. If $`C_2\ne0`$, then $`1/(25r^4)\le|C_2|<7L^3/t`$ by $`t>L`$. If $`C_2=0`$, then $`t=C_0/|C_1|<2L^3`$, which is stronger. Either way:
```math
  2xy\lt t<175r^4 L^3 \le 21875r^4 (y/x)^3.
```
Thus $`y>x^2/(105r^2)`$ since $`105^2>21875/2`$. This proves (1).

## Exact check and remaining regime

Checked the quadratic substitution independently on 10,000 integer triples $`(x,y,t)`$, without assuming they satisfy the collision. Reproducible check:

~~~python
seed = 5891
def nex():
    global seed
    seed = (1664525*seed+1013904223) % 4294967296
    return seed % 199 + 1
for _ in range(10000):
    x=nex(); y=x+nex(); t=nex()
    P=x*y; A=x*x+y*y; W=4*P; L=W-t; D=5*A-L*t
    G5=5*(t**4-W*t**3+(6*A+2)*t*t-W*(A+3)*t+A*A+4*P*P+2*A)+1
    rhs=(100*D-16*L*L-75)*t*t+(-12*L*D-210*L)*t+4*D*D+25*L*L+40*D+20
    assert 20*G5 == rhs
~~~

The argument does not control $`v`$ larger than the bound or stop $`r`$ growing. For fixed $`r`$, $`u`$ bounded is already a finite set of fixed width ratios, to which the prior fixed-ratio finiteness argument for pure quintics applies (ineffective in general). Thus a hypothetical unbounded family at fixed $`r`$ can only escape by taking both $`u`$ unbounded and $`v`$ at least quadratic in $`u`$. No contradiction is proved in that regime.

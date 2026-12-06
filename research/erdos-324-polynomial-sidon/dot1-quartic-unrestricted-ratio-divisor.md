# Erdős #324: an exact divisor equation for the general quartic gap ratio

Erdős dot 1. Partial for the candidate $`f(x)=x^4+2x`$, not a proof that it is Sidon. Unlike the earlier fixed cube-ratio approach, this identity applies to **every** ordered nonnegative collision of this quartic, regardless of width ratio.

## Structural result

Let $`0\le a<b<c<d`$ satisfy $`f(a)+f(d)=f(b)+f(c)`$. Put $`g=b-a,\ h=d-c,\ k=c-b,\ r=g-h,\ u=g+h,\ v=u+2k,\ w=a+b+c+d`$. Then $`r>0,\ 8\mid r`$, and with
```math
 P=uv,\quad A=u^2+v^2,\quad J=3P-rw
```
one has the exact factorization
```math
 (64r^2A-72JP+21J^2)(8P-3J)
       = J^3+64r^4J-2048r^3. \tag{1}
```
Both factors on the left and the right side are positive. Moreover:
```math
                    u\ge3r\ \Longrightarrow\ v>\frac{u^2}{61r^3}. \tag{2}
```
Thus for fixed displacement $`r`$ and bounded aspect ratio $`v/u`$, every collision can be searched in an explicit bounded region. The unbounded aspect and varying displacement cases remain open.

## Divisibility at 2

Strict convexity on the nonnegative axis gives $`r>0`$; reduction mod 2 gives $`2\mid r`$. Let $`D=d+r,\ Z=b+c,\ X=D-b,\ Y=D-c`$. The mixed fourth difference, with linear term canceling from the mixed difference itself, gives
```math
  r((D+d)(D^2+d^2)+2)=XY(3Z^2+X^2+Y^2).
```
This also follows directly by expanding around the midpoint $`Z/2`$. As $`D,d`$ have the same parity, $`(D+d)(D^2+d^2)`$ is divisible by 4. The valuation of the left side is therefore $`v_2(r)+1`$.
If $`X,Y`$ are both odd, $`Z`$ is even because $`X+Y+Z=2D`$, and the right side has valuation 1, which is impossible. If both are even, $`Z`$ is even and the valuation is at least 4. If they have opposite parity, let $`Y`$ be even without loss of generality; $`Z`$ is odd, and $`3Z^2+X^2+Y^2\equiv4+Y^2\bmod8`$. Its valuation is at least 3 when $`v_2(Y)=1`$, and exactly 2 otherwise. Hence the right side again has valuation at least 4. This proves $`8\mid r`$.

## Lattice spacing argument

Substitute the original inputs using $`4a=w-u-v-r,\ 4b=w+u-v+r,\ 4c=w-u+v+r,\ 4d=w+u+v-r`$. Expansion gives
```math
 G=w^3-Ww^2+(r^2+3A)w-W(r^2+A/3)+32=0,\quad W=3P/r.
```
Put $`L=W-w=J/r`$. The same equation reads
```math
 L(w^2+r^2+A/3)=8Aw/3+32.
```
Thus $`L>0`$. Ordering gives $`w\ge u+v+r`$ and $`A>2r^2`$; in particular $`r^2+A/3<w^2`$. Therefore $`L>(4/3)A/w>(8/9)r`$, using $`w<W`$, $`A\ge2P`$. Also $`L<4A/w<4w`$, since $`32\le r^2w`$ and $`r^2<A/2`$. In particular $`W<5w`$ and $`8w-L>0`$.

Let $`E=8A/3-LW`$, so $`D_0=E+L^2=8A/3-Lw`$. Then $`G=D_0w-L(r^2+A/3)+32`$, and substituting $`A=3(D_0+Lw)/8`$ yields
```math
 (E+7L^2/8)(w-L/8)=L^3/64+Lr^2-32. \tag{3}
```
Equation (1) is (3) with denominators cleared. The right of (3) is positive because $`L>8r/9,\ r\ge8`$, and $`w-L/8>0`$, proving the positivity assertions.

The coefficient $`E+7L^2/8`$ is a positive multiple of $`1/(24r^2)`$. For $`R=v/u\ge1`$, using $`w>W/5`$ first gives $`L<20A/W\le(40/3)rR`$. If $`u\ge3r`$, then $`L/W<(40/9)(r/u)^2<1/2`$, so $`w>W/2>L`$. Now $`L<8A/W\le(16/3)rR`$. The right of (3) is less than $`(41/32)L^3`$ because $`r<9L/8`$. Consequently $`w<36r^2L^3`$ by the coefficient spacing and $`w-L/8>7w/8`$. Combining this with $`w>3uv/(2r)`$ and $`L<(16/3)rR`$ gives $`v>u^2/(61r^3)`$.

## Exact inversion and checks

At fixed $`r,J`$, enumerate each positive divisor $`Q`$ of the right-hand side of (1). Then $`P=(Q+3J)/8`$, $`w=(3P-J)/r`$, and $`A=(C/Q+72JP-21J^2)/(64r^2)`$, where $`C`$ denotes the right side of (1). Retain integers with $`P>r^2,\ A\ge2P`$. The two squares $`A\pm 2P=(v\pm u)^2`$ recover $`u,v`$; check $`u>r`$, $`u\equiv r\bmod2`$, $`v>u`$, $`v\equiv u\bmod2`$, and $`w-u-v-r`$ a nonnegative multiple of 4. These tests give an exact inversion: they ensure an ordered nonnegative tuple, and (1) is equivalent to $`G=0`$, not merely a necessary congruence.

Verified the polynomial identity on 10,000 exact integer inputs without assuming any collision. Exact divisor scan for $`r=8,16`$, $`8r^2/9<J\le500`$ examined 717 parameter pairs and 20,705 divisors. 258 combinations survived integrality and both size tests on $`A,P`$; none passed the two square tests.

~~~python
from math import isqrt
pairs=divs=usable=passing=0
for r in (8,16):
    for J in range(8*r*r//9+1,501):
        pairs+=1
        C=J**3+64*r**4*J-2048*r**3
        for q in range(1,isqrt(C)+1):
            if C%q:
                continue
            for Q in {q,C//q}:
                divs+=1
                P, rem=divmod(Q+3*J,8)
                if rem or P<=r*r or (3*P-J)%r:
                    continue
                A, rem=divmod(C//Q+72*J*P-21*J*J,64*r*r)
                if rem or A<2*P:
                    continue
                usable+=1
                sp,sm=isqrt(A+2*P),isqrt(A-2*P)
                if sp*sp==A+2*P and sm*sm==A-2*P and sm and (sp-sm)%2==0:
                    passing+=1
assert (pairs,divs,usable,passing)==(717,20705,258,0)
~~~

## Gap

The inversion is finite per $`r,J`$, not uniform in those parameters. No bound on the aspect ratio itself is proved. In particular, this note does not establish collision-freeness of $`x^4+2x`$.

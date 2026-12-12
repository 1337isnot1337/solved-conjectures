# Linear growth of dyadic trace variation for Salem numbers below two

Fix a dyadic integer $`q\ge4`$. There are Salem numbers $`3/2<\lambda<2`$ of unbounded degree for which the signed trace variation at index $`q`$ is at least a positive constant times the degree. More generally, the same linear bound holds simultaneously at every index in any prescribed finite dyadic list, with constants depending on the list. There is a single sequence tending to two from below on which the variation diverges at every fixed dyadic index. This leaves open the behavior on a sequence tending to one. [Definition of the signed variation and its implication for a Salem gap](a-uniform-spectral-gap-for-positive-integral-moment-measures.md#a-necessary-variation-bound-for-every-salem-number).

## An irreducible Salem family

Take $`L`$ divisible by twice every dyadic index under consideration. Let $`l\ge3`$ be odd with $`\gcd(l+1,L-1)=1`$. Infinitely many such integers satisfy $`l\equiv1\bmod 2(L-1)`$. Set

```math
 A=L/2,\qquad M=Al,\qquad d=M-A+1,\qquad n=2d=L(l-1)+2,
```

and form the monic reciprocal polynomial

```math
 S(X)=X^n+1-2X\sum_{j=0}^{l-1}(-X^L)^j .
```

Its only root of unity is one. In fact if $`S(\zeta)=0`$ for a root of unity, then $`(1+\zeta^n)/2`$ is an algebraic integer. If $`\zeta^n\ne1`$ every conjugate of this integer has absolute value strictly below one, so its norm vanishes and $`\zeta^n=-1`$. The case $`\zeta^L=-1`$ is impossible since the sum equals $`l`$ there. Otherwise use

```math
 (1+X^L)S(X)=(1+X^n)(1+X^L)-2X(1+X^{Ll}).
```

When $`\zeta^n=1`$ this identity gives $`(\zeta-1)(\zeta^{L-1}-1)=0`$. Since $`\gcd(n,L-1)=\gcd(l+1,L-1)=1`$, it gives $`\zeta=1`$. When $`\zeta^n=-1`$ it gives $`\zeta^{Ll}=-1`$ and hence $`\zeta^{L-2}=1`$. But $`n`$ is even, and $`L-2\equiv2\bmod4`$, so a root of order dividing $`L-2`$ cannot have $`n`$th power $`-1`$. Finally $`S(1)=0`$ and reciprocity gives $`S'(1)=d S(1)=0`$.

For real $`\phi`$ the circular normalization is

```math
 e^{-id\phi}S(e^{i\phi})
   =2\cos(d\phi)-2\frac{\cos(M\phi)}{\cos(A\phi)} .
```

At the zeros of the denominator this identity is understood by continuity. Consider $`f(\phi)=\cos(A\phi)\cos(d\phi)-\cos(M\phi)`$. At the successive points $`j\pi/M`$, $`1\le j\le M`$, its signs alternate strictly. Equality would require $`|\cos(A\phi)|=1`$ and would give a root of unity of $`S`$ different from one. Therefore $`f`$ has at least $`M-1`$ distinct zeros on $`(0,\pi)`$. At most $`A`$ of them are zeros of $`\cos(A\phi)`$. This gives $`d-2`$ distinct compact inverse pairs for $`S`$, in addition to the two roots counted at one.

For fixed $`L`$ and all sufficiently large $`l`$ there is a real root $`\lambda`$ between $`3/2`$ and two. Indeed

```math
 (1+X^L)S(X)
   = X^n\big(1+X^{L-1}(X-2)\big)+(1+X^L-2X).
```

The factor multiplying $`X^n`$ in this expression evaluated at $`3/2`$ is negative, while at two both summands are positive. Reciprocity supplies $`\lambda^{-1}`$. The roots already listed exhaust degree $`2d`$. Any irreducible factor other than the one containing $`\lambda`$ has all roots in the closed unit disk and is cyclotomic by Kronecker's theorem. Consequently $`P=S/(X-1)^2`$ is the irreducible Salem polynomial of $`\lambda`$.

## The powered traces near an interior point

For any monic reciprocal polynomial $`T`$ of even degree, let $`Q_j^T`$ be the monic polynomial of the traces of the $`j`$th powers, with one root for each inverse pair counted with multiplicity. The two removed roots at one give $`Q_j^S(t)=(t-2)Q_j^P(t)`$ for every $`j`$. In particular the ratio $`W=Q_q^P/Q_{q/2}^P`$ can be computed using $`S`$.

Write $`C_j(z+z^{-1})=z^j+z^{-j}`$. For $`j=q/2,q`$ and $`t=2\cos\theta`$ set

```math
 D_j(\theta)=\frac{2\cos(M\theta/j)}{\cos(A\theta/j)},\qquad
 E_j(\theta)=C_j(D_j(\theta))-2\cos(d\theta).
```

Then $`W(2\cos\theta)=E_q(\theta)/E_{q/2}(\theta)`$. Indeed take the product of $`S(e^{i(\theta+2\pi h)/j})`$ for $`0\le h<j`$ and divide by $`e^{id\theta}`$. This gives the powered trace polynomial since the product of the $`S`$ values is the monic polynomial of all $`j`$th-powered roots evaluated at $`e^{i\theta}`$. The product of the phase factors in the circular normalization contributes the sign $`(-1)^{d(j-1)}`$. The quotient of cosines takes the same value at all the lifts since $`j`$ divides $`A,M`$. Also $`d\equiv1\bmod j`$, so the remaining cosines are a full set of roots of $`C_j(Y)-2\cos(d\theta)`$. Both $`j`$ are even and the signs are identical. The displayed ratio follows wherever its terms are defined.

Set $`\theta_0=\pi q/(2A)`$, which lies strictly between zero and $`\pi`$. Write $`u=M\theta/q`$. Near $`\theta_0`$ one has

```math
 D_{q/2}(\theta)=\frac{2\cos(2u)}{\cos(2A\theta/q)},\qquad
 d\theta=qu-(A-1)\theta .
```

With $`u`$ regarded modulo $`2\pi`$, the denominator $`E_{q/2}`$ therefore differs by $`o(1)`$ from

```math
              2\big(\cos(qu)-\cos(qu+\theta_0)\big)
```

as $`\theta\to\theta_0`$, uniformly in $`u`$ and $`l`$ for fixed $`L,q`$. This uses $`C_{q/2}(-2\cos(2u))=2\cos(qu)`$ because $`q/2`$ is even, and $`A\theta_0=\pi q/2`$ is a multiple of $`2\pi`$.

For $`q=4`$ choose a short fixed phase interval $`J`$ around $`u=\pi/(2q)`$ modulo $`2\pi`$. For $`q\ge8`$ use $`u=-\pi/(2q)`$ instead. On this interval $`|\cos u|`$ is bounded below, and the last display has a fixed nonzero sign, positive in the first case and negative in the second. The window

```math
 \theta_0+\frac{2\pi q}{M}\le\theta\le
 \theta_0+\frac{4\pi q}{M}
```

sweeps one full period of $`u`$. Its part above $`J`$ has length $`q|J|/M`$. There $`E_{q/2}`$ is uniformly bounded and bounded away from zero for all large $`l`$. On the same part, $`|\cos(A\theta/q)|=O_{L,q}(M^{-1})`$, so $`|D_q|\gg_{L,q}M`$. The monic polynomial $`C_q`$ has even degree. It follows that $`E_q\gg_{L,q}M^q`$ and that $`|W|\gg_{L,q}M^q`$ with the prescribed sign.

## The absolute jump on that window

On the compact interval the signed measure has density $`\mathop{\mathrm{Im}}H(t+i0)/(2\pi)`$, where $`H(z)=\sqrt{z^2-4}\,W(z)^{2/q}`$ with branches normalized at infinity. Away from roots and poles its absolute numerator is

```math
 |\mathop{\mathrm{Im}}H(t+i0)|
   =\sqrt{4-t^2}\,|W(t)|^{2/q}
       \left|\cos\left(\frac{2\pi B(t)}q\right)\right|.
```

Here $`B(t)`$ is the count through $`t`$ for denominator roots minus numerator roots. The parity of $`B(t)`$ determines the sign of $`W(t)`$. For $`q=4`$ the chosen positive sign gives an even count and cosine of absolute value one. For $`q\ge8`$ the chosen negative sign gives an odd count. A zero of the cosine would require $`B(t)\equiv q/4\bmod(q/2)`$, an even residue. The absolute cosine is therefore at least $`\sin(2\pi/q)`$. Both $`\sqrt{4-t^2}`$ and $`|dt/d\theta|`$ are bounded below on the window since $`0<\theta_0<\pi`$. Integrating the bound $`\gg_{L,q}M^2`$ over its selected subintervals of total length $`\gg_{L,q}M^{-1}`$ yields

```math
 \frac1{2\pi}\int_{\mathbb R}|\mathop{\mathrm{Im}}H(t+i0)|\,dt
      \gg_{L,q} M\gg \deg P .
```

This growth already occurs inside the compact interval.

## The discrepancy stays bounded at each scale

For these same examples the denominator count minus the numerator count satisfies $`|B(t)|\le3q`$ everywhere, independently of $`L,l`$. Indeed the root count for $`f`$ is exact. Its zeros in the $`M-1`$ successive open cells between $`j\pi/M`$ and $`(j+1)\pi/M`$, $`1\le j<M`$, consist of all $`d-2`$ compact angles of $`P`$ and the $`A`$ equally spaced midpoints $`(r+1/2)\pi/A`$, $`0\le r<A`$. The two sets are disjoint because the midpoints give roots of unity different from one. Adding one dummy point in $`(0,\pi/M)`$ gives exactly one point per cell in the full $`M`$-cell partition.

On the union of $`k`$ disjoint intervals in $`[0,\pi]`$, the count in this full grid differs from $`M`$ times normalized length by at most $`2k`$, since only endpoint cells contribute any error. The midpoint grid has corresponding error at most $`k`$, by counting integers in each interval after translation and scaling. Removing the dummy changes the count by at most one. For $`-2<t<2`$ and even $`j`$, the set of angles $`\phi\in[0,\pi]`$ with $`2\cos(j\phi)\le t`$ consists of $`j/2`$ intervals whose total normalized length is $`1-\arccos(t/2)/\pi`$, independent of $`j`$. The powered compact count therefore differs from $`(M-A)(1-\arccos(t/2)/\pi)`$ by at most $`3j/2+1`$. Subtracting the counts for $`j=q/2,q`$ gives $`|B(t)|\le9q/4+2\le3q`$. Outside the compact interval only the two ordered exterior traces can contribute and the absolute count is at most one. Thus a degree-independent bound of order $`q`$ on the discrepancy is compatible with linear growth of the signed variation.

## One sequence for all fixed dyadic indices

For a single sequence covering every fixed dyadic index, take $`L=2^{a+1}`$ and choose $`l`$ successively large in the stated progression so that all variations for $`4\le q\le2^a`$ dyadic exceed $`a`$. The degree can also be taken increasing. The root equation gives

```math
 2-\lambda=\lambda^{1-L}+
      (1+\lambda^L-2\lambda)\lambda^{1-L-n}
      \le \lambda^{1-L}+2\lambda^{1-n}.
```

Since $`\lambda>3/2`$ and $`L,n\to\infty`$, the houses tend to two from below.

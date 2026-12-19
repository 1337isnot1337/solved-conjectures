# A sharp perimeter bound with nonuniform angular gaps

This is a sufficient condition, with no assertion yet that every diameter
maximizer satisfies it. It uses the perimeter approach and Fourier modes
of [Boyang Hu](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf),
especially his Sections 4–5. Here we work directly in log radius and angle.
The estimates below include all $`n\ge4`$ and do not assume the complex
edge error bound $`1/4000`$ from his quantitative localization.

## Statement

Order $`n\ge4`$ points by their arguments about an origin. Translate to this
origin, scale the geometric mean of their radii to one, and rotate so that

```math
z_j=\exp(u_j+i(2jh+y_j)),\qquad h=\pi/n,\qquad
\langle u\rangle=\langle y\rangle=0.
```

Here the brackets denote the mean over $`j=0,\ldots,n-1`$.
Take real lifted arguments so that $`u,y`$ extend periodically, and set
$`g_j=2h+y_{j+1}-y_j`$ including the closing gap. Suppose

```math
\begin{aligned}
\sum_j u_j e^{2ijh}&=0,&
|u_j|&\le 1/10,
\\ |g_j-2h|&\le 0.03(2h),&
|u_{j+1}-u_j|&\le 0.3g_j.
\end{aligned}
```

The first condition is a restriction on the choice of origin. The other
three bounds are simultaneous. Let $`P`$ be the length of the polygonal
tour and $`N=n(n-1)`$. Then

```math
\Delta=\prod_{i\ne j}|z_i-z_j|
\le n^n \left(\frac{P}{2n\sin h}\right)^N.
```

Equality requires a regular polygon. The inequality is invariant under
the initial similarity. For points in convex position in boundary order
and of diameter at most two, Reinhardt's bound replaces the parenthesis
by $`\sec(h/2)`$, which is sharp for odd $`n`$.

All terminating decimals in this proof denote exact rationals.

## Pair energy

Write $`\widehat f_k=\langle f_j e^{-2ijkh}\rangle`$ for real periodic data.
Define

```math
G(f)=\frac{1}{n(n-1)}\sum_{i\ne j}
\frac{(f_i-f_j)^2}{4\sin^2((i-j)h)}
=\sum_{k=1}^{n-1} L_k|\widehat f_k|^2,\qquad
L_k=\frac{k(n-k)}{n-1}.
```

The equality follows by Parseval. Indeed,
$`\sin^2(kmh)/\sin^2(mh)`$ is the squared modulus of the sum of the first
$`k`$ powers of $`e^{2imh}`$. Summing over $`m=0,\ldots,n-1`$ gives $`nk`$.
The zero term is $`k^2`$.

Let $`E=N^{-1}\log(\Delta/n^n)`$. For a pair, lift the forward half-angle as
$`t=s+w`$ where $`s=mh`$, $`1\le m\le n-1`$, and $`w=(y_{j+m}-y_j)/2`$.
Put $`d=(u_{j+m}-u_j)/2`$. After removing the mean log radius of the
two endpoints, the logarithm of the distance relative to the corresponding
regular chord is

```math
\log\frac{\sin t}{\sin s}
+\frac12\log\left(1+\frac{\sinh^2 d}{\sin^2 t}\right).
```

The removed terms sum to zero. The reference product is $`n^n`$ by the
roots-of-unity identity. For the second term use

```math
\log(1+\lambda\sinh^2 d)\le
\lambda\log(1+\sinh^2 d)=2\lambda\log\cosh d\le\lambda d^2
\quad (\lambda\ge1).
```

The first inequality follows from concavity of the logarithm, and the
last one follows by integration of $`\tanh d\le d`$ for $`d\ge0`$ and symmetry.

For the first term, $`|w|\le 0.03\min(s,\pi-s)`$ by summing the gap condition
in both directions. For $`0\le v\le1`$ this gives

```math
(1-0.03v)\sin s\le \sin(s+vw)\le(1+0.03v)\sin s.
```

For the lower bound use concavity between $`s`$ and each endpoint of
$`[0,\pi]`$. For the upper bound use the tangent at $`s`$ and
$`\min(s,\pi-s)|\cot s|\le1`$. Thus the negative second derivative of
$`\log\sin`$ at $`s+vw`$ is at least $`(1-0.06v)/\sin^2 s`$.
Taylor's integral formula and $`\int_0^1(1-v)(1-0.06v)\,dv=0.49`$ give

```math
\log\frac{\sin t}{\sin s}\le w\cot s-0.49\frac{w^2}{\sin^2 s}.
```

The linear terms cancel for each $`m`$. Taking ordered means yields

```math
2E\le (0.97)^{-2}G(u)-0.98G(y).
```

## Perimeter

Use the abbreviations

```math
m_j=\frac{u_{j+1}+u_j}{2},\quad d_j=\frac{u_{j+1}-u_j}{2},
\quad w_j=\frac{y_{j+1}-y_j}{2},\quad t_j=h+w_j,\quad
D=\frac{\langle d^2\rangle}{\sin^2 h}.
```

Write $`\ell=P/(2n\sin h)`$. We claim

```math
2(\ell-1)\ge
 0.93\langle m^2\rangle +0.85D
 +2\cot h\,\langle m w\rangle -1.15\langle w^2\rangle .
```

Indeed the length ratio for a side is
$`e^m\sqrt{\sin^2 t+\sinh^2 d}/\sin h`$ with the index suppressed.
For the part $`e^m\sin t/\sin h`$ use

```math
\frac{\sin t}{\sin h}\ge 1+w\cot h-\tfrac12(1.03)w^2,
\qquad
e^m\ge 1+m+\tfrac12(1-0.1/3)m^2.
```

Apply the sine estimate to the $`1+m`$ term, using $`0.9\le1+m\le1.1`$.
Apply $`\sin t/\sin h\ge0.97`$ to the positive quadratic remainder.
Averaging removes the linear terms. The two resulting coefficients work
since $`0.97(1-0.1/3)>0.93`$ and $`1.1(1.03)<1.15`$.

For the extra length, $`\sinh^2 d\ge d^2`$ and rationalization give

```math
\frac{e^m}{\sin h}\left(\sqrt{\sin^2 t+\sinh^2 d}-\sin t\right)
\ge
\frac{e^{-0.1}d^2}{\sin h\left(\sqrt{\sin^2 t+d^2}+\sin t\right)}
\ge 0.425\,\frac{d^2}{\sin^2 h}.
```

For the last inequality use $`h\le\pi/4`$, $`\sin h/h>0.9`$,
$`|d|\le0.309h`$, $`\sin t\le1.03\sin h`$, and $`e^{-0.1}>0.904`$.
This proves the claim. In particular $`\ell>0.996`$, since
$`|\cot h\,m w|\le0.003`$ and $`|w|\le0.03\pi/4`$.

## Reduction to two by two matrices

If $`\Delta\ge n^n\ell^N`$, then $`e^E\ge\ell`$. We have
$`G(u)\le D`$. In fact the Fourier multiplier of $`D`$ is
$`a_k=\sin^2(kh)/\sin^2 h`$. By symmetry it suffices to consider
$`1\le k\le n/2`$. We have $`a_1=L_1=1`$ and $`a_2=4\cos^2 h\ge 2\ge L_2`$.
For $`k\ge3`$, $`a_k\ge 4k^2/\pi^2\ge k\ge L_k`$. Consequently

```math
E\le \frac{(0.309/0.9)^2}{2(0.97)^2}<0.063.
```

In $`e^E-1=\eta E`$ the factor $`\eta=\int_0^1 e^{vE}\,dv`$ is between
$`0.996`$ and $`1.033`$. For the lower bound use $`e^E\ge\ell>0.996`$.
For the upper bound integrate the exponential series at $`E=0.063`$,
bounding the tail from degree two by a geometric series of ratio
$`0.063/4`$. Therefore

```math
2(\ell-1)\le 2\eta E\le 1.10G(u)-0.97G(y).
```

Subtract this upper bound from the perimeter lower bound and apply
Parseval. Since the multipliers for the two endpoint means and half
differences have absolute values $`|\cos(kh)|`$ and $`|\sin(kh)|`$,
the resulting difference is bounded below by

```math
\sum_{k=1}^{n-1}\left(
 A_k|\widehat u_k|^2-2B_k|\widehat u_k||\widehat y_k|
 + C_k|\widehat y_k|^2\right)
```

with

```math
\begin{aligned}
A_k&=0.93\cos^2(kh)+0.85a_k-1.10L_k,
\\ B_k&=\cot h\,|\cos(kh)\sin(kh)|,
\\ C_k&=0.97 L_k-1.15\sin^2(kh).
\end{aligned}
```

We prove below that $`C_k>0`$ always and $`A_kC_k>B_k^2`$ except possibly
for $`k=1,n-1`$. Those two radial coefficients vanish by hypothesis. The
sum, which must be nonpositive, then forces both sequences to vanish.
The regular polygon attains equality.

## Positivity for every order

By symmetry only $`k\le n/2`$ is needed. We have $`C_1>0`$ since
$`\sin^2 h\le1/2`$. For $`k\ge2`$ use $`L_k\ge4/3`$.

### Frequency two

Put $`x=1/(n-1)`$ and $`r=\sin^2 h`$. Then
$`10^4(A_2 C_2-B_2^2)`$ equals

```math
\begin{aligned}
H(x,r)={}&(213+220x-712r+372r^2)
\\ &\quad\cdot(194-194x-460r+460r^2)
\\ &-40000(1-r)^2(1-2r)^2.
\end{aligned}
```

It is concave in $`x`$, and separately concave in $`r`$ on
$`0\le x\le1/3`$, $`0\le r\le1/2`$. Indeed

```math
H_{rr}=-44664+58064x-111840r+133440r^2<0.
```

For $`n\ge7`$, it suffices to test the corners of
$`[0,1/6]\times[0,1/4]`$. Each value exceeds 360.
For $`n=6`$ the pair is $`(1/5,1/4)`$, with value greater than 1400.
For $`n=5`$ take $`x=1/4`$ and test both endpoints of $`[1/4,0.36]`$,
which contains $`(5-\sqrt5)/8`$. Both values exceed 1000.
For $`n=4`$ the value at $`(1/3,1/2)`$ exceeds 330.

### Higher frequencies

It is enough to prove

```math
1.10\frac{L_k}{a_k}+\frac{\cos^2(kh)}{C_k}<0.85.
```

Indeed $`B_k^2=a_k\cos^2 h\cos^2(kh)`$.
For $`v=k/n`$ set $`f(v)=(1-v)(\pi v/\sin(\pi v))^2`$. Then

```math
\frac{L_k}{a_k}\le\frac{n}{k(n-1)} f(v).
```

The function $`\log f`$ is convex on $`[0,1/2]`$, by continuity at zero
and by the sine product, since

```math
(\log f)''=-\frac{1}{(1-v)^2}
+2\sum_{j\in\mathbb Z\setminus\{0\}}\frac{1}{(v-j)^2}>0.
```

Hence $`f\le\pi^2/8`$ there, and $`f\le1`$ on $`[0,0.3]`$ using
$`\sin(3\pi/10)=(1+\sqrt5)/4`$. Furthermore
$`\cos^2(kh)/C_k\le1/(0.97L_k)`$ because $`0.97L_k>1.15`$.

- If $`k\ge4`$, then $`n\ge8`$ and $`L_k\ge16/7`$. The two terms sum to
  at most $`1.10\pi^2/28+7/(0.97\cdot16)<0.85`$.
- For $`k=3`$ and $`n\ge10`$ use $`L_k\ge7/3`$ and $`v\le0.3`$.
  The sum is at most $`1.10\cdot10/27+3/(0.97\cdot7)<0.85`$.
- For $`k=3`$ and $`7\le n\le9`$ use $`L_k\ge2`$ and $`\cos^2(kh)\le1/4`$.
  The sum is at most $`1.10\cdot7\pi^2/144+1/(4\cdot0.79)<0.85`$.
- For $`k=3`$ and $`n=6`$ the sum is $`0.495`$.

This completes the positivity proof. No floating-point search is used.

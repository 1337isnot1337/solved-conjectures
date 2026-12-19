# Comparing chords on a nonuniform circular mesh

This note proves an upper bound on the mean squared relative chord
length of a parametrized curve. The comparison circle can be sampled
on an arbitrary mesh. The estimate uses an energy integral in the
disk, followed by a calculation with power sums. We apply it to
[the arclengths of diameter maximizers](localization.md).

## Notation

Let $`n\ge3`$ and $`w_j=e^{it_j}`$ be distinct, with the $`t_j`$ increasing
over one period and $`t_{j+n}=t_j+2\pi`$. Write

```math
p=1-1/n,\qquad h=\pi/n,\qquad
d\sigma=\frac{dt}{2\pi},\qquad \mu=\frac1n\sum_j\delta_{t_j},
\qquad m_k=\int e^{ikt}\,d\mu.
```

Define the angular loss $`a`$ with the diagonal included in the divisor,

```math
a=\frac{n\log n-\sum_{i\ne j}\log|w_i-w_j|}{n^2}.
```

This equals $`pA`$ in the [angular transport estimate](transport.md).
In particular it is nonnegative. For vector data $`U`$ on the circle put

```math
B(U)=\frac{1}{n^2}\sum_{i\ne j}
\frac{|U(t_i)-U(t_j)|^2}{|w_i-w_j|^2}.
```

Here we use $`B`$ with divisor $`n^2`$, which differs by a factor of $`p`$
from the convention of the [earlier radial estimate](radial-pairs.md).

## 1. A comparison by harmonic extension

There is a nonnegative step function $`W`$, constant on each open mesh
interval, such that for every Lipschitz vector function $`U`$,

```math
B(U)\le p\int |U|^2\,d\mu
 +\int W(|U'|^2-|U|^2)\,d\sigma .
\tag{1}
```

Let $`S=p-\int W\,d\sigma`$. Then $`0\le S\le p`$. We also have, for
periodic Lipschitz $`H`$,

```math
\int W H'\,d\sigma
=\frac{1}{n^2}\sum_{i\lt j}
\cot\frac{t_i-t_j}{2}\,(H(t_i)-H(t_j)).
\tag{2}
```

In particular, for $`k>0`$,

```math
\int W e^{ikt}\,d\sigma
=\left(\frac1k-\frac1n\right)m_k+
 \frac1k\sum_{j=1}^{k-1}m_jm_{k-j}.
\tag{3}
```

### The energy identity

Work in the open disk with coordinates $`z=e^{-s+it}`$, $`s>0`$.
All energy integrals below use $`ds\,d\sigma`$ with the two derivatives
in $`s,t`$. The Poisson kernel is

```math
P_s(t)=\frac{\sinh s}{\cosh s-\cos t}
=\sum_{j\in\mathbb Z} e^{-|j|s+ijt}.
```

Write $`v=P_s\mu`$ for its convolution with $`\mu`$. For any vector data
$`b_i`$ form the extension

```math
F_b=\frac{P_s(b\mu)}{v}
=\frac{\sum_i b_i/|z-w_i|^2}{\sum_i 1/|z-w_i|^2}.
```

It is smooth up to the boundary, with value $`b_i`$ and zero first
derivative at $`w_i`$. Both $`v`$ and $`v F_b`$ are harmonic, so
$`\mathop{\mathrm{div}}(v^2\nabla F_b)=0`$ coordinatewise. For a
Lipschitz test $`J`$ on the closed disk with
$`J(z)=J(w_i)+O(|z-w_i|^2)`$ and $`|\nabla J|=O(|z-w_i|)`$ at the
nodes we get

```math
\int v^2\nabla F_b\cdot\nabla J
=\frac{1}{n^2}\sum_{i\ne j}
\frac{(b_i-b_j)\cdot(J(w_i)-J(w_j))}{|w_i-w_j|^2}.
\tag{4}
```

Indeed integrate by parts on $`s>\epsilon`$ and let $`\epsilon`$ tend
to zero. The boundary at infinity contributes zero by smoothness at
the disk center. To check the other boundary, near $`t_i`$ put
$`r^2=s^2+(t-t_i)^2`$ and $`C_i=\sum_{j\ne i}(b_j-b_i)/|w_i-w_j|^2`$.
Then $`v=2s(1+O(r))/(nr^2)`$ and
$`\partial_s F_b=2s C_i+O(r^2)`$ by Taylor expansion. Thus the flux
$`-v^2\partial_sF_b`$ has leading term $`-8s^3C_i/(n^2 r^4)`$, with
error bounded by a constant times $`s^2/r^2`$. The error has vanishing
integral, while the leading term has limiting mass $`-2C_i/n^2`$
under $`d\sigma`$. Away from the nodes the flux tends uniformly to zero.
This proves (4), including its normalization.

Taking $`J=F_b`$ gives the energy of this extension. For any other such
test $`J`$ with the same node values the energy increases by
$`\int v^2|\nabla(J-F_b)|^2`$, by (4).

### A trial function from the angular variable

Take $`b_i=w_i`$ as planar vectors. Write $`F=F_b=\rho e^{iY}`$ off its
zero set. That set has planar measure zero by real analyticity.
Define $`W\,d\sigma`$ for now as the pushforward by $`Y`$, modulo
$`2\pi`$, of the nonnegative measure
$`v^2\rho^2|\nabla Y|^2\,ds\,d\sigma`$. Its mass, by (4), is

```math
p-S,\qquad S=\int v^2|\nabla\rho|^2 .
```

For smooth $`H`$, test (4) with $`J=iF H(Y)`$ using the real dot product.
The left side is $`\int W H'\,d\sigma`$. On the right the dot product
in the numerator equals $`\sin(t_i-t_j)(H(t_i)-H(t_j))`$, proving (2).
A measure whose distributional derivative is supported at the nodes
and is a linear combination of point masses has a step function as
density. This justifies the notation $`W`$ and extends (2) to Lipschitz
tests. Substituting $`H(t)=e^{ikt}`$ by complex linearity and expanding

```math
\cot\frac{t_i-t_j}{2}(w_i^k-w_j^k)
=i(w_i+w_j)\sum_{l=0}^{k-1}w_i^l w_j^{k-1-l}
```

gives (3), after deleting the diagonal in the sum.

Now use $`\rho U(Y)`$ as a trial extension of the values $`U(t_i)`$.
This is Lipschitz even at $`F=0`$ by radial homogeneity, just like
the preceding test. Both satisfy the bounds at the nodes in (4).
The energy integrand before the weight is

```math
|\nabla(\rho U(Y))|^2
=\nabla F\cdot\nabla(F|U(Y)|^2)+
  \rho^2|\nabla Y|^2\big(|U'(Y)|^2-|U(Y)|^2\big).
```

The first term integrates with weight $`v^2`$ to
$`p\int |U|^2d\mu`$ by (4). Indeed each pair contributes the arithmetic
mean of the two squared endpoint norms before division by $`n^2`$.
This proves (1), first for smooth $`U`$ and then by approximation in
the uniform and first derivative $`L^2`$ norms, since $`W`$ is bounded
for the fixed mesh.

## 2. Two angular moment identities

For $`u=|m_1|^2`$ we have $`p^2 u\le a`$. More precisely, if
$`c_1,\ldots,c_{n-1}`$ are the critical points of $`Q(z)=\prod_i(z-w_i)`$
counted with multiplicity, then

```math
a=\sum_{k\ge1}\frac1k\left|\frac1n\sum_j c_j^k\right|^2.
\tag{5}
```

All critical points lie in the open disk. Indeed the equation
$`\sum_i 1/(c-w_i)=0`$ makes $`c`$ a positive weighted average of all
the nodes, with weights proportional to $`|c-w_i|^{-2}`$.
The polynomial $`Q-zQ'/n`$ has constant coefficient of modulus one
and equals that coefficient times $`\prod_j(1-\overline{c_j} z)`$.
This follows by reversing and conjugating the coefficients of
$`Q'/n`$, since $`Q`$ itself is self-inversive. Thus

```math
\begin{aligned}
\prod_{i\ne j}|w_i-w_j|
&=\prod_i|Q'(w_i)|=n^n\prod_j |Q(c_j)|
\\ &=n^n\prod_{j,l}|1-\overline{c_l} c_j|.
\end{aligned}
```

Taking logarithms and expanding proves (5). For the first term use
$`\sum c_j=p\sum w_i`$ by the coefficient of degree $`n-2`$ in $`Q'`$.

We will also use, for $`b>0`$,

```math
E(b)=\sum_{k\ge1}\frac{e^{-kb}}{k}|m_k|^2
\le a-\frac1n\log(1-e^{-nb}).
\tag{6}
```

This is the exponential comparison proved in
[Section 3 of the radial estimate](radial-pairs.md), before integration
against the resolvent. Its proof uses only the circle mesh and applies
to every $`n`$.

## 3. The mean of the weight

From here on assume $`n\ge64`$ and $`a\le0.175`$. We have

```math
S\ge 0.495-1.4a-2.5u .
\tag{7}
```

All terminating decimals in the bounds are rationals. Write
$`q=v(1-\rho)`$. Since $`v`$ is harmonic,

```math
S=\int |\nabla q|^2 .
```

In fact the difference of the two integrands is
$`\nabla v\cdot\nabla(v(1-\rho)^2)`$. Integrate by parts as in (4).
The boundary term vanishes since $`1-\rho=O(|z-w_i|^2)`$ near
a node and $`v`$ vanishes on the rest of the circle.
Using $`\int|\nabla(q-(1-e^{-s}))|^2\ge0`$ gives

```math
S\ge 2\int e^{-s}q-\frac12
=\frac12-2\int_0^\infty e^{-s}
  \left(\int |P_s(w\mu)|\,d\sigma-e^{-s}\right)ds ,
\tag{8}
```

where $`w(t)=e^{it}`$. Here $`q`$ has zero boundary trace and is bounded
at the center. Up to $`s_0=1.65/n`$ the loss in (8) is at most
$`s_0^2`$, using $`\int |P_s(w\mu)|\,d\sigma\le1`$.

For larger $`s`$ bound the inner integral by its root mean square.
The square is

```math
e^{-2s}+\sum_{k\ge1}|m_k|^2
\left(e^{-2(k-1)s}+e^{-2(k+1)s}\right).
```

Apply $`\sqrt{r^2+x+y}\le\sqrt{r^2+x}+y/(2r)`$ with $`r=e^{-s}`$
and $`x=u`$. The contribution of the square root involving $`u`$
to the loss, together with that of $`u e^{-4s}`$ in $`y`$, is at most

```math
2\int_0^1(\sqrt{r^2+u}-r)\,dr+u/4
\le u\left(\frac34+\log\frac{2.1}{\sqrt u}\right).
```

Indeed $`1+\sqrt{1+u}\lt2.1`$ by (5). The expression has value zero
at $`u=0`$ by continuity.

For each $`k\ge2`$ the integrated coefficient of $`|m_k|^2`$ is

```math
\frac{e^{-2ks_0}}{k}
\left(\cosh(2s_0)+\frac{\cosh(2s_0)+k\sinh(2s_0)}{k^2-1}\right)
\le 1.4\frac{e^{-2ks_0}}{k}.
```

The parenthesis is largest at $`k=2`$ and $`s_0=1.65/64`$ in the stated
range. Hence by (6) this part is bounded by
$`1.4(a+0.038/n-u e^{-2s_0})`$. Since
$`3/4+\log(2.1)-1.4 e^{-2s_0}\le1/4`$, the terms involving $`u`$
total at most $`2.5u+e^{-5.5}/2`$, by maximizing
$`u(1/4-(\log u)/2-2.5)`$. We have
$`s_0^2+1.4(0.038)/n+e^{-5.5}/2\lt0.005`$. This proves (7).

## 4. Controlling the error against a test function

Use the mean-zero signed measure

```math
\Lambda=p\mu-(S+W)\sigma
```

and let $`P`$ be its mean-zero primitive in the normalization
$`\int g\,d\Lambda=-\int g'P\,d\sigma`$. Thus $`P`$ is piecewise
linear with slope $`-S-W`$ in a mesh interval. We prove

```math
\|P\|_{L^2(\sigma)}
\le\sqrt{0.36a+h^2/3-0.32u}+0.45a+0.036h.
\tag{9}
```

### The linear contribution

By (3), the moments of $`\Lambda`$ for $`k>0`$ are

```math
(1-1/k)m_k-\frac1k\sum_{j=1}^{k-1}m_jm_{k-j}.
\tag{10}
```

We bound the two contributions to $`P`$ separately. Choose numbers
$`b_k=1`$ for $`k>16`$. For $`1\le k\le16`$ take the following integers
divided by one million,

```math
\begin{aligned}
&164196,\ 308868,\ 444445,\ 562500,
\\ &654661,\ 730572,\ 799820,\ 856996,
\\ &896781,\ 926169,\ 952066,\ 971902,
\\ &983172,\ 989663,\ 995103,\ 998780.
\end{aligned}
```

They satisfy $`b_k\ge(1-1/k)^2`$ and $`b_1\ge0.16`$. The polynomial
bound needed here is

```math
2(1-x)\left(\frac12+\sum_{k=1}^{16}(1-b_k)T_k(x)\right)
\le 0.18\qquad(-1\le x\le1),
\tag{11}
```

where $`T_k(\cos t)=\cos kt`$. The
[exact arithmetic check](check_localization.py) proves this by subdivision
and nonnegative Bernstein coefficients for the difference. The choice
of coefficients came from a numerical linear program. Only (11) and
the lower bounds on the coefficients enter the proof.

Consider $`K(t)=\sum_{k\ge1} b_k\cos(kt)/k^2`$. The same series with
all coefficients one equals $`\pi^2/6-\pi t/2+t^2/4`$ on
$`[0,2\pi]`$. Hence (11) says that
$`K''(t)\le0.18(-\log(2\sin(t/2)))''`$ on the open interval.
For each step $`1\le j<n`$ compare the mean of $`K(t_{i+j}-t_i)`$
to $`K(2jh)`$. The first derivative term has mean zero, since the
argument has mean $`2jh`$. The second derivative comparison therefore
bounds the difference by 0.18 times the corresponding difference for
the negative log kernel. Sum over steps and include the unchanged
diagonal for $`K`$. Evaluating the two $`K`$-energies by Fourier series gives

```math
\sum_{k\ge1}\frac{b_k |m_k|^2}{k^2}
\le0.18a+\sum_{\ell\ge1}\frac{1}{(\ell n)^2}
=0.18a+\frac{h^2}{6}.
```

Thus Parseval bounds the squared norm of the primitive from the first
term of (10) by $`0.36a+h^2/3-0.32u`$.

### The quadratic contribution

Cauchy–Schwarz with $`\sum_{j=1}^{k-1}j(k-j)=k(k^2-1)/6`$ gives

```math
\begin{aligned}
2\sum_{k\ge2}\frac{1}{k^4}
 \left|\sum_{j=1}^{k-1}m_jm_{k-j}\right|^2
&\le\frac13\sum_{j,l\ge1}
 \frac{|m_j|^2|m_l|^2}{jl(j+l)}
\\ &=\frac13\int_0^\infty E(b)^2\,db .
\end{aligned}
```

Up to $`5/n`$ use (6). From $`5/n`$ on use
$`E(b)\le e^{5/n-b}E(5/n)\le e^{5/n-b}(a+0.007/n)`$.
For $`\ell(b)=-\log(1-e^{-b})`$, its integral over the positive ray
is $`\pi^2/6`$ by the log series. The integral of its square
$`\int_0^\infty\ell(b)^2db`$ is $`2\sum_{j\ge1}1/j^3\lt2.41`$ by
substituting $`y=1-e^{-b}`$ and expanding $`1/(1-y)`$. Therefore the last
bound for the squared norm is at most

```math
\frac13\left(
\frac5n a^2+\frac{\pi^2 a}{3n^2}
+\frac{2.41}{n^3}+\frac12(a+0.007/n)^2
\right)
\le(0.45a+0.036h)^2.
```

The final inequality follows coefficientwise for $`n\ge64`$.
The triangle inequality proves (9).

## 5. Fluctuation of the weight for separated nodes

Suppose every forward interval on the mesh satisfies

```math
r_{i,j}=\frac{t_{i+j}-t_i}{2hj}\ge 1/51
\qquad(i\in\mathbb Z,\ j\ge1).
\tag{12}
```

Then

```math
\int (W-\textstyle\int W\,d\sigma)^2\,d\sigma\le50a .
\tag{13}
```

To see this, vary the angles by $`t_i\mapsto t_i+\epsilon H(t_i)`$.
The right side of (2) is the derivative of $`-a`$. Differentiate
[the line representation of the angular loss](transport.md), writing
$`\langle\ \rangle`$ for an index mean,

```math
\begin{aligned}
a&=\frac2n\sum_{j\ge1}\langle \psi(r_{i,j})\rangle,
\qquad \psi(r)=r-1-\log r,

\\ \int W H'\,d\sigma
&=\frac2n\sum_{j\ge1}
\left\langle(1-r_{i,j})\frac{H(t_{i+j})-H(t_i)}{t_{i+j}-t_i}\right\rangle .
\end{aligned}
```

The tails and their derivatives are bounded by convergent series of
order $`j^{-2}`$ locally in $`\epsilon`$, by periodicity. For
$`r\ge1/51`$ we have $`(1-r)^2/r\le17\psi(r)`$. Indeed
$`r\psi(r)/(1-r)^2=\int_0^1 sr/(1-s+sr)\,ds`$ is increasing, with
the value at one defined by continuity. Check the left endpoint with
$`\log 51>3.9`$.

Put $`D_H=\int |H'|^2\,d\sigma`$. For $`1\le j\lt n`$,
Cauchy–Schwarz along each of the intervals gives

```math
\left\langle r_{i,j}
\left|\frac{H(t_{i+j})-H(t_i)}{t_{i+j}-t_i}\right|^2\right\rangle
\le D_H,
```

since the intervals cover the circle $`j`$ times. For $`j=l n+b`$,
$`l\ge1`$ and $`0\le b<n`$, use the shorter in index of the remaining
$`b`$ steps or their complement to compute the numerator. Its angular
length is at most $`2\pi`$, whereas the denominator is at least
$`2\pi l`$. Thus the same left side is at most
$`\min(b,n-b)D_H/(lj)`$ by the same counting. Summing with factor
$`2/n`$ bounds the series of these means by
$`(2+\pi^2/12)D_H`$. Cauchy–Schwarz in the formula for
$`\int W H'\,d\sigma`$ now bounds its square by
$`17a(2+\pi^2/12)D_H\lt50a D_H`$ when $`aD_H>0`$, with zero bound
otherwise. Apply this to $`H'=W-\int W\,d\sigma`$ for (13).

# Erdős’s question on superlevel lengths for Lagrange interpolation

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős asked how much of $`[-1,1]`$ must satisfy $`L_n(x)>c_1\log n`$ and suggested that the roots of the Chebyshev polynomial might minimize this length. For instance, take $`c_1=2/(\pi\sqrt3)`$. The Chebyshev roots give limiting length greater than one. The roots of $`T_n-1/2`$ give limiting length one. The infimum over all rows tends to $`2-2/\sqrt3`$.

The question follows the first (3) on p. 492 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=8>. The definitions are on p. 491, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>. The paragraph gives no explicit cutoff on the row size. We separate the eventual guarantee from the guarantee required at every size.

## 1. Statements

A row $`X`$ consists of $`n\ge1`$ distinct real nodes in $`[-1,1]`$. Put

```math
\ell_j(x)=\prod_{k\ne j}\frac{x-x_k}{x_j-x_k},
\qquad L_X(x)=\sum_{j=1}^n|\ell_j(x)|.
```

Thus the interpolation degree is at most $`n-1`$. Rows may be chosen independently. All logarithms are natural, $`|E|`$ is ordinary Lebesgue length, and $`r_+=\max(r,0)`$. Write

```math
t=\pi c_1/2,\qquad h_n(t)=(2/\pi)t\log n,\qquad
S_X(E,t)=\frac{|\{x\in E:L_X(x)\le h_n(t)\}|}{|E|}.
```

We use the weak inequality here because Erdős asks for a lower bound on the length of the **strict** superlevel. Abbreviate $`S_X([-1,1],t)`$ to $`S_X(t)`$.

**Theorem 1 (limit).** For every fixed measurable $`E\subset[-1,1]`$ of positive length and every fixed $`t\ge0`$,

```math
\lim_{n\to\infty}\inf_{\#X=n}(1-S_X(E,t))=(1-t)_+.
\tag{1}
```

The matching rows can be chosen for every sufficiently large size, with one sequence for all fixed sets $`E`$ at the chosen level. The sequence may depend on $`t`$.

**Theorem 2 (eventual guarantee).** Put $`N=n+1`$, $`B=1+\log N`$, and let $`\gamma`$ be Euler's constant. For $`n\ge n_0=10^{500}`$, every row and all $`u>0`$,

```math
|\{x\in[-1,1]:L_X(x)\le u\}|
\le\frac{\pi u}{D_N},\qquad
D_N=\log N+\gamma-\tfrac12-10^6 B^2 N^{-1/20}
>\log n+\tfrac1{100}.
\tag{2}
```

The cutoff is deliberately large. The absolute error in the denominator tends to zero. We do not assert optimality of the additive constant.

Consequently the **greatest** length guaranteed on the whole interval for every row of every sufficiently large size at $`c_1\log n`$, $`c_1\ge0`$, is

```math
(2-\pi c_1)_+ .
\tag{3}
```

Indeed (1) rules out any larger number. For $`0<c_1<2/\pi`$ the estimate (2) gives strictly more than $`2-\pi c_1`$ at each size beyond the cutoff. At zero use $`L_X\ge|\sum_j\ell_j|=1`$. Equivalently, for prescribed $`0<c_2<2`$, the largest eventual coefficient is $`(2-c_2)/\pi`$, including that coefficient itself.

**Theorem 3 (comparison over all sizes).** Write $`C_n`$ for the zeros of $`T_n`$, where $`T_n(\cos\theta)=\cos(n\theta)`$. For $`0\le t\le1`$,

```math
\sup_{n\ge1} S_{C_n}(t)=\lim_{n\to\infty}S_{C_n}(t)
=\frac2\pi\arcsin t,\qquad
F(t)=\sup_{n\ge1}\sup_{\#X=n}S_X(t)\ \ge t.
\tag{4}
```

The first value is strictly less than $`t`$ for $`0<t<1`$ by strict convexity. Thus Chebyshev fails both in the limit and when the guarantee must hold for **all** sizes. In the latter problem the length is $`2(1-F(t))`$. Section 9 gives a separate proof that the guarantee over all sizes equals (3).

We first give the examples and prove the Chebyshev comparison. Sections 5–8 prove the universal estimate. Section 9 treats all sizes with a second kernel. The source history and review are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-interpolation-length/REVIEW.md>.

## 2. A sum over perturbed angular grids

Here and below $`0\le\theta\le\pi`$. For $`0<v<\pi`$, $`v\ne\theta`$, put

```math
f_\theta(v)=\frac{\sin v}{|\cos v-\cos\theta|}.
```

This function increases to the left of the singularity and decreases to its right. Concavity of sine bounds the integral of sine between $`v`$ and $`\theta`$ below by the trapezoid area, so $`f_\theta(v)\le 2/|v-\theta|`$. Set it to zero on $`|v-\theta|<\rho`$ and use one-sided endpoint values, obtaining $`f_{\theta,\rho}`$. For $`0<\rho\le1/2`$,

```math
\mathop{\mathrm{Var}}(f_{\theta,\rho})=O(1/\rho),\qquad
\int_0^\pi f_{\theta,\rho}(v)\,dv=2\log(1/\rho)+O(1).
\tag{5}
```

Both bounds are uniform in $`\theta`$. The variation bound follows from monotonicity on the two remaining pieces and the jump sizes. For $`\rho\le\theta\le\pi-\rho`$ the integral is the logarithm of

```math
\frac{\sin^2\theta}{4\sin^2(\rho/2)(\sin^2\theta-\sin^2(\rho/2))}.
```

For $`0\le\theta<\rho`$ it is the logarithm of $`(1+\cos\theta)/(2\sin(\theta+\rho/2)\sin(\rho/2))`$. Both arguments are comparable to $`\rho^{-2}`$. Reflect for the other endpoint.

Suppose a polynomial $`P_n`$ of degree $`n`$ has simple roots $`\cos v_j`$, where

```math
v_j=(j+\tfrac12)\pi/n+O(1/n),\qquad 0\le j\lt n.
```

For every function $`g`$ of bounded variation,

```math
\frac1n\sum_j g(v_j)
=\frac1\pi\int_0^\pi g(v)\,dv+O(\mathop{\mathrm{Var}}(g)/n).
\tag{6}
```

In fact the counting error on any interval is bounded by a constant by comparison with the exact grid. Integrate indicators of level sets of a monotone function and take differences of monotone functions to get (6).

Assume $`P_n(\cos\theta)`$ is uniformly bounded, its derivative in $`\theta`$ is $`O(n)`$, and, for a fixed positive smooth $`2\pi`$-periodic function $`w`$ and integers $`1\le m\le n`$,

```math
\frac1{|P_n'(\cos v_j)|}
=\frac{\sin v_j}{n} w(mv_j)(1+O(m/n)).
```

Write $`Y_n`$ for the roots and $`\bar w`$ for the period average. Then uniformly on the closed interval,

```math
L_{Y_n}(\cos\theta)=
\frac2\pi |P_n(\cos\theta)|\bar w\log n
+O\big(1+\log(n/m)+(m/n)\log n\big).
\tag{7}
```

For constant $`w`$ and an exact derivative formula the error is $`O(1)`$.

To prove this, use $`\ell_j(x)=P_n(x)/((x-\cos v_j)P_n'(\cos v_j))`$ off the nodes. The boundedly many terms with $`|v_j-\theta|<1/n`$ cost $`O(1)`$ in total, since $`|P_n(\cos\theta)|\ll n|v_j-\theta|`$. At a node use $`L_{Y_n}=1`$ directly. For the remaining terms apply (6) to $`w(mv)f_{\theta,1/n}(v)`$. Its variation is $`O(n+m\log n)`$ by differentiating on each continuous piece and using (5) for the integral of the second factor. The unweighted sum divided by $`n`$ is $`O(\log n)`$ by (5)–(6), so the derivative error costs $`O((m/n)\log n)`$. This gives

```math
L_{Y_n}(\cos\theta)=\frac{|P_n(\cos\theta)|}{\pi}
\int_0^\pi w(mv)f_{\theta,1/n}(v)\,dv
+O(1+(m/n)\log n).
```

For constant weight the conclusion follows directly from (5), using $`m=1`$ in the exact case. For $`m\ge2`$, replacing $`w(mv)`$ by $`\bar w`$ between distances $`1/n`$ and $`1/m`$ costs $`O(\log(n/m))`$. Farther away, $`w(mv)-\bar w`$ has a primitive bounded by $`O(1/m)`$. Integration by parts against $`f_{\theta,1/m}`$ costs $`O(1)`$ by (5), including the boundary terms. For $`m=1`$ the crude integral bound suffices. This proves (7).

## 3. Chebyshev roots and an explicit counterexample

Fix $`-1<a<1`$ and use the zeros $`X_n(a)`$ of $`T_n-a`$. There is one zero per angular cell of width $`\pi/n`$. Its absolute derivative in the polynomial variable is $`n\sqrt{1-a^2}/\sin v_j`$. Section 2 gives

```math
L_{X_n(a)}(\cos\theta)=\frac{2\log n}{\pi}
\frac{|\cos(n\theta)-a|}{\sqrt{1-a^2}}+O_a(1).
\tag{8}
```

Under $`dx/2`$, the angle has density $`\sin\theta/2`$. Replacing this density by its cell averages costs $`O(1/n)`$ in $`L^1`$. In every cell the resulting conditional law of $`\xi=\cos(n\theta)`$ has density $`1/(\pi\sqrt{1-\xi^2})`$ on $`(-1,1)`$. It has no atoms, even at the ends. Thus the limiting small fraction is the probability of $`|\xi-a|\le t\sqrt{1-a^2}`$ under this law. In particular $`a=0`$ gives the limit in (4).

For $`0<t<1`$, choose $`a=(1-t^2)/(1+t^2)`$. The interval for $`\xi`$ is then $`[(1-3t^2)/(1+t^2),1]`$, of probability

```math
\frac1\pi\arccos\frac{1-3t^2}{1+t^2}
>\frac2\pi\arcsin t.
```

Indeed the lower endpoint is less than $`1-2t^2=\cos(2\arcsin t)`$. This already disproves the proposed minimizer at every such level. At $`t=1/\sqrt3`$ the interval is $`[0,1]`$.

### Chebyshev at every size

We prove for $`n\ge2`$ that

```math
L_{C_n}(\cos\theta)\ge
\frac{2\log n+1/3}{\pi}|\cos(n\theta)|.
\tag{9}
```

Let $`h=\pi/n`$, $`v_j=(j+1/2)h`$ and $`x=\cos\theta`$. Away from the nodes it suffices to show $`h\sum_j f_\theta(v_j)\ge2\log n+1/3`$. Between two successive angles $`u<\theta<v=u+h`$, use convexity on each side, since

```math
f_\theta''(s)=\frac{(2-x^2-x\cos s)\sin s}{|\cos s-x|^3}>0 .
```

Bound the integrals over $`[0,u]`$ and $`[v,\pi]`$ above by trapezoidal sums on the grid with endpoints added. The outer values vanish, and the weights at $`u,v`$ are at most $`h/2`$. Hence

```math
h\sum_j f_\theta(v_j)\ge
\log\frac{1-x^2}{(\cos u-x)(x-\cos v)}
+\frac h2(f_\theta(u)+f_\theta(v)).
```

The denominator in the logarithm is
$`(1-x^2)\sin^2(h/2)-(\cos((u+v)/2)-x\cos(h/2))^2`$,
so the log is at least $`2\log(2n/\pi)`$. With $`d=\theta-u`$, monotonicity of $`\sin s/s`$ and $`u\ge h/2`$ give

```math
\cos u-\cos\theta=2\sin(d/2)\sin(u+d/2)
\le d(1+d/h)\sin u.
```

Reflect for the right neighbor. For $`z=d/h`$ and the convex function $`g(z)=1/z-1/(1+z)`$, the last term in the trapezoid bound is at least $`(g(z)+g(1-z))/2\ge4/3`$. Now $`4/3-2\log(\pi/2)>1/3`$.

In the outer gap $`0\le\theta<h/2`$, monotonicity on the right gives

```math
h\sum_j f_\theta(v_j)\ge\int_{h/2}^\pi f_\theta(s)\,ds
\ge\int_{h/2}^\pi f_0(s)\,ds
=-2\log\sin(h/4)\ge2\log(4n/\pi).
```

Here $`2\log(4/\pi)>1/3`$. Reflection and the trivial node case finish (9).

For $`0\le y\le1`$ the exact $`dx/2`$ probability of $`|\cos(n\theta)|\le y`$ is

```math
\frac{\sin((\arcsin y)/n)}{\sin(\pi/(2n))}.
```

In fact the intervals of radius $`(\arcsin y)/n`$ about the $`v_j`$ have disjoint interiors, and $`2\sin(h/2)\sin v_j=\cos(jh)-\cos((j+1)h)`$ telescopes. Set $`a_0=\pi/(2n)`$, $`b_0=2\log n/(2\log n+1/3)`$. By (9) take $`y=b_0t`$. Convexity of arcsine gives

```math
S_{C_n}(t)\le\frac2\pi\arcsin(t)\,\frac{b_0a_0}{\sin a_0},
\qquad
\frac{a_0}{\sin a_0}\le(1-a_0^2/6)^{-1}
\le1+\frac1{2n^2}<1+\frac1{6\log n}=b_0^{-1}.
```

The last two inequalities follow from $`\pi^2<10`$, $`n\ge2`$ and $`\log n\le n-1`$. Size one gives zero small fraction. Together with (8) this proves the first equality and value in (4). In particular at each fixed interior level the shifted rows eventually beat every Chebyshev size.

## 4. Rows matching the sharp fraction

Fix $`0<t\le1`$ and $`0<p<p'<t`$. We use the Bernstein–Szegő representation in Qiyuan Gu, §8, (8.1) and Lemma 13, <https://hexagonmath.org/pdf/2612.00152v1#page=17>. Here the polynomial in that representation changes with $`n`$. The uniform estimate we need comes from (7).

Take concentric arcs $`G\subset G'`$ about angle zero of fractions $`p,p'`$ of the circle. Choose a continuous even periodic function $`A`$ which is zero on $`G`$, equal to $`M`$ off $`G'`$, and between zero and $`M`$ elsewhere. Choose $`M`$ large and then $`\eta>0`$ small enough that $`e^{2\eta}(p'+e^{-M})<t`$. There is a real polynomial $`D`$ without zeros on a disk of radius greater than one, positive on $`[-1,1]`$, such that

```math
b(v)=|D(e^{-iv})|,\qquad |\log b(v)-A(v)|<\eta.
```

Indeed, approximate $`A(\arccos x)`$ uniformly by a polynomial on $`[-1,1]`$ and expand in the Chebyshev basis. This approximates $`A(v)`$ by $`\sum a_j\cos(jv)`$. Approximate $`\exp(\sum a_j z^j)`$ by real Taylor polynomials on the closed unit disk. The positive minimum modulus there allows arbitrarily small relative error. This gives the desired log estimate and preserves positivity on the real diameter. Compactness gives a slightly larger zero-free disk.

Put $`w=1/b`$. Its period average satisfies

```math
\bar w\max_G b\le e^{2\eta}(p'+e^{-M})\lt t.
\tag{10}
```

Take the analytic logarithm of $`D`$ real at zero. It is real on the diameter, so $`\psi(v)=\Im\log D(e^{-iv})`$ is smooth, periodic, bounded and zero at all integer multiples of $`\pi`$. For $`D(z)=\sum d_jz^j`$, set

```math
m=\lfloor n/\log n\rfloor,\quad
P_n(x)=\sum_j d_jT_{n-jm}(x),\quad
P_n(\cos\theta)=b(m\theta)\cos\Phi(\theta),\quad
\Phi(\theta)=n\theta+\psi(m\theta).
```

For all sufficiently large integers $`n`$, $`m\deg D<n`$ and $`\Phi'=n+O_D(m)>n/2`$. The polynomial has degree $`n`$ since $`d_0>0`$. As the phase goes from zero to $`n\pi`$, there are exactly $`n`$ simple interior roots. Their angles satisfy

```math
\Phi(v_j)=(j+\tfrac12)\pi,\quad
v_j=(j+\tfrac12)\pi/n+O_D(1/n),\quad
\frac1{|P_n'(\cos v_j)|}=\frac{\sin v_j\, w(mv_j)}{\Phi'(v_j)} .
```

The derivative of the amplitude drops out at a root. The angle derivative of $`P_n(\cos\theta)`$ is $`O_D(n)`$, so (7) yields

```math
L_{Y_n}(\cos\theta)=
\frac2\pi\bar w\, b(m\theta)|\cos\Phi(\theta)|\log n
+O_D(\log\log n).
\tag{11}
```

Thus at every angle with $`m\theta\bmod 2\pi\in G`$ the function is strictly below $`h_n(t)`$ for all sufficiently large $`n`$. The strict margin in (10) is fixed while $`n`$ grows.

On any angular interval, the integral of this arc indicator differs from $`p`$ times the interval length by at most $`4\pi/m`$, by deleting two incomplete periods. The estimate is independent of the arc length. Approximation by step functions gives the corresponding convergence against every fixed integrable weight, in particular $`\mathbf{1}_E(\cos\theta)\sin\theta`$. Hence $`\liminf S_{Y_n}(E,t)\ge p`$. Taking $`p\uparrow t`$ proves the upper bound for the infimum in (1), and $`F(t)\ge t`$ in (4).

For a single matching sequence, take $`p_k\uparrow t`$, choosing the remaining data for each $`k`$ separately. Choose increasing integers $`n_k`$ so that the root construction and strict inequality on the arc hold for every $`n\ge n_k`$ with those data. Use them for $`n_k\le n<n_{k+1}`$. The interval error $`4\pi/m`$ still tends to zero, so the lower limit of the small fraction is at least $`t`$ for each fixed $`E`$ with this same sequence. The universal bound below gives the reverse inequality. For $`t>1`$ use monotonicity from $`t=1`$. For $`t=0`$ every row works.

## 5. From a polynomial kernel to a bound on length

### Real residues

For distinct real $`x_j`$ and real $`a_j`$, put

```math
G(z)=\sum_j\frac{a_j}{z-x_j},\qquad
M(z)=\sum_j\frac{|a_j|}{z-x_j}.
```

We will use the following estimate, including both equality levels, for $`b>0`$.

```math
|\{y\in\mathbb R: |G(y)|\ge b\}|\le \frac{\pi}{b}\sum_j |a_j|.
\tag{12}
```

To prove it set $`U(w)=|\Re\sqrt{1-w^2}|`$, independent of the choice of square root. In the upper half-plane $`U(G/b)`$ is continuous and subharmonic. Locally away from zeros of the radicand it is the maximum of two harmonic functions. At a zero the submean inequality follows from nonnegativity. From

```math
U(w)^2=\tfrac12(|1-w^2|+1-\Re(w^2))
```

we have $`1-|w|^2\le U(w)\le\sqrt{1+(\Im w)^2}`$. For the lower estimate use $`U^2\ge1-|w|^2`$ on the unit disk and nonnegativity outside it. Since $`|\Im G|\le-\Im M`$, the function

```math
1-\Im M/b-U(G/b)
```

is nonnegative and superharmonic. Its boundary values away from the poles dominate $`\mathbf{1}_{|G|\ge b}`$, since $`U`$ vanishes for real arguments of absolute value at least one. Pull back to the disk by $`z\mapsto ih(1+z)/(1-z)`$, $`h>0`$. The supermean inequality and Fatou's lemma on radii tending to one give

```math
\int_{\{|G(y)|\ge b\}}\frac{h\,dy}{\pi(h^2+y^2)}
\le -\Im M(ih)/b+|G(ih)|^2/b^2.
```

The density on the left is the image of normalized boundary measure. The poles and infinity have zero boundary measure. Multiply by $`\pi h`$ and let $`h\to\infty`$. The multiplier under the integral increases to one, $`-h\Im M(ih)\to\sum_j|a_j|`$ and $`h|G(ih)|^2\to0`$. This proves (12).

### Moment comparison

For the node polynomial $`P(z)=\prod_j(z-x_j)`$ use Gu's normalization and partial fractions from §2, <https://hexagonmath.org/pdf/2612.00152v1#page=4>.

```math
\begin{aligned}
S&=\sum_j|P'(x_j)|^{-1},&
\nu_j&=\frac1{S|P'(x_j)|},&
\nu&=\sum_j\nu_j\delta_{x_j},
\\ g(z)&=\frac1{SP(z)}=\sum_j\frac{\mathop{\mathrm{sgn}}(P'(x_j))\nu_j}{z-x_j},&
H(y)&=\sum_j\frac{\nu_j}{|y-x_j|},&
L_X(y)&=\frac{H(y)}{|g(y)|}
\end{aligned}
```

off the nodes. At the nodes $`L_X=1`$ and $`1/H`$ extends continuously by zero.

Let $`K`$ be symmetric and pointwise nonnegative on the square, polynomial of degree at most $`n-1`$ in each variable, and $`K(x,y)\le1/|x-y|`$ for $`x\ne y`$. Write $`K\mu(x)=\int K(x,y)\,d\mu(y)`$ and $`\mathcal E_K(\mu)=\int K\mu\,d\mu`$. For a closed interval $`I\subset[-1,1]`$, suppose

```math
\mathcal E_K(\tau)\ge D>0
\quad\text{for every probability measure supported on }I .
```

Then

```math
|\{y\in I:L_X(y)\le u\}|\le\pi u/D\qquad(u>0).
\tag{13}
```

Indeed put $`f=\mathbf{1}_I/H`$ with value zero at the nodes. For every probability measure $`\mu`$ on $`[-1,1]`$ matching the moments of $`\nu`$ through degree $`n-1`$, we have $`K\mu=K\nu\le H`$ off the nodes. Apply the energy hypothesis to $`f\mu`$ by homogeneity. Symmetry, pointwise nonnegativity and $`2f(x)f(y)\le f(x)^2+f(y)^2`$ give

```math
D\left(\int f\,d\mu\right)^2
\le\mathcal E_K(f\mu)
\le\int f^2 K\mu\,d\mu
\le\int f\,d\mu .
```

At nodes the last integrands are both zero. Thus $`\int f\,d\mu\le1/D`$.

Let $`v(x)=(x,\ldots,x^{n-1})`$, $`a=\int v\,d\nu`$. The set of $`(v(x),s)`$ with $`0\le s\le f(x)`$ is compact by upper semicontinuity. Its convex hull contains $`(a,0)`$ and excludes $`(a,1/D+\epsilon)`$ for $`\epsilon>0`$ by the moment bound. Strictly separate the latter point above the hull by a functional with coefficients $`(b,c)`$. Comparison with $`(a,0)`$ forces $`c>0`$. Hence

```math
Q(x)=1/D+\epsilon+b\cdot(a-v(x))/c\ge f(x)\ge0,\qquad
\int Q\,d\nu=1/D+\epsilon .
```

The proper rational function $`Qg`$ has sum of absolute residues $`\sum_j Q(x_j)\nu_j=1/D+\epsilon`$. In $`I`$ off the nodes, $`L_X\le u`$ implies $`|Qg|\ge|g|/H\ge1/u`$. Now (12) and $`\epsilon\downarrow0`$ give (13). No bound on the separation of the nodes entered the argument.

## 6. A polynomial below reciprocal distance

Write $`x=\cos\theta`$, $`y=\cos\phi`$ for angles in $`[0,\pi]`$, and set $`a=\theta-\phi`$, $`b=\theta+\phi`$. For positive integers define

```math
c_j=\frac1{4j^2-1},\qquad
F_j(v)=\left(\frac{\sin(jv/2)}{\sin(v/2)}\right)^2
=\sum_{|k|\lt j}(j-|k|)e^{ikv},\qquad
A_L(v)=\frac8\pi\sum_{j=1}^L c_jF_j(v).
```

Use the continuous value $`j^2`$ at multiples of $`2\pi`$. Elsewhere $`A_\infty(v)=1/|\sin(v/2)|`$. Indeed direct integration gives the absolutely convergent Fourier series $`|\sin(v/2)|=(4/\pi)\sum_{j\ge1}c_j(1-\cos jv)`$, with $`\sum c_j=1/2`$ by telescoping. Divide by $`\sin^2(v/2)`$. For $`x\ne y`$ this gives

```math
\frac1{|x-y|}=\frac12 A_\infty(a)A_\infty(b)
=\frac{32}{\pi^2}\sum_{r,s\ge1}c_rc_s F_r(a)F_s(b).
\tag{14}
```

We truncate and add a correction on the last diagonal. All sums use positive indices and $`N=n+1`$.

```math
\begin{aligned}
K^0_N(x,y)&=\frac{32}{\pi^2}\sum_{r+s\le N}c_rc_s F_r(a)F_s(b),
\\ K^1_N(x,y)&=\frac4{\pi^2(N+1)}\sum_{r+s=N}(c_s+c_r)F_r(a)F_s(b),
\\ K_N&=K^0_N+K^1_N .
\end{aligned}
\tag{15}
```

Both terms are symmetric in $`x,y`$ and pointwise nonnegative. Changing the sign of one angle interchanges the factors up to signs of their arguments. Symmetry in $`r,s`$ gives evenness in each angle. Each frequency is at most $`r+s-2\le n-1`$ in absolute value, so the result is polynomial of the required degree in each variable.

### Bounding the correction by the discarded terms

For $`M=r+s`$, direct multiplication gives

```math
c_rc_s=\frac{c_s(1+2s/M)+c_r(1+2r/M)}{4(M^2-1)} .
\tag{16}
```

In $`M>N`$ retain just $`c_s+c_r`$ in the numerator. With $`1\le s<N`$ fixed and $`R=N-s`$, we claim

```math
\sum_{k\ge1}\frac{F_{R+k}(v)}{(N+k)^2-1}\ge\frac{F_R(v)}{2(N+1)}.
\tag{17}
```

Take a geometric random integer $`k\ge1`$ with probabilities $`(1-q)q^{k-1}`$, $`0<q<1`$. For real $`\alpha,u`$,

```math
\mathbb E\sin^2(\alpha+ku)\ge\frac{q}{1+q}\sin^2\alpha .
```

When $`\sin u=0`$ this is immediate. Otherwise put $`z=(1-q)e^{2iu}/(1-qe^{2iu})=\mathbb E e^{2iku}`$. In coordinates $`(\sin\alpha,\cos\alpha)`$ the matrix on the left is

```math
\frac12\begin{pmatrix}1+\Re z&\Im z\\\Im z&1-\Re z\end{pmatrix}.
```

Completing the square in the second coordinate leaves coefficient $`(1-|z|^2)/(2(1-\Re z))=q/(1+q)`$ on the first. Set $`u=v/2`$, $`\alpha=Ru`$ and divide by $`(1-q)\sin^2 u`$. This yields

```math
\sum_{k\ge1}q^{k-1}F_{R+k}(v)\ge\frac{q}{1-q^2} F_R(v).
```

Continuity for fixed $`q`$ covers multiples of $`2\pi`$, since the terms are bounded by a quadratic times a geometric sequence. Integrate against $`q^{N-1}(1-q^2)\,dq/2`$ from zero to one. Nonnegativity permits termwise integration and the weight on the left becomes $`1/((N+k)^2-1)`$. This proves (17).

In (14) use (17) on the $`c_s`$ part of (16) for each $`s<N`$, and the transposed estimate on the $`c_r`$ part for each $`r<N`$. These use disjoint portions of each coefficient. The resulting coefficient of $`F_{N-s}(a)F_s(b)`$ is exactly $`4(c_s+c_{N-s})/(\pi^2(N+1))`$. Hence $`K_N(x,y)\le1/|x-y|`$ off the diagonal.

### Positivity for signed measures

We need $`\mathcal E_{K_N}(\sigma)\ge0`$ for every finite real signed measure $`\sigma`$. Lift the measure to the circle by splitting each height equally between its two angles $`\pm\arccos x`$. Under this even lift, replacing $`\phi`$ by $`-\phi`$ preserves the quadratic form. By (15)–(16) it suffices to prove positivity for

```math
\sum_{r+s=M}d_s F_s(\theta+\phi)F_r(\theta-\phi),
\qquad d_s=\int_0^1 q^{s-1}\,d\omega(q),\qquad \omega\ge0.
```

Indeed $`c_s`$ and $`s c_s`$ have these moment representations with densities $`q^{-1/2}(1-q)/4`$ and $`q^{-1/2}(1+q)/8`$ respectively. The lift allows the indicated choice of which factor contains the sum of the angles.

In the Fourier basis $`e^{ik\theta-i\ell\phi}`$ only equal parities of $`k,\ell`$ occur. The frequencies in the two factors are $`(k-\ell)/2`$ and $`(k+\ell)/2`$. Put $`v=s-|k-\ell|/2`$. Using $`(|k-\ell|+|k+\ell|)/2=\max(|k|,|\ell|)`$, the matrix entry in either parity block is

```math
\sum_{v\ge1} v\,(M-v-\max(|k|,|\ell|))_+
\int_0^1 q^{v-1}q^{|k-\ell|/2}\,d\omega(q).
```

The positive part is the sum over $`0\le j<M-v`$ of the rank-one matrices $`\mathbf{1}_{|k|\le j}\mathbf{1}_{|\ell|\le j}`$. The matrix $`q^{|k-\ell|/2}`$ is positive semidefinite on each parity block by the Fourier series of the nonnegative Poisson kernel $`(1-q^2)/|1-qe^{iu}|^2`$, with $`q=1`$ by continuity. Entrywise products preserve positive semidefiniteness, as do sums and integration. This proves the signed energy assertion.

## 7. The additive term in the energy

Write $`\lambda(dx)=dx/2`$, $`V=K_N\lambda`$, $`\mathcal E=\mathcal E_{K_N}`$, and put

```math
C=\log N+\gamma-\tfrac12,\qquad
\delta=N^{-1/10},\qquad J=\lfloor N^{1/4}\rfloor,\qquad B=1+\log N.
```

In this section $`N\ge10^{500}`$. We prove

```math
|V(\cos\theta)-C|\le e_N=10^4 B N^{-1/20}
\qquad(\delta\le\theta\le\pi-\delta).
\tag{18}
```

The base term alone gives $`\log N+\gamma-1+o(1)`$. The correction contributes $`1/2+o(1)`$, putting the sum above $`\log n`$.

### The base term

Let $`d(v)`$ be the distance to $`2\pi\mathbb Z`$. For $`d=d(v)>0`$,

```math
F_j(v)\le\min(j^2,10/d^2),\qquad
0\le A_\infty(v)-A_L(v)\le\min(4/d,10/(Ld^2)).
\tag{19}
```

Use $`\sin(d/2)\ge d/\pi`$, $`c_j\le1/(3j^2)`$ and the full sum in (14). Since $`A_\infty\ge2/d`$, the relative tail at $`d\ge\delta`$ is at most $`5/(L\delta)`$.

Throughout the interior of (18), $`d(\theta+\phi)\ge\delta`$. The triangle $`r+s\le N`$ contains the rectangle $`r\le N-J,\ s\le J`$ and lies in $`r\le N,\ s\ge1`$. Thus

```math
(1-5/(J\delta)) I_{N-J}\le K^0_N\lambda(\cos\theta)\le I_N,\qquad
I_L=\tfrac14\int_{-\pi}^\pi A_L(u)W(u)\,du ,
```

where $`W(u)=\sin(\theta+u)/\sin(\theta+u/2)`$ on $`0\le\theta+u\le\pi`$ and is zero elsewhere. The factor $`1/4`$ includes the normalization of $`\lambda`$. By concavity of sine $`0\le W\le2`$. Subtracting the sines gives $`|W(u)-1|\le4|u|/\delta`$, which also holds off the support. Split at $`|u|=1/L`$ in (19) to obtain

```math
I_L=\tfrac14\int_{-\pi}^\pi A_L(u)\,du
+\tfrac14\int_{-\pi}^\pi (W(u)-1)A_\infty(u)\,du+R_L,\qquad
|R_L|\le100 B/(L\delta).
```

With $`H_k=\sum_{j=1}^k1/j`$, the first integral including its factor is

```math
4\sum_{j\le L}jc_j=2H_{2L}-H_L-1+\frac1{2L+1}
=\log L+\gamma+2\log2-1+r_L,\qquad |r_L|\le4/L,
```

by $`\int_{-\pi}^\pi F_j=2\pi j`$ and $`0<H_k-\log k-\gamma<1/k`$.

The second integral including its factor is exactly $`-\log4`$. Delete $`|u|<\rho<\delta`$. In the part with $`W`$, substitution of $`y=\cos(\theta+u)`$ gives

```math
\tfrac12\log\frac{\sin^2\theta}
{(\cos(\theta-\rho)-\cos\theta)(\cos\theta-\cos(\theta+\rho))}
=\log(1/\rho)+o(1).
```

The part being subtracted is $`-\log\tan(\rho/4)=\log(4/\rho)+o(1)`$. Take $`\rho\downarrow0`$ at fixed $`\theta`$. The difference is independent of $`\theta`$.

Using $`N-J\ge N/2`$ and $`\log(N/(N-J))\le2J/N`$ in the rectangle bounds gives

```math
|K_N^0\lambda(\cos\theta)-(\log N+\gamma-1)|
\le500 B\big((J\delta)^{-1}+J/N\big).
\tag{20}
```

### The correction

The $`c_r`$ part of $`K_N^1\lambda`$ is at most $`50B/(N\delta^2)`$. Indeed bound $`F_s(\theta+\phi)`$ by $`10/\delta^2`$, integrate $`F_r(\theta-\phi)`$ over a full period and use $`\sum_{r<N}rc_r\le B/3`$. In the $`c_s`$ part the terms $`s>J`$ cost at most $`50/(J\delta^2)`$ by the same bounds and $`\sum_{s>J}c_s\le1/(3J)`$.

For $`s\le J`$ extend $`W_s(\phi)=\sin\phi\, F_s(\theta+\phi)`$ from $`[0,\pi]`$ by zero on the rest of the circle. It is Lipschitz with constant at most $`3s^3`$ by the finite Fourier expansion and vanishing endpoint values. Splitting at $`1/r`$ in (19) gives $`\int_{-\pi}^{\pi}|v| F_r(v)\,dv\le60B`$ for $`r\le N`$. Thus

```math
\left|\int_0^\pi W_s(\phi)F_{N-s}(\theta-\phi)\,d\phi
-2\pi(N-s)\sin\theta\,F_s(2\theta)\right|\le180s^3 B .
```

After multiplication by $`2c_s/(\pi^2(N+1))`$ and summation, the error is at most $`200J^2 B/N`$. The main term is

```math
\frac4\pi\sin\theta\sum_{s\le J} c_s\frac{N-s}{N+1}F_s(2\theta).
```

Replacing the ratio by one and extending the sum to infinity gives $`\tfrac12\sin\theta\, A_\infty(2\theta)=1/2`$. Positivity and (19) bound the two changes by $`2J/N+5/(J\delta)`$ in total. Adding these errors to (20) gives (18), since $`N^{1/4}/2\le J\le N^{1/4}`$.

### Endpoint strips and arbitrary probabilities

Globally $`K_N\le10N^2`$ by (15), $`c_jF_j\le1/3`$ and $`F_j\le j^2`$. Integrating the minimum of this bound and reciprocal distance gives $`0\le V\le10B`$. The two angular strips of width $`\delta`$ at the endpoints have combined $`\lambda`$-mass $`1-\cos\delta\le\delta^2`$. Hence

```math
\mathcal E(\lambda)\le C+e_N+10B\delta^2 .
\tag{21}
```

For two angles in the **same** strip, both $`d(a),d(b)\le2\delta`$. For $`j\le\lfloor1/(2\delta)\rfloor`$ the linear lower bound on sine gives $`c_jF_j(a),c_jF_j(b)\ge1/\pi^2`$. Taking the square of these indices in the base sum gives $`K_N\ge10^{-3}\delta^{-2}`$ on either strip square.

Take any probability $`\tau`$. If $`\mathcal E(\tau)>2\log N`$ the desired estimate is immediate. Otherwise the sum of squares of the two strip masses is at most $`2\cdot10^3\delta^2\log N`$ by pointwise nonnegativity. Their sum is at most $`100\delta\sqrt B`$, even if $`\tau`$ has endpoint atoms. Thus $`\int V\,d\tau\ge C-e_N-100B^{3/2}\delta`$. Signed positivity on $`\tau-\lambda`$ and (21) give

```math
\begin{aligned}
\mathcal E(\tau)&\ge2\int V\,d\tau-\mathcal E(\lambda)
\\ &\ge C-3e_N-200B^{3/2}\delta-10B\delta^2
\\ &\ge C-10^6 B^2 N^{-1/20}=D_N .
\end{aligned}
\tag{22}
```

The last error decreases on this range and is at most $`10^6(1501)^2 10^{-25}<10^{-3}`$ at the lower endpoint. Since $`\gamma>H_{10}-\log11>0.52`$, we have $`D_N>\log n+1/100`$. Apply (13) on the full interval to prove (2).

## 8. Restriction to an interval or a fixed measurable set

We give the localization detail because a whole-interval bound on length alone allows all the small values to lie in a prescribed subinterval. For any closed interval $`I\subset[-1,1]`$, let $`\tau`$ be a probability supported there and put $`A=\mathcal E(\tau)`$. By (22), $`A\ge C/2`$ for large $`N`$. We show, with an absolute constant $`K_*`$,

```math
C\le\sqrt{AC}\left(\sqrt{\lambda(I)}+K_*/C\right).
\tag{23}
```

The two strip squares from Section 7 give total strip mass $`O(\delta\sqrt A)`$ for any $`A`$. By (18),

```math
\int V\,d\tau\ge C-e_N-O(C\delta\sqrt A)
\ge C-O(\sqrt{A/C}).
```

We bound the contribution $`Z=K_N(\lambda|_{I^c})`$ to $`V`$ from outside $`I`$. If $`r`$ is the distance of $`x\in I`$ to its nearer boundary point, then $`Z(x)\le\min(10B,\log(2/r))`$ by reciprocal distance, using infinity at $`r=0`$.

For $`\log2\le s\le C/2`$, $`\{x\in I: Z(x)>s\}`$ lies within distance $`d=2e^{-s}`$ of a boundary point. Let $`U`$ consist of the portions of $`[-1,1]`$ within $`2d`$ of either boundary point. On the indicated set, the contribution from $`U^c`$ is at most $`\log(2/d)=s`$. Outside the endpoint strips we therefore have $`K_N(\lambda|_U)\ge C-e_N-s\ge C/3`$ on this set. Because $`\mathcal E(\lambda|_U)\le10B\lambda(U)=O(Cd)`$, Cauchy–Schwarz for the signed positive semidefinite form gives

```math
\tau\{Z>s\}\ll \delta\sqrt A+\sqrt{A/C}\,e^{-s/2}.
```

Integrate in $`s`$, using the trivial bound one below $`\log2`$, the value of the bound at $`C/2`$ up to $`10B`$, and zero thereafter. Since $`C^{3/2}\delta`$ and $`Ce^{-C/4}`$ are bounded, $`\int Z\,d\tau=O(\sqrt{A/C})`$.

Finally $`\mathcal E(\lambda|_I)\le\int_I V\,d\lambda\le C\lambda(I)+e_N+10B\delta^2=C\lambda(I)+O(1/C)`$. Apply Cauchy–Schwarz to $`\int (V-Z)\,d\tau`$ and use $`\sqrt{a+b}\le\sqrt a+\sqrt b`$ to get (23). Inserting the resulting lower bound on $`A`$ into (13) yields

```math
|\{x\in I:L_X(x)\le u\}|
\le \frac{\pi u}{C}\left(\sqrt{|I|/2}+K_*/C\right)^2 .
```

At $`u=h_n(t)`$ this is at most $`t|I|+O(t/\log n)`$ uniformly over intervals and rows. Approximate a fixed measurable $`E`$ in symmetric difference by a finite union of intervals. For a fixed approximation sum the bounds, let $`n\to\infty`$, then let the approximation error go to zero. This gives $`\limsup_n\sup_{\#X=n} S_X(E,t)\le t`$. The trivial bound one and Section 4 finish (1).

## 9. A bound for every row size

The limit in (1) and the eventual guarantee in (3) leave a separate question. Can even one small size lower the guarantee? Here we prove that the answer is no. We use the transform estimate and moment argument of Section 5 with a different polynomial kernel. This section is independent of Sections 6–8.

**Theorem 4.** For $`n\ge5`$, all rows and every $`u\ge1`$,

```math
|\{x\in[-1,1]:L_X(x)\le u\}|
\le \frac{\pi(u-7/18)}{\log n-61/100}.
\tag{24}
```

In particular, for $`c_1\ge0`$,

```math
\inf_{n\ge1}\inf_{\#X=n}|\{x\in[-1,1]:L_X(x)>c_1\log n\}|
=(2-\pi c_1)_+ .
\tag{25}
```

To deduce (25), fix $`0<c_1\le2/\pi`$. If $`u=c_1\log n<1`$ the small set is empty. This includes sizes one through four. Otherwise $`(61/100)u\le(122/(100\pi))\log n<(7/18)\log n`$, since $`7\pi/36>61/100`$. Thus (24) is strictly less than $`\pi u/\log n`$. Every finite row gives strictly more than $`2-\pi c_1`$ in this range, including at $`c_1=2/\pi`$. Section 4 supplies the reverse bound on the infimum. Larger coefficients follow by monotonicity, and at zero all rows give length two.

Consequently $`F(t)=\min(t,1)`$ for $`t\ge0`$. For any prescribed $`0<c_2<2`$, the largest coefficient for **every** size is $`(2-c_2)/\pi`$. The Chebyshev-only value from (4) is $`(2/\pi)\cos(\pi c_2/4)`$, strictly larger by strict concavity of cosine on $`[0,\pi/2]`$. At $`c_2=2`$ both coefficients are zero. Formula (25) does not evaluate the minimum length at each individual size.

### A spherical polynomial

For the rest of this section fix $`n\ge5`$. Put

```math
a=n^2/4,\qquad b=1+1/a,\qquad \alpha=\frac1{T_n(b)-1},\qquad
J(v)=\frac{1+\alpha(1-T_n(v))}{1+a(1-v)},\qquad
B(v)=\frac{1-J(v)}{1-v}.
```

The numerator of $`J`$ vanishes at $`b`$ and $`J(1)=1`$. Thus $`J,B`$ are polynomials of degrees at most $`n-1,n-2`$ respectively. We will use

```math
\alpha\le1/7\quad(n\ge5),\qquad
\alpha\le32/233\quad(n\ge8).
\tag{26}
```

In fact the Chebyshev differential equation gives $`(2k+1)T_n^{(k+1)}(1)=(n^2-k^2)T_n^{(k)}(1)`$ by differentiation. All Taylor coefficients at one are nonnegative. The first three nonconstant terms give

```math
T_n(1+4/n^2)-1\ge
4+\frac83(1-1/n^2)+\frac{32}{45}(1-1/n^2)(1-4/n^2).
```

The right hand side increases with $`n`$, exceeds seven at five and equals $`233/32`$ at eight.

Write $`W_k(v)=(1-T_k(v))/(1-v)`$ with continuous extension, so $`W_k(\cos\theta)=(\sin(k\theta/2)/\sin(\theta/2))^2`$. Hence $`0\le W_k\le k^2`$ on the interval. Since $`W_n(b)=a/\alpha`$,

```math
B(v)=\frac{a-\alpha W_n(v)}{1+a(1-v)}
=\frac{\alpha}{a}\frac{W_n(b)-W_n(v)}{b-v}>0\qquad(-1\le v\le1).
\tag{27}
```

### Legendre coefficients

Let $`P_j`$ denote the Legendre polynomial normalized by $`P_j(1)=1`$ in this subsection. We show that all Legendre coefficients of $`B`$ are nonnegative. The identities for orthogonality, the generating function and the three-term recurrence can be found at <https://dlmf.nist.gov/18.3#T1>, <https://dlmf.nist.gov/18.12#E11> and <https://dlmf.nist.gov/18.9#T1>.

First fix $`\ell\ge0`$ and set $`A_k=\frac12\int_{-1}^1 W_k(v)P_\ell(v)\,dv`$, including $`W_0=0`$. For $`k\le\ell`$, $`A_k=0`$ by degree. For $`k>\ell`$, the Chebyshev recurrence yields

```math
A_{k+1}-2A_k+A_{k-1}=\int_{-1}^1 T_k(v)P_\ell(v)\,dv\le0.
```

Indeed $`P_\ell(\cos\theta)`$ is a nonnegative linear combination of $`\cos(j\theta)`$, $`0\le j\le\ell`$. Compare coefficients in

```math
\sum_{\ell\ge0}P_\ell(\cos\theta)z^\ell
=(1-ze^{i\theta})^{-1/2}(1-ze^{-i\theta})^{-1/2}.
```

The product with $`\cos(k\theta)`$ uses only positive frequencies $`m`$. Their integrals against $`\sin\theta\,d\theta`$ on $`[0,\pi]`$ vanish for odd $`m`$ and equal $`2/(1-m^2)`$ for even $`m`$. Moreover $`|A_k|=O_\ell(1+\log k)`$ by integrating $`\min(k^2,2/(1-v))`$. The differences starting at $`A_{\ell+1}-A_\ell`$ are nonincreasing. A negative one would force at least linear decay, so all are nonnegative. This gives $`A_k\ge0`$ for every $`k`$.

For the divided difference $`D_j(v)=(P_j(b)-P_j(v))/(b-v)`$, the Legendre recurrence gives

```math
(j+1)(D_{j+1}-D_j)=
j(D_j-D_{j-1})+(2j+1)((b-1)D_j+P_j(v)).
```

Since $`D_0=0`$ and $`D_1=1`$, both $`D_j`$ and the forward differences have nonnegative Legendre coefficients by induction. Apply this to the expansion of $`W_n`$ in (27) to obtain the claim for $`B`$.

Put

```math
v(s)=xy+\sqrt{1-x^2}\sqrt{1-y^2}\cos s,\qquad
K(x,y)=\frac1\pi\int_0^\pi B(v(s))\,ds,\qquad
D=\tfrac12\int_{-1}^1 B(v)\,dv .
```

Odd powers of cosine average to zero. Thus $`K`$ is a symmetric polynomial of degree at most $`n-2`$ in each variable, and is pointwise positive by (27). The longitude average of $`P_j(v(s))`$ is $`P_j(x)P_j(y)`$ by the Legendre addition formula, <https://dlmf.nist.gov/14.18#E2>. The averaged identity is polynomial in $`x,y`$ and so extends from the open range of the formula to the whole square. The constant coefficient of $`B`$ is $`D`$. Integrating its expansion gives, for every finite real signed measure $`\rho`$,

```math
\mathcal E_K(\rho)\ge D\,\rho([-1,1])^2 .
\tag{28}
```

### Keeping part of the signed transform

For $`x=\cos\theta`$, $`y=\cos\phi`$ put $`v_\pm=\cos(\theta\mp\phi)`$, $`p^2=1-v_+`$ and $`q^2=1-v_-`$ with $`p,q\ge0`$. Then $`pq=|x-y|`$. For fixed $`x`$ define

```math
S_x(y)=\frac{J(v_+)+J(v_-)}{J(1)+J(2x^2-1)},\qquad \tau=7/18.
```

The odd powers of $`\sqrt{1-y^2}`$ cancel, so $`S_x`$ is polynomial of degree at most $`n-1`$ in $`y`$. It is positive on the interval and $`S_x(x)=1`$. We claim

```math
1-|x-y|K(x,y)\ge\tau S_x(y).
\tag{29}
```

By (27), $`B(v)\le a/(1+a(1-v))`$. Since $`1-v(s)=p^2\cos^2(s/2)+q^2\sin^2(s/2)`$, integrating this upper bound with $`r=\tan(s/2)`$ gives

```math
K(x,y)\le\frac{2a}{\pi}\int_0^\infty
\frac{dr}{1+ap^2+(1+aq^2)r^2}
=\frac{a}{\sqrt{(1+ap^2)(1+aq^2)}}.
```

The bound on $`pqK`$ is the geometric mean of $`ap^2/(1+ap^2)`$ and $`aq^2/(1+aq^2)`$. Bounding it by their arithmetic mean gives

```math
1-pqK\ge\frac12\left(\frac1{1+ap^2}+\frac1{1+aq^2}\right)
\ge\frac{J(v_+)+J(v_-)}{2(1+2\alpha)}\ge\tau S_x(y).
```

The last step uses (26) and $`J(1)+J(2x^2-1)\ge1`$. This also covers endpoints.

Use $`g,H,\nu`$ from Section 5. For each fixed nonnode $`x`$, partial fractions in $`z`$ give

```math
S_x(z)g(z)=\sum_j\frac{\mathop{\mathrm{sgn}}(P'(x_j))\nu_j S_x(x_j)}{z-x_j},
```

where $`P`$ is again the node polynomial. The degree bound makes the product proper. Evaluating at $`z=x`$ and using (29) yields

```math
H(x)-K\nu(x)\ge\tau\sum_j\frac{\nu_j S_x(x_j)}{|x-x_j|}
\ge\tau|g(x)|.
\tag{30}
```

Thus $`L_X(x)\le u`$ implies $`K\nu(x)\le(u-\tau)|g(x)|`$ off the nodes.

### The mean and the length bound

The substitution $`v=1-2r^2`$ in the mean of (27) gives

```math
D=\tfrac12\log(1+n^2/2)-
\alpha\int_0^1\frac{1-\cos(2n\arcsin r)}{r(1+n^2r^2/2)}\,dr .
```

The numerator is bounded by $`2\min(n^2r^2,1)`$ since $`|\sin(nu)|\le n|\sin u|`$. With $`s=nr`$ the integral is at most

```math
\int_0^1\frac{2s\,ds}{1+s^2/2}
+\int_1^\infty\frac{2\,ds}{s(1+s^2/2)}
=2\log(3/2)+\log3=\log(27/4).
```

Hence

```math
\log n-D\le\tfrac12\log2+\alpha\log(27/4)-\tfrac12\log(1+2/n^2)<61/100.
\tag{31}
```

For $`n\ge8`$ use $`0.347+(32/233)1.91<0.61`$. For $`5\le n\le7`$ use $`0.347+1.91/7-1/51<0.61`$ by $`\log(1+s)\ge s/(1+s)`$. The log upper bounds follow by summing the exponential series through degree nine at $`0.694`$ and $`1.91`$.

Now use the moment argument of Section 5 with $`f=1/(K\nu)`$ everywhere. This function is continuous and **positive even at the nodes**. For every probability $`\mu`$ matching the moments of $`\nu`$ through degree $`n-1`$ we have $`K\mu=K\nu`$. By (28) and symmetry,

```math
D\left(\int f\,d\mu\right)^2\le\mathcal E_K(f\mu)
\le\int f^2 K\mu\,d\mu=\int f\,d\mu.
```

The same convex hull with $`0\le s\le f(x)`$ gives a majorant $`Q\ge f`$ of degree at most $`n-1`$ with $`\int Q\,d\nu=1/D+\epsilon`$. By (30), $`|Qg|\ge1/(u-\tau)`$ on the small set off the nodes. Apply (12) to $`Qg`$, whose sum of absolute residues is $`1/D+\epsilon`$, and send $`\epsilon`$ to zero. The length is at most $`\pi(u-\tau)/D`$, proving (24) by (31). The gain in (30) is essential because the mean estimate (31) alone falls short of $`\log n`$.

### A larger margin at the critical level

A different multiplier gives, for $`n\ge5`$ and $`u\ge1`$,

```math
|\{x\in[-1,1]:L_X(x)\le u\}|
\le \frac{\pi(u-1/2)}{\log n-3/4}.
\tag{32}
```

Use $`a=n^2/6`$ and define $`b,\alpha,J,B,K,D`$ by the same formulas as above. The first three nonconstant Taylor terms now give

```math
T_n(1+6/n^2)-1\ge6+6(1-1/n^2)+\tfrac{12}5(1-1/n^2)(1-4/n^2)>12.
```

Thus $`\alpha<1/12`$, and (27)–(28) still hold. For the mean, the denominator in the integral after $`s=nr`$ has $`1+s^2/3`$ in place of $`1+s^2/2`$. The integral from zero to one is bounded by $`\int_0^1 2s\,ds=1`$ and the tail by $`\int_1^\infty 2\,ds/(s(1+s^2/3))=\log4`$. Hence

```math
\log n-D\le\tfrac12\log3+\alpha(1+\log4)<3/4
```

using $`\log3<1.1`$ and $`\log4<1.39`$.

In the definition of $`S_x`$ only, replace $`J`$ by

```math
R(v)=\frac{1-T_n(1-(1-\cos(\pi/n))(1+a(1-v)))}{2(1+a(1-v))}.
```

The numerator vanishes at $`b`$, so $`R`$ is polynomial of degree at most $`n-1`$, and $`R(1)=1`$. The argument of $`T_n`$ lies in $`[-1,1]`$ since

```math
(1+n^2/3)\sin^2(\pi/(2n))\le\pi^2/(4n^2)+\pi^2/12<1.
```

Consequently $`0\le R(v)\le1/(1+a(1-v))`$. The arithmetic–geometric mean step in (29) now gives $`1-pqK\ge(R(v_+)+R(v_-))/2\ge S_x(y)/2`$. Nonnegativity of $`S_x`$ suffices in (30). The same moment and residue estimates prove (32).

At $`u=(2/\pi)\log n`$, (32) gives superlevel length at least $`(\pi-3)/(2(\log n-3/4))`$. We do not determine the sharp rate of decay of the infimal length at this level.

The original kernel in (27) also admits a stronger multiplier. Return to $`a=n^2/4`$, $`b=1+1/a`$ and use in $`S_x`$ the polynomial

```math
R(v)=\frac{1-T_n(2(1+v)/(1+b)-1)}{2(1+a(1-v))}.
```

Again the numerator vanishes at $`b`$ and $`0\le R(v)\le1/(1+a(1-v))`$ on the interval. Now

```math
R(1)=\sin^2(n\arctan(\sqrt2/n))>24/25,
```

since $`\pi/2-1/5<\sqrt2(1-2/(3n^2))\le n\arctan(\sqrt2/n)<\pi/2`$ for $`n\ge5`$ and $`\sin(1/5)<1/5`$. The denominator in $`S_x`$ is at least $`R(1)`$, so (29) holds with $`\tau=12/25`$. With the unchanged mean estimate (31) we obtain

```math
|\{x\in[-1,1]:L_X(x)\le u\}|
\le\frac{\pi(u-12/25)}{\log n-61/100}\qquad(n\ge5,\ u\ge1).
\tag{33}
```

### Sharpening the denominator in (33)

For $`n\ge5`$ and $`u\ge1`$ we can improve (33) further to

```math
|\{x\in[-1,1]:L_X(x)\le u\}|
<\frac{\pi(u-12/25)}{\log n-11/20}.
\tag{34}
```

Keep $`a=n^2/4`$ and the last multiplier. We only need a better lower bound for the mean $`D`$. Write $`U_j(\cos s)=\sin((j+1)s)/\sin s`$. The Chebyshev recurrences give

```math
\sum_{k\ge1}W_k(v)z^k=\frac{z(1+z)}{(1-z)(1-2vz+z^2)},\qquad
\sum_{j\ge0}U_j(v)z^j=\frac1{1-2vz+z^2}.
```

Take the divided difference of the first series at $`b,v`$. Comparing coefficients in (27) gives $`B(v)=(2\alpha/a)\sum_{j=0}^{n-2}W_{n-1-j}(b)U_j(v)`$. The mean of $`U_j`$ against $`dv/2`$ is $`1/(j+1)`$ for even $`j`$ and zero for odd $`j`$. Therefore

```math
D=2\sum_{\substack{1\le k\lt n\\ k\ {\rm odd}}}
\frac{T_{n-k}(b)-1}{k(T_n(b)-1)}.
```

For $`h>0`$ and $`s\ge0`$ put

```math
r_h(s)=\frac{\cosh(h(1-s)_+)-1}{\cosh h-1},\qquad
f_h(s)=\frac{1-r_h(s)}s
```

with the continuous value at zero. The ratio $`r_h(s)`$ is nonincreasing in $`h`$. For $`s<1`$ write it as a squared ratio of hyperbolic sines and differentiate its logarithm, using that $`y\coth y`$ increases for $`y>0`$ by $`\sinh(2y)>2y`$. Also $`f_h`$ is convex, since it is the average for $`0\le v\le1`$ of the convex functions $`h\sinh(h(1-vs)_+)/(\cosh h-1)`$.

Take $`h=\sqrt8`$, so $`n\mathop{\mathrm{arcosh}} b\le h`$ by the series for cosh. Thus the ratio of Chebyshev differences in the sum for $`D`$ is $`r_{n\mathop{\mathrm{arcosh}} b}(k/n)\ge r_h(k/n)`$. Let $`m`$ be the least even integer at least $`n`$. For odd $`n`$ include the zero term at $`k=n`$. The odd $`k<m`$ give the midpoints $`k/n`$ of the cells of width $`2/n`$ covering $`[0,m/n]`$. Using convexity and $`f_h(s)=1/s`$ for $`s\ge1`$ gives

```math
\begin{aligned}
D&\ge 2H_m-H_{m/2}-\frac2n\sum_{\substack{1\le k\lt m\\ k\ {\rm odd}}}f_h(k/n)
\\ &\ge 2H_m-H_{m/2}-\log(m/n)-\int_0^1 f_h(s)\,ds
\\ &>\log n+\gamma+\log2-\int_0^1 f_h(s)\,ds.
\end{aligned}
```

For the strict inequality, $`2H_m-H_{m/2}-\log m`$ decreases to $`\gamma+\log2`$ along even integers since $`2/(m+1)<\int_m^{m+2}dx/x`$.

Set $`w_j=8^j/(2j)!`$. Expanding the nonnegative differences in the cosh series and integrating $`(1-(1-s)^{2j})/s`$ gives

```math
\int_0^1 f_h(s)\,ds=\frac{\sum_{j\ge1}w_j H_{2j}}{\sum_{j\ge1}w_j}<1.818 .
```

Indeed in $`\sum_j w_j(H_{2j}-1.818)`$ the first term is $`-1.272`$. The next four terms are less than $`0.708,0.450,0.092,0.011`$, respectively, by direct substitution. The remaining sum is at most $`\sum_{j\ge6}2jw_j<0.008`$ since its first term is $`8^6/11!`$ and consecutive ratios are at most $`8/(12\cdot13)`$. Finally $`\gamma+\log2\ge H_{10}-\log5-1/20>1.268`$ by the trapezoid bound on $`1/x`$ and $`\log5<1.61`$. This proves $`D>\log n-11/20`$ and hence (34).

The bounds (32) and (34) can be used together. At the critical level (34) gives superlevel length greater than $`(12\pi/25-11/10)/(\log n-11/20)`$ for $`n\ge5`$.

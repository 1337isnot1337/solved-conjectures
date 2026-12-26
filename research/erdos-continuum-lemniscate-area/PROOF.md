# Area of polynomial lemniscates with zeros in a continuum

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. How small can the area be?

Let $`K\subset\mathbb C`$ be a continuum, that is, a nonempty compact connected set. Write $`\gamma(K)`$ for its logarithmic capacity, or transfinite diameter. We use planar Lebesgue measure $`dA`$ and write $`|E|`$ for area. For a monic polynomial put

```math
P(z)=\prod_{j=1}^n(z-z_j),\qquad
L(P)=\{z\in\mathbb C:|P(z)|\le1\}.
```

We allow repetitions among the zeros. For $`0\lt c\lt1`$, let $`a(c)`$ be the infimum of $`|L(P)|`$ over all $`n\ge1`$, all continua $`K`$ with $`\gamma(K)=1-c`$ and all $`z_1,\ldots,z_n\in K`$.

Erdős and Netanyahu proved that $`L(P)`$ contains a disk of positive radius depending only on $`c`$. In §2 of *Extremal problems on polynomials* (1976), pp. 347–348, Erdős asks for estimates of the best guaranteed radius and area. We address the area question. See <https://static.renyi.hu/~p_erdos/1973-01.pdf#page=1>, <https://static.renyi.hu/~p_erdos/1973-01.pdf#page=3>, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=2>.

**Theorem 1.** There are absolute constants $`C_1,C_2>0`$ such that for every $`0\lt c\lt1`$ the following hold.

- Every polynomial and continuum as above satisfy $`|L(P)|\ge C_1c^2`$.
- There is a monic polynomial of some positive degree with all zeros in the real segment $`I_c=[-2(1-c),2(1-c)]`$ and $`|L(P)|\le C_2c^2`$.

In particular, if $`s(c)`$ is the infimum with $`K=I_c`$, then

```math
C_1c^2\le a(c)\le s(c)\le C_2c^2.
\tag{1}
```

The level $`|P|=1`$ has area zero, since it is the zero set of a nonzero real polynomial in two variables. We can use the open sublevel in proving (1). We explain the equivalence of the capacity conventions in Section 3.

The lower bound comes from an estimate on the exterior Green function $`G`$ of $`K`$. Its gradient can be large near a slit tip. A weak fourth-power bound still controls the integral of its square on a set of small area. In Section 4 we show how to apply this control on the polynomial sublevel, even though the measures that define the potentials can lie on sets of area zero. For the reverse inequality we redistribute mass near an endpoint of a segment. The part of the limiting sublevel off the segment then fits in a disk of radius $`O(c)`$.

Erdős also asks whether the area can approach $`\pi c^2`$ when the roots lie in the disk of radius $`1-c`$. The variance disk of Geng and Qiu already rules this out. Section 6 explains that implication and gives the order for the disk with the degree prescribed. We do not determine the best constants in (1) or the optimal guaranteed inradius.

Throughout, $`D=\{z:|z|\lt1\}`$, logarithms are natural, and $`C`$ denotes a positive absolute constant that may change from line to line. We write $`X\lesssim Y`$ for $`X\le CY`$ and $`X\asymp Y`$ for inequalities in both directions.

## 2. A weak endpoint for the inverse derivative

**Theorem 2.** If $`f:D\to\mathbb C`$ is holomorphic and injective, $`f(0)=0`$ and $`f'(0)=1`$, then for every $`L>0`$,

```math
\left|\left\{\zeta\in f(D): |(f^{-1})'(\zeta)|>L\right\}\right|
\le C L^{-4}.
\tag{2}
```

This is the weak form of Brennan's conjecture asked by Christopher J. Bishop, Question 5.1, <https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7780-11512_2006_Article_BF02384499.pdf#page=16>. Indeed, for any conformal bijection $`g:\Omega\to D`$, set $`p=g^{-1}(0)`$ and $`a=(g^{-1})'(0)`$. Applying (2) to $`f=(g^{-1}-p)/a`$ gives

```math
|\{w\in\Omega:|g'(w)|>L\}|\le C|a|^{-2}L^{-4},
```

since $`(f^{-1})'(\zeta)=a g'(p+a\zeta)`$.

### Counting critical points

We use the critical-point method of OpenAI, *Brennan's conjecture and sharp inverse-square integral means*, Lemma 5.5, <https://raw.githubusercontent.com/openai/math/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf#page=19>, in the form developed by Binder, Ivrii, Prause and Smirnov, *Brennan's Conjecture and the Universal Integral Means Spectrum*, §2, <https://arxiv.org/pdf/2610.23853v2#page=7>. The endpoint proof is a short extension of their argument. We integrate their count at each height with a smooth truncation.

First suppose $`f`$ extends univalently to a neighborhood of $`\overline D`$. With $`r=|z|`$ and $`s=1-r^2`$, set on the punctured disk

```math
T=\frac r{|f'(z)|},\qquad y=\log T,\qquad
B=f+\frac{sf'}{2\bar z},\qquad J=|B_z|^2-|B_{\bar z}|^2.
```

For any nonnegative nondecreasing $`C^1`$ function $`F`$ on $`[0,\infty)`$ with $`F(t)=O(t^{2+\eta})`$ at zero for some $`\eta>0`$, **equation (2.10) of Binder–Ivrii–Prause–Smirnov** with $`k=1`$, <https://arxiv.org/pdf/2610.23853v2#page=8>, immediately gives, by integration against $`dF(h/2)`$ and the area formula,

```math
\int_D F(T)J\,dA\le0.
\tag{3}
```

Here are the details of the count and the integration. Fix a regular value $`\xi`$ of $`B`$ outside $`f(\partial D)`$. The excluded values form a null set by Sard's theorem and smoothness of the boundary curve. The fiber is finite, since $`|B|\to\infty`$ at zero, $`B=f`$ on the boundary, and regular preimages are isolated. For $`V_\xi=s/|f-\xi|`$ and $`\ell=\log V_\xi`$,

```math
\partial_z\ell=\frac{\bar z(\xi-B)}{s(f-\xi)},\qquad
\Delta\ell=-4/s^2.
```

Thus the fiber consists of the critical points of $`V_\xi`$ away from its possible pole. Zero is never critical when defined, by differentiating $`\log s-\log|f-\xi|`$ there. At each critical point $`V_\xi=2T`$. The real Jacobian of $`\partial_z\ell`$ has the sign of $`J`$ there and equals $`-\det(D^2\ell)/4`$. Hence $`J>0`$ means a saddle, and $`J\lt0`$ a maximum.

At a positive regular height $`h`$, include a pole in $`\{V_\xi>h\}`$ if present. Each component has compact closure in $`D`$ and smooth boundary. A hole would give an interior minimum of $`\ell`$ below $`\log h`$, since the values just across the inner boundary decrease and a pole only gives blowup. This contradicts $`\Delta\ell\lt0`$. On the single boundary curve the inward gradient has winding number one. Each maximum and each pole has index $`+1`$ and each saddle index $`-1`$. At a pole this follows from the singular term $`-\log|z-z_0|`$. Thus maxima minus saddles in a component equals one minus the number of poles there, which is nonnegative by injectivity.

Integrating the resulting count over heights gives the sum of $`F(T)`$ at maxima at least as large as the sum at saddles. The finitely many critical heights do not affect this integration. Apply the area formula on the two signs of $`J`$ separately and exhaust the punctured disk by annuli. Absolute integrability follows from $`J=O(r^{-4})`$, $`T=O(r)`$ near zero and the assumed decay of $`F`$. This proves (3).

### The truncation

Write $`A=zf''/f'-1`$. Differentiating $`B`$ gives $`B_z=(f'+sf''/\bar z)/2`$ and $`B_{\bar z}=-f'/(2\bar z^2)`$. Since $`r y_r=-\Re A`$ and $`r^2|\nabla y|^2=|A|^2`$,

```math
T^2J=\frac{|1+sA|^2-1}{4r^2}
=-\frac{s}{2r}y_r+\frac{s^2}{4}|\nabla y|^2.
```

For the two tests below take $`F(T)=T^2 h''(y)`$, with primes denoting differentiation in $`y`$. The function $`y`$ is harmonic away from zero. After multiplication by $`h''(y)`$, the two terms on the right become $`-s\,\partial_r h'(y)/(2r)`$ and $`s^2\Delta h(y)/4`$. Integrate the first in polar coordinates and transfer the Laplacian in the second. Since $`s'=-2r`$ and $`\Delta(s^2)/4=4r^2-2`$, (3) gives

```math
0\ge\int_D F(T)J\,dA
=\int_D\big[(2-4s)h(y)-h'(y)\big]\,dA.
\tag{4}
```

At $`r=1`$, both $`s^2`$ and its derivative vanish, and the radial term has a factor $`s`$. At an inner circle tending to zero the boundary terms vanish since $`h,h',h''=O(r)`$ and $`|\nabla y|=O(1/r)`$.

First take $`h=e^y=T`$, so $`F(T)=T^3`$. Then $`\int_D(4r^2-3)T\,dA\le0`$. The coefficient is bounded below by a positive constant on $`r\ge9/10`$. On the smaller disk $`T`$ is uniformly bounded by Koebe distortion, $`|f'|\ge(1-r)/(1+r)^3`$. Consequently $`\int_D T\,dA\le C`$, and $`sT\le16`$ gives $`\int_D sT^2\,dA\le C`$.

Now fix $`R>0`$ and put

```math
h(y)=\frac{T^2}{1+T/R},\qquad u=\frac{T}{T+R},\qquad q=4-5u+2u^2.
```

Then $`u'=u(1-u)`$, $`h'=(2-u)h`$ and $`h''=qh`$. Here $`q\ge1`$, $`F(T)=O(T^4)`$ at zero and

```math
\frac{1}{T^2h}\frac{d}{dy}F(T)
=(4-u)q+(-5+4u)u(1-u)\ge3-\frac54>0.
```

This verifies the hypotheses of (3). By (4),

```math
\int_D uh\,dA\le4\int_D sh\,dA\le4\int_D sT^2\,dA\le C.
```

On $`T\ge R`$ we have $`uh\ge RT/4`$, so $`|\{T\ge R\}|\le C/R^2`$. For $`r\ge1/2`$, the condition $`|f'|\lt1/L`$ implies $`T>L/2`$. For $`r\le1/2`$ distortion gives $`|f'|\ge4/27`$. Increasing the constant for bounded $`L`$ proves

```math
|\{z\in D:|f'(z)|\lt1/L\}|\le C L^{-2}.
```

For general $`f`$ apply this to $`f(\rho z)/\rho`$. The set on the left restricted to $`|z|\lt\rho`$ has area at most $`\rho^2 C L^{-2}`$. Let $`\rho\uparrow1`$ and change variables by $`f`$, whose area Jacobian on the set is at most $`L^{-2}`$. This proves (2).

The exponent is sharp even on a bounded image. The map $`f(z)=z+z^2/2`$ is injective in $`D`$ since two distinct preimages would sum to $`-2`$. Here $`|f'|=|z+1|`$. Integrating $`|z+1|^2`$ on a fixed inward sector of radius $`1/L`$ at $`-1`$ gives image area at least a constant times $`L^{-4}`$ for large $`L`$. The fourth moment of the inverse derivative diverges.

## 3. Capacity and the exterior gradient

Fill the bounded complementary components of a nondegenerate continuum $`K`$ to obtain $`\widehat K`$. The unbounded component together with infinity is simply connected on the sphere, since its complement is connected. Take a conformal map

```math
\Phi:D\to\widehat{\mathbb C}\setminus\widehat K,\qquad
\Phi(w)=\gamma/w+O(1)\quad(w\to0),\qquad \gamma>0.
```

Set $`G(\Phi(w))=-\log|w|`$ for $`w\ne0`$ and $`G=0`$ on $`\widehat K`$. This defines a continuous function on the plane. Indeed, a sequence approaching a finite boundary point must have preimages tending in modulus to one, by compactness on smaller closed disks. The function is harmonic in the exterior and subharmonic everywhere by the local mean inequality at its zeros.

We have $`G\in W^{1,2}_{\mathrm{loc}}`$, with gradient zero almost everywhere on $`\widehat K`$. To see this, use $`(G-\epsilon)_+`$, which vanishes near $`\widehat K`$. Over a bounded region the nonzero gradients have squared integrals bounded by

```math
\int_{\rho\lt|w|\lt1}|w|^{-2}\,dA(w)
```

for some $`\rho>0`$ independent of $`\epsilon`$, by conformal change of variables. As $`\epsilon\downarrow0`$ these gradients converge locally in $`L^2`$ by dominated convergence.

### The capacity convention

For a finite compactly supported measure $`\lambda`$ write $`U_\lambda(z)=\int\log|z-a|\,d\lambda(a)`$. Then $`\omega=\Delta G/(2\pi)`$ is a probability measure supported on $`\partial\widehat K\subset K`$, and

```math
G=U_\omega-\log\gamma.
```

Indeed $`G=\log|z|-\log\gamma+O(1/|z|)`$ at infinity with a differentiable harmonic remainder of gradient $`O(|z|^{-2})`$. Flux through large circles gives the mass. Since $`\Delta\log|z|=2\pi\delta_0`$, the difference $`G-U_\omega`$ is harmonic in distributions and constant by its limit at infinity. The identity holds pointwise by taking shrinking disk averages of the subharmonic representatives. In particular $`U_\omega`$ is continuous and $`\omega`$ has no atoms.

We will use the following integration by parts. If $`W`$ is continuous and locally in $`W^{1,2}`$, $`\Delta W`$ is a compactly supported signed measure, and at infinity $`W=O(1)`$, $`\nabla W=O(|z|^{-2})`$, then

```math
\int_{\mathbb C}|\nabla W|^2\,dA=-\int_{\mathbb C}W\,d(\Delta W).
```

Test against $`W`$ times a smooth cutoff equal to one on radius $`R`$, zero beyond $`2R`$, with gradient $`O(1/R)`$. Mollification of this test gives both uniform and Sobolev convergence. The cutoff derivative contributes $`O(1/R)`$ as $`R\to\infty`$.

For completeness, let $`d_j(K)`$ be the supremum over $`j`$ points of $`K`$ of the geometric mean of the $`\binom j2`$ pairwise distances. We verify that $`d_j(K)\to\gamma`$. Independent samples from $`\omega`$ give expected log geometric mean $`\int U_\omega\,d\omega=\log\gamma`$, so $`d_j(K)\ge\gamma`$. Conversely, spread each point of a maximizing tuple uniformly over a circle of radius $`\epsilon`$ centered there and let $`\lambda`$ be the average of the resulting circle probabilities. A circle centered at $`a`$ has potential $`\log\max(\epsilon,|z-a|)`$ by the circular mean formula. Thus $`U_\lambda`$ is locally Lipschitz. By subharmonicity, averaging the off-diagonal terms cannot decrease them. Integration by parts with $`W=U_\lambda-U_\omega`$ gives the second inequality below.

```math
\frac{j-1}{j}\log d_j(K)+\frac{\log\epsilon}{j}
\le \int U_\lambda\,d\lambda
\le 2\int U_\omega\,d\lambda-\log\gamma
\le \log\gamma+2\sup_{\mathop{\mathrm{dist}}(z,K)\le\epsilon}G(z).
```

Here the mixed integrals agree by symmetry of the kernel. Let $`j\to\infty`$ and then $`\epsilon\downarrow0`$. This identifies the coefficient $`\gamma`$ with the transfinite diameter.

The map $`w\mapsto b(w+w^{-1})`$ takes the punctured disk conformally onto the exterior of $`[-2b,2b]`$ for $`b>0`$, by solving the quadratic for the unique root of modulus less than one. A segment therefore has capacity one quarter of its length. Projection of a connected set onto the line through any two of its points covers the interval between them and cannot increase the distance products. Consequently

```math
\gamma\le\mathop{\mathrm{diam}}K\le4\gamma.
```

The same projection argument bounds any connected set of finite transfinite diameter, and taking its closure preserves the finite product suprema. Thus the continuum convention in Theorem 1 also covers the connected sets of the question.

### The gradient bound

For $`1/2\le\gamma\lt1`$ we claim

```math
|\{z\in\mathbb C:|\nabla G(z)|>L\}|\le C L^{-4}\qquad(L>0).
\tag{5}
```

For $`a\in K`$ the function $`f_a(w)=\gamma/(\Phi(w)-a)`$ is univalent in $`D`$ with $`f_a(0)=0`$, $`f_a'(0)=1`$. At $`z=\Phi(w)`$, with $`r=|w|`$,

```math
|\nabla G(z)|=\frac1{r|\Phi'(w)|}
=\frac{|f_a(w)|^2}{\gamma r |f_a'(w)|}.
```

For $`r\lt1/2`$ the Koebe bounds $`|f_a(w)|\le r/(1-r)^2`$ and $`|f_a'|\ge(1-r)/(1+r)^3`$ give $`|\nabla G(\Phi(w))|\le Cr`$. Hence the fourth moment on this part of the exterior is bounded by $`C\int_{|w|\lt1/2}r^2r^{-2}\,dA(w)`$.

For $`r\ge1/2`$ choose $`a`$ from two fixed diametral points of $`K`$ so that $`|z-a|\ge\gamma/2`$. In the coordinate $`\zeta=f_a(w)`$, Koebe growth from below gives

```math
2/9\le r/(1+r)^2\le|\zeta|\le2,\qquad
dA(z)=\gamma^2|\zeta|^{-4}dA(\zeta).
```

Thus $`|\nabla G(z)|\le C|(f_a^{-1})'(\zeta)|`$ and the area change is bounded. Summing (2) for the two choices proves (5).

## 4. Localizing the energy on the polynomial sublevel

Assume $`\gamma=1-c\ge1/2`$. Let $`\mu`$ be the empirical probability of the roots, counted with multiplicity. Write

```math
U=U_\mu=\frac1n\log|P|,\qquad V=\max(U,0),\qquad u=\max(-U,0),
\qquad E=\{U\lt0\},\quad A=|E|,\quad\delta=-\log\gamma.
```

The function $`V`$ is continuous, locally Lipschitz and subharmonic, vanishing in neighborhoods of the roots. As in Section 3 its Laplacian divided by $`2\pi`$ is a probability $`\nu`$ supported on $`\partial E`$, and $`V=U_\nu`$ since $`V-\log|z|\to0`$ at infinity.

Because $`U_\omega=-\delta`$ on $`K`$, symmetry of the logarithmic kernel gives $`\int U\,d\omega=-\delta`$ and $`\int V\,d\omega=\int(G-\delta)\,d\nu`$. All mixed integrals are finite by continuity of $`U_\omega`$ and $`U_\nu`$ and boundedness above of the kernel on compact sets. In particular,

```math
\begin{aligned}
H&:=\int u\,d\omega=\delta+\int V\,d\omega=\int G\,d\nu\ge\delta,
\\ \int_{\mathbb C}|\nabla(G-V)|^2\,dA
&=2\pi\left(\int V\,d\omega+\int G\,d\nu\right)=2\pi(2H-\delta).
\end{aligned}
\tag{6}
```

For the second line use Section 3 with $`W=G-V`$. The difference tends to $`\delta`$ with gradient $`O(|z|^{-2})`$ and $`\Delta W=2\pi(\omega-\nu)`$. Each function vanishes on the support of its own Laplacian.

### A local bound for the deficit

If $`A\ge\pi/1024`$, the desired lower bound is immediate. Assume henceforth that $`A\lt\pi/1024`$. Denote the average over a disk $`B`$ by $`m_B`$, its concentric dilation by $`jB`$, and the centered Hardy–Littlewood maximal operator over disks by $`M`$. We will prove

```math
H\le C\int_E M(|\nabla V|)\,M(|\nabla G|)\,dA.
\tag{7}
```

Fix $`x\in K\cap E`$, let $`d=\mathop{\mathrm{dist}}(x,E^c)`$, $`B=B(x,d)`$, and choose $`y\in\partial E`$ with $`|x-y|=d`$. In particular $`U(y)=0`$. For a logarithmic potential finite at $`b`$, its circular mean at radius $`t`$ minus its value at $`b`$ is

```math
\int\log^+\frac t{|b-a|}\,d\lambda(a),\qquad \log^+v=\max(\log v,0).
```

This follows by averaging a single logarithm first. We apply it to $`U`$ and $`G`$, whose additive constants cancel.

- At $`y`$, for $`4d\le t\le6d`$, each root in $`2B`$ contributes at least $`\log(4/3)`$ per unit mass. Averaging these circles with area weight and using $`U\le V`$ gives $`\mu(2B)\le C m_{7B}V`$. Also $`m_{2B}|U|\le C m_{7B}V`$, since on $`B(y,3d)\supset2B`$ the integral of $`U`$ is nonnegative by subharmonicity.
- At $`x`$, for $`2d\le t\le3d`$, the same argument gives $`\omega(B)\le C m_{4B}G`$. At any $`a\in K\cap2B`$, average instead over $`d\le t\le2d`$. Since $`G(a)=0`$ and the displayed integral increases with $`t`$, we get $`\int\log^+(d/|z-a|)\,d\omega(z)\le C m_{4B}G`$.

For $`z\in B`$ other than a root, compare $`U(z)`$ with its average on $`B(z,d)\subset2B`$. Only mass in $`2B`$ can contribute to the difference, and the circular means increase with radius. Hence

```math
u(z)\le 4m_{2B}|U|+\int_{2B}\log^+\frac d{|z-a|}\,d\mu(a).
```

The roots are $`\omega`$-null. Integrate over $`B`$ against $`\omega`$, interchange the nonnegative kernel integrals and use both pairs of bounds above. This gives

```math
\int_B u\,d\omega\le C(m_{7B}V)(m_{4B}G).
\tag{8}
```

Since $`V=0`$ on $`B`$, the $`L^1`$ Poincaré inequality on $`7B`$ gives $`m_{7B}V\le Cd\,m_{7B}|\nabla V|`$. Indeed, $`B`$ occupies a fraction $`1/49`$ of $`7B`$, so the mean oscillation controls the mean. For $`G`$ we use connectedness instead of a positive area fraction. We have $`4d\lt1/8`$ by $`\pi d^2\le A`$, and some point of $`K`$ is at distance at least $`1/4`$ from $`x`$ by the diameter bound. Every circle about $`x`$ of radius $`t\le4d`$ meets $`K`$. For almost every such radius the continuous restriction of $`G`$ is absolutely continuous by Sobolev slicing in polar coordinates on annuli. Starting at a zero shows that its maximum is bounded by the line integral of $`|\nabla G|`$ over the circle. Integrating with weight $`2\pi t\le8\pi d`$ gives $`m_{4B}G\le Cd\,m_{4B}|\nabla G|`$.

Apply the $`5r`$ covering lemma to the disks $`B(x,d/5)`$ for $`x\in K\cap E`$. A countable disjoint subfamily has fivefold enlargements covering $`K\cap E`$. For every point of a selected small disk the two gradient averages are bounded by constant multiples of the corresponding maximal functions there, by enlarging and recentering. The factor $`d^2`$ is proportional to the area of the small disk. Thus (8) is bounded by a constant times the integral of the product on that disk. Summing proves (7), since all small disks lie in $`E`$ and $`u\,d\omega`$ is carried by $`K\cap E`$.

### Finishing the lower estimate

Put $`X=M(|\nabla G|)`$, $`Y=M(|\nabla(V-G)|)`$. From (5), the part of $`|\nabla G|`$ above $`L/2`$ has $`L^1`$ norm at most $`C L^{-3}`$ by integration of its tail. The weak $`(1,1)`$ maximal theorem applied to that part gives $`|\{X>L\}|\le C L^{-4}`$. Consequently

```math
\int_E X^2\,dA\le\int_0^\infty 2t\min(A,Ct^{-4})\,dt\le C\sqrt A.
```

By (6) and the $`L^2`$ maximal theorem, $`\|Y\|_2\le C\sqrt H`$. Since $`M(|\nabla V|)\le X+Y`$, (7) and Cauchy–Schwarz give

```math
H\le C\sqrt A+C A^{1/4}\sqrt H\le C'\sqrt A+H/2.
```

Thus $`c\le-\log(1-c)=\delta\le H\le C\sqrt A`$, as required.

For $`1/8\le\gamma\lt1/2`$, dilate $`K`$ and the roots by $`b=1/(2\gamma)\le4`$. The monic polynomial $`b^nP(z/b)`$ has its roots in a continuum of capacity $`1/2`$, and its open unit sublevel is the $`b`$-dilate of $`\{|P|\lt b^{-n}\}`$, of area after dilation at most $`16A`$. This gives an absolute positive lower bound on $`A`$. For $`\gamma\lt1/8`$, the diameter of $`K`$ is less than $`1/2`$. The open disk of radius $`1/2`$ at any root is then in $`E`$. These bounds complete the lower half of Theorem 1.

## 5. An upper bound on a segment

We show that one can take $`C_2=16\pi`$ in Theorem 1. The case $`c\ge1/4`$ follows from $`P(z)=z`$. For $`0\lt c\lt1/4`$ put

```math
m=\sqrt{\frac c{1-c}},\qquad
\lambda=\log\frac{1+m}{1-m},\qquad b=1-2c,\qquad a=2.
```

Then $`m=\tanh(\lambda/2)`$, $`a=2b\cosh\lambda`$ and $`a-2b=4c`$. Start with $`F=[-2b,2b]`$ and extend one end to get $`K=[-2b,a]`$. This segment has length $`4(1-c)`$. We translate it to $`I_c`$ at the end.

Jaime Nistal and Codex (OpenAI) moved Chebyshev zeros to an endpoint in their counterexample to a degree-dependent lower bound on the capacity-one interval $`[-2,2]`$. Their Theorem 1 gives area $`O(j^{-8})`$ in degrees $`j^7`$, <https://conjectures.nist.al/papers/ghra-interval-lemniscate-area/paper.pdf#page=1>. They credit Erdős, Herzog and Piranian for the earlier real-axis device, <https://static.renyi.hu/~p_erdos/1958-05.pdf#page=8>. Here we prescribe the capacity deficit and redistribute mass continuously before passing to finite products.

### A probability and its potential

Let $`\omega_0,\omega_a`$ be the images under $`\theta\mapsto2b\cos\theta`$ of $`d\theta/(2\pi)`$ on $`[0,2\pi]`$ and of the same measure times the Poisson kernel

```math
\frac{\sinh\lambda}{\cosh\lambda-\cos\theta}.
```

The kernel has mean one and maximum $`1/m`$. Thus

```math
\mu=\omega_0-m\omega_a+m\delta_a
```

is a probability on $`K`$. For $`z\notin K`$ write $`z=b(w+w^{-1})`$ with $`w=e^{u+iv}`$, $`u>0`$. Factoring

```math
z-2b\cos\theta=bw(1-e^{i\theta}/w)(1-e^{-i\theta}/w)
```

and using the Fourier moments $`e^{-|k|\lambda}`$ of the kernel gives

```math
U_{\omega_0}(z)=\log b+u,\qquad
U_{\omega_a}(z)=\log b+u+2\log|1-e^{-\lambda}/w|.
```

Indeed one may integrate the convergent logarithm series term by term since $`|w|>1`$. Factoring $`z-a=b(w-e^\lambda)(w-e^{-\lambda})/w`$ now yields

```math
U_\mu(z)=\beta+u-mg,\qquad
\beta=\log b+m\lambda,\qquad
g=\log\left|\frac{e^\lambda w-1}{w-e^\lambda}\right|.
```

Since $`b=(1-c)(1-m^2)`$,

```math
\beta=\log(1-c)+(1+m)\log(1+m)+(1-m)\log(1-m)
\ge\log(1-c)+m^2>0.
```

The sum of the last two terms has derivative $`\log((1+m)/(1-m))\ge2m`$ and vanishes at zero. Also $`-\log(1-c)\lt c/(1-c)`$.

### Confinement off the segment

Put $`D_\pm=\cosh(u\pm\lambda)-\cos v`$. The factorizations above give

```math
e^{2g}=\frac{D_+}{D_-},\qquad |z-a|=2b\sqrt{D_+D_-},\qquad
|z-a|\sinh g=2b\sinh u\,\sinh\lambda.
```

For the last identity subtract the two $`D_\pm`$. If $`U_\mu(z)\le0`$ then $`g\ge(u+\beta)/m`$. By the addition law and convexity,

```math
\sinh g\ge \cosh(\beta/m)\sinh(u/m)
\ge \cosh(\beta/m)\frac{\sinh u}{m}.
```

Consequently the nonpositive set off $`K`$ lies in the closed disk about $`a`$ of radius

```math
\frac{2bm\sinh\lambda}{\cosh(\beta/m)}
=\frac{4c}{\cosh(\beta/m)}\lt4c.
```

Tzachristas, Proposition 5.2 and Remark 5.3, <https://arxiv.org/pdf/2609.06050v1#page=6>, give the general empirical approximation argument. For a segment the following direct proof suffices.

For fixed $`c`$, choose equal-weight empirical probabilities on $`K`$ tending weakly to $`\mu`$, for example by taking the quantiles at $`(j-1/2)/n`$ for $`1\le j\le n`$. The quantile function is bounded and monotone, so midpoint sums of continuous functions composed with it converge to the required integrals. Let $`P_n`$ be the corresponding monic products. At every $`z\notin K`$ the kernel is continuous on $`K`$, so $`n^{-1}\log|P_n(z)|\to U_\mu(z)`$. All $`L(P_n)`$ lie in the closed unit neighborhood of $`K`$. Since $`|K|=0`$, reverse Fatou applied to their indicators gives

```math
\limsup_{n\to\infty}|L(P_n)|
\le|\{z\notin K:U_\mu(z)\le0\}|
\le\frac{16\pi c^2}{\cosh^2(\beta/m)}\lt16\pi c^2.
```

This strict margin gives a finite degree with the required area. Translating the roots by $`-2c`$ puts them in $`I_c`$ and preserves area. This proves Theorem 1.

## 6. Zeros in a disk

### The proposed area test

For $`R=1-c`$ suppose $`|z_j|\le R`$ and write $`b=n^{-1}\sum_j z_j`$. **Geng and Qiu, Lemma 3.1, (3.2) and its proof**, <https://arxiv.org/pdf/2609.06461#page=5>, already give a disk large enough to answer the test on p. 348 of Erdős's paper. Their variance inequality uses no small-inradius assumption in this step. Indeed the arithmetic–geometric mean inequality gives

```math
|P(z)|^{2/n}\le \frac1n\sum_j |z-z_j|^2
=|z-b|^2+\frac1n\sum_j|z_j|^2-|b|^2.
```

The disk centered at $`b`$ with squared radius $`1-R^2+|b|^2`$ lies in $`L(P)`$. Hence

```math
|L(P)|\ge\pi(2c-c^2)=\pi c^2+2\pi c(1-c)>\pi c^2.
```

The positive gap for each fixed $`c`$ rules out the proposed approximation.

### Dependence on degree and radius

Let $`d_n(c)`$ and $`t_n(c)`$ denote the infima of $`|L(P)|`$ in degree $`n`$ when the zeros satisfy $`|z_j|\le R`$ and $`|z_j|=R`$, respectively.

**Proposition 3.** Uniformly for $`n\ge1`$ and $`0\lt c\lt1`$, with $`Y=\min(n,\log(1/c))`$,

```math
d_n(c)\asymp t_n(c)\asymp\frac1{\log(2+Y)}.
\tag{9}
```

In particular, the disk infimum over all degrees is of order $`1/\log\log(1/c)`$ as $`c\downarrow0`$.

This is an application of earlier methods. See Krishnapur, Lundberg and Ramachandran, Theorems 1 and 2, for the unit disk lower bound and levels above one, <https://arxiv.org/pdf/2503.18270#page=5>, and Pendyala, Theorem 1.1, for the sharp unit disk order, <https://arxiv.org/pdf/2606.17097#page=2>. Scaling $`z=Rw`$ converts our threshold into $`R^{-n}`$ for a monic polynomial in $`w`$. We track both parameters.

### Lower bound in (9)

The variance bound suffices for $`c\ge1/2`$. Otherwise put $`a_j=z_j/R`$, $`\tau=-\log R`$ and define on $`D`$

```math
F(w)=-\frac1n\sum_j\log(1-\bar a_j w),\qquad F(0)=0.
```

The logarithms vanish at zero. Since $`|1-\bar a_j w|^2-|w-a_j|^2=(1-|a_j|^2)(1-|w|^2)\ge0`$,

```math
n^{-1}\log|P(Rw)|\le-\tau-\Re F(w).
```

If $`\max_{|w|\le1/4}|\Re F(w)|\le\tau/2`$, the disk of radius $`R/4`$ suffices. Otherwise choose $`r\in[1/4,1/3]`$ such that $`F`$ has no zeros on $`|w|=r`$. Let $`q`$ count the distinct zeros of $`\Re F`$ on that circle. We claim $`q\le C(1+Y)`$.

First, the zeros are solutions of $`|\prod_j(1-\bar a_j r e^{it})|^2=1`$. This is a trigonometric equation of degree at most $`n`$ and cannot hold identically by the maximum principle and our case assumption. Thus $`q\le2n`$. For the other bound use the strip argument in Nazarov, Polterovich and Sodin, Lemma 2.13, <https://arxiv.org/pdf/math/0402412#page=11>. The real trace $`\Re F(re^{it})`$ extends holomorphically in $`t`$ as

```math
\frac12\left(F(re^{it})+\overline{F(re^{i\bar t})}\right).
```

On $`|\Im t|\lt\log(3/2)`$ its modulus is at most $`\log2`$ by the logarithm series. At some real $`t_0`$ its modulus exceeds $`\tau/2`$ by the maximum principle. Map $`D`$ conformally onto the strip with zero sent to $`t_0`$. The interval $`[t_0-\pi,t_0+\pi]`$ lifts inside a disk of fixed radius $`\rho\lt1`$ by translation invariance. Jensen's formula gives $`q\log(1/\rho)\le\log(2\log2/\tau)`$. Since $`\tau\ge c`$, the claim follows.

We include the area argument of Nazarov, Polterovich and Sodin, Theorem 2.3 and Lemma 2.6, <https://arxiv.org/pdf/math/0402412#page=7> through <https://arxiv.org/pdf/math/0402412#page=11>. For $`f(w)=F(rw)`$, let $`\Omega(t)`$ be the largest net increase of a continuous argument of $`f`$ on a counterclockwise arc of $`|w|=t`$, allowing a full turn. Use radii with no zeros on the circle. Then $`\Omega(t)\ge2\pi`$ by the argument principle, and $`\Omega(1)\le(q+1)\pi`$ by dividing an arc at zeros of the real part.

For any such analytic $`f`$ on a neighborhood of $`\overline D`$ with $`f(0)=0`$ and no boundary zero, we show by induction that $`\Omega(1)\le M=2\pi\,2^k`$, $`k\ge0`$, implies

```math
|\{w\in D:\Re f(w)>0\}|\ge\frac{b_0}{k+1}
```

for an absolute $`b_0>0`$. Let $`s`$ be the supremum of radii in $`(0,1)`$ with $`\Omega(t)\le M/2`$, or zero for the empty set. For $`k=0`$ necessarily $`s=0`$. If $`s>0`$, induction after rescaling along radii tending to $`s`$ gives area at least $`b_0s^2/k`$ inside radius $`s`$. If $`s=1`$ this suffices.

Set $`\delta=(1-s)/2`$ and let $`E_+`$ be the positive set of $`\Re f`$ in $`s\lt|w|\lt s+\delta`$. On almost every circle of this annulus the argument traverses an interval of length at least $`M/2`$. For $`k\ge1`$ this length $`M/2`$ is a whole number of periods, so the total variation on the part with positive real part is at least $`M/4`$. Indeed every intervening angle with positive cosine must be crossed. For $`k=0`$ use the full turn. Integrating in radius gives

```math
M\delta/4\le\int_{E_+}|\nabla\arg f|\,dA.
```

Factor $`f=e^g\prod_\zeta(w-\zeta)`$ over the interior zeros with multiplicity. There are at most $`M/(2\pi)`$ of them. Each linear factor has increasing argument on the boundary. The counterclockwise arc from a minimum to a maximum of $`\Im g`$ thus bounds its oscillation by $`M`$. By the harmonic gradient estimate, $`|\nabla\Im g|\le CM/\delta`$ throughout the annulus. Also $`\int_{E_+}|w-\zeta|^{-1}dA\le C\sqrt{|E_+|}`$ by splitting at radius $`\sqrt{|E_+|}`$. Therefore

```math
M\delta/4\le CM\left(|E_+|/\delta+\sqrt{|E_+|}\right),
```

which gives $`|E_+|\ge b_1(1-s)^2`$ for an absolute $`b_1>0`$. Choose $`b_0\le b_1`$. This proves the base case and the induction step since $`s^2/k+(1-s)^2\ge1/(k+1)`$ for $`k\ge1`$.

Taking the least admissible $`k`$ gives $`k+1\le C\log(2+Y)`$. Mapping the positive set back by $`w\mapsto Rrw`$ costs only an absolute area factor since $`Rr\ge1/8`$. This proves the lower bound for $`d_n(c)`$.

### Upper bound in (9)

We use Pendyala's idea of separating zero from most of the disk by a polynomial. See Lemmas 2.1 and 2.3 and the construction for every sufficiently large degree in Proposition 4.1, <https://arxiv.org/pdf/2606.17097#page=3>, <https://arxiv.org/pdf/2606.17097#page=6> and <https://arxiv.org/pdf/2606.17097#page=12>. The quantitative bounds behind his (51)–(52) allow the same construction in comparable degrees. We multiply factors of such degrees to handle arbitrarily large $`n`$ at a fixed radius. The proof below uses an elementary separation argument and reflection to place the roots on the circle.

**Separation.** For $`0\lt\epsilon\lt1/10`$ let

```math
K_\epsilon=\{w:|w|\le1-3\epsilon,\ \mathop{\mathrm{dist}}(w,[0,9])\ge\epsilon\}.
```

The omitted area in $`D`$ is $`O(\epsilon)`$, from the outer annulus and a strip. We need a polynomial $`Q`$ of degree at most $`N`$ such that

```math
Q(0)=0,\quad \Re Q\ge1\ \text{on }K_\epsilon,\quad
N\le e^{C_0/\epsilon},\quad
\max_{\overline D}|Q|\le e^{C_1' N}.
\tag{10}
```

Here is a direct construction. Set $`a=\epsilon/4`$, $`h=a/64`$, $`b_j=a+jh`$ and stop at the first $`s`$ with $`b_s\ge8`$. On $`K_\epsilon\cup\{0\}`$ each $`x_j=h/(w-b_j)`$ has modulus at most $`1/64`$. Start with $`R_0=-64x_0`$, equal to one at zero and bounded by $`1/4`$ in modulus on $`K_\epsilon`$.

At step $`j`$ write $`R_j=\sum_{k=1}^m c_k x_j^k`$ with $`m=2^j`$ and $`|c_k|\le64^m`$. Substitute $`x_j=x_{j+1}/(1+x_{j+1})`$ and retain powers through degree $`2m`$ for $`R_{j+1}`$. By the binomial expansion the coefficient at degree $`l`$ has modulus at most

```math
64^m\sum_{k=1}^{\min(l,m)}\binom{l-1}{k-1}\le64^m2^{l-1}.
```

For $`l\le2m`$ this is at most $`64^{2m}`$, preserving the induction. The discarded tail on $`K_\epsilon\cup\{0\}`$ is bounded by $`64^m\sum_{l>2m}32^{-l}=16^{-m}/31`$. The sum of these errors is at most $`1/465`$.

Finally $`m=2^s`$, and $`|x_s|\le h/4`$ on $`|w|\le4`$, so $`|R_s|\le64^m`$ there. Its Taylor polynomial $`H`$ through degree $`N=6m`$ has error at most $`64^m4^{-6m}/3\le1/192`$ on $`\overline D`$ by Cauchy's estimates. Thus $`|H-R_0|\lt1/100`$ on $`K_\epsilon\cup\{0\}`$. Taking $`Q=2(1-H/H(0))`$ gives (10), since $`s\le2048/\epsilon+1`$ and $`\max_{\overline D}|H|\le2\cdot64^m`$.

**Reflection and the degree.** For bounded $`Y`$, all roots at one point of modulus $`R`$ give area $`\pi`$. Otherwise take $`\epsilon=A_0/\log Y`$ with fixed $`A_0\ge4C_0`$ and $`Y`$ sufficiently large that $`\epsilon\lt1/10`$. Then $`N\le Y^{1/4}`$. Write $`M=\lfloor Y\rfloor`$ and $`n=qM+l`$, $`0\le l\lt M`$. We use $`q-1`$ factors of degree $`M`$ and one of degree $`M+l`$, so every degree $`m`$ used lies in $`[M,2M)`$. All the factors use the same set $`K_\epsilon`$ and the same separator.

Put $`B=\max(1,\max_{\overline D}|Q|)`$, $`\alpha=1/(4B)`$, $`F=1+\alpha Q`$. For each required $`m`$ define

```math
p_m(w)=F(w)+w^m\overline{F(1/\bar w)}.
```

This extends to a monic polynomial of degree $`m`$ since $`m>N`$ and $`F(0)=1`$. On the circle $`e^{-imt/2}p_m(e^{it})=2\Re(e^{-imt/2}F(e^{it}))`$ is real and has alternating strict signs at $`t=2\pi j/m`$, $`0\le j\le m`$, since $`\Re F\ge3/4`$ there. The intervening arcs contain all $`m`$ zeros.

The polynomial $`w^N\overline{F(1/\bar w)}`$ is bounded by $`5/4`$ on $`\overline D`$ by the maximum principle. On $`|w|\le1-\epsilon/2`$ the reflected term in $`p_m`$ is therefore at most $`(5/4)(1-\epsilon/2)^{m-N}=o(\alpha)`$ uniformly as $`Y\to\infty`$, since $`\log(1/\alpha)=O(Y^{1/4})`$ and $`m-N\ge Y/2`$. Also $`c\le e^{-Y}`$ gives $`m\tau\le4Ye^{-Y}=o(\alpha)`$. Thus on $`K_\epsilon`$,

```math
|p_m|\ge1+\alpha-o(\alpha)>e^{m\tau}.
```

For $`|w|\ge1+\epsilon`$, we have $`|1/\bar w|\le1-\epsilon/2`$. Hence $`|p_m(w)|=|w|^m |p_m(1/\bar w)|\ge|w|^m/2>e^{m\tau}`$ for sufficiently large $`Y`$, since $`m\epsilon\to\infty`$ and $`m\tau\to0`$.

Let $`p`$ be the product of the indicated factors. The monic polynomial $`R^n p(z/R)`$ has all zeros of modulus $`R`$. Its closed unit sublevel is contained in the $`R`$-dilate of $`\{|w|\lt1+\epsilon\}\setminus K_\epsilon`$, of area $`O(\epsilon)`$. This gives the upper bound for $`t_n(c)`$. Since $`d_n(c)\le t_n(c)`$, Proposition 3 follows.

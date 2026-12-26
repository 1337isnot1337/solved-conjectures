# Sharp cap discrepancy for near-minimizers of the spherical distance product

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The two questions

Let $`S^2`$ be the unit sphere in $`\mathbb R^3`$ with surface area measure $`\sigma`$ normalized to have mass one. For an ordered tuple $`X=(x_1,\ldots,x_n)\in(S^2)^n`$, $`n\ge1`$, put

```math
P_X(y)=\prod_{i=1}^n |y-x_i|,\qquad
P(X)=\max_{y\in S^2}P_X(y),\qquad
A_n=\min_{X\in(S^2)^n}P(X).
```

Distances are Euclidean chord lengths. Repetitions are allowed and counted with multiplicity. The function $`P`$ is continuous by compactness, and each tuple misses some point of the sphere, so $`A_n`$ is attained and positive.

For $`u\in S^2`$ and $`0\le x\le1`$, the closed cap $`C(u,x)=\{y:|y-u|^2\le4x\}`$ has area $`x`$. Write $`N_X(C)=\#\{i:x_i\in C\}`$ and define the discrepancy in units of points by

```math
D(X)=\sup_C |N_X(C)-n\sigma(C)|.
```

The same supremum is obtained using only positive excess. A deficit is the excess of the open complementary cap. Closed caps increasing to that open cap eventually contain the same members of the finite tuple. Conversely a closed cap can be approached from outside by open caps. Degenerate caps follow by limits or have zero excess.

In *Problems and results on diophantine approximations*, Compositio Math. **16** (1964), 52–65, Paul Erdős defines the positive excess for a given tuple in (4), p. 54, and uses $`D_n`$ there for its minimum over all tuples. See <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=4>. Immediately after (9), p. 56, he asks whether a tuple attaining $`A_n`$ has discrepancy $`o(n)`$, and how to estimate its discrepancy when $`P(X)`$ is close to $`A_n`$. See <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=6>. Both questions concern the specified tuple. The preceding paragraph on that page maximizes a product over pairs of points of the tuple.

Use natural logarithms and measure closeness by $`\log(P(X)/A_n)`$. For $`b\ge0`$ set

```math
\mathcal D_n(b)=\sup_{P(X)\le e^b A_n}D(X),
\qquad U_n(b)=\left(\frac{3bn^2}{2}\right)^{1/3}.
```

**Theorem.** For every fixed $`B>0`$ there is a constant $`C_B`$ such that, for all $`n\ge1`$ and all $`0\le b\le B`$,

```math
\left|\mathcal D_n(b)-U_n(b)\right|\le C_B\sqrt n.
\tag{1}
```

More explicitly, every admissible tuple has discrepancy at most $`U_n(b)+C_B\sqrt n`$, and some admissible tuple has a closed cap of excess at least $`U_n(b)-C_B\sqrt n`$. For $`b>0`$ the latter tuple can be chosen with distinct points. Moreover, for any sequence $`b=b_n`$ with $`b=o(n)`$ and $`b\sqrt n\to\infty`$,

```math
\mathcal D_n(b)\sim U_n(b).
\tag{2}
```

The equivalent in (2) also holds with the supremum restricted to distinct points. In particular, at any fixed ratio $`R>1`$ the sharp coefficient of $`n^{2/3}`$ is $`(3\log R/2)^{1/3}`$. At equality every minimizing tuple has discrepancy $`O(\sqrt n)`$. The proof gives neither a matching order at equality nor the existence of a distinct minimizing tuple. The infimum of $`P`$ over distinct tuples is still $`A_n`$ by density and continuity.

The proof uses the logarithm of a polynomial in stereographic coordinates. A cap excess forces a drop in the circular mean of this logarithm on both sides of the boundary. Integrating the drop gives the cubic term $`2D^3/(3n^2)`$ for an excess $`D`$ near the equator. The main estimate compares this local integral with the excess over the true minimum at the same $`n`$. For the converse construction, removing a band of coefficients from a minimizer and adding two monomials forces the required number of zeros in a cap.

## 2. The polynomial and its circular means

Choose stereographic coordinates with the center of the cap at $`z=0`$. Put

```math
z=e^{s+i\phi},\qquad t=t(s)=\frac{e^{2s}}{1+e^{2s}},\qquad
\frac{dt}{ds}=v(t)=2t(1-t),\qquad
d\sigma=dt\,\frac{d\phi}{2\pi}.
```

Indeed $`t`$ is the squared chord length from the center divided by four, or half the height measured from that pole. A cap about this center is $`t\le x`$. For a nonzero polynomial $`p`$ of degree at most $`n`$ define

```math
F(s)=\frac n2\log(1+e^{2s}),\qquad
p_*(t,\phi)=e^{-F(s)}p(e^{s+i\phi}),\qquad
\|p\|=\max |p_*|,\qquad
J(p)=\int\log |p_*|\,d\sigma.
```

At the poles the modulus is defined by continuity. Count $`n-\deg p`$ zeros at infinity. For finite $`z,a`$ the chord length is $`2|z-a|/\sqrt{(1+|z|^2)(1+|a|^2)}`$, and the chord to infinity is $`2/\sqrt{1+|z|^2}`$. Thus $`|p_*|`$ is a positive constant times $`P_X`$ for its zero tuple $`X`$, and every tuple occurs. The integral of the logarithm of a single chord length is $`\int_0^1\log(2\sqrt t)\,dt=\log 2-1/2`$ by rotation. Hence

```math
\begin{aligned}
M_n&=\log A_n-n(\log 2-1/2)=-\max_{\|p\|=1}J(p),
\\ B(p)&=\log\|p\|-J(p)-M_n=\log(P(X)/A_n).
\end{aligned}
\tag{3}
```

In particular $`J(p)\le -M_n`$ whenever $`\|p\|\le1`$. Gerold Wagner bounded $`A_n/(2/\sqrt e)^n`$ between absolute constants greater than one in Theorems 1 and 2 of *On the product of distances to a point set on a sphere* (1989), p. 467, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FAA453748E88840552393D0C8FC61200/S1446788700033206a.pdf/on-the-product-of-distances-to-a-point-set-on-a-sphere.pdf#page=2>. Here $`M_n`$ will cancel exactly.

Wagner's *Uniform distribution and means of distances on spheres* (1989), (3) on p. 139 and Theorem 6 on p. 144, gives the earlier estimate
$`D(X)^3/n^2\ll\|V_X\|_1`$ for $`V_X=\log P_X-n(\log 2-1/2)`$ by taking $`d=3`$ and $`\alpha=0`$. See <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=2> and <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=7>. Since $`V_X`$ has mean zero, $`\|V_X\|_1\le2\max V_X=2(M_n+B(p))`$. Together these results already give $`D(X)\ll n^{2/3}(1+b)^{1/3}`$ for admissible tuples, in particular $`o(n)`$ at equality. The argument below proves (1) and (2) independently.

Normalize $`\|p\|=1`$ and put

```math
H(t)=-\int_0^{2\pi}\log |p_*(t,\phi)|\,\frac{d\phi}{2\pi}\ge0,
\qquad
\int_0^1 H(t)\,dt=M_n+B(p).
\tag{4}
```

The circle identity

```math
\int_0^{2\pi}\log |a+e^{i\theta}b|\,\frac{d\theta}{2\pi}
=\log\max(|a|,|b|)
\tag{5}
```

follows by factoring out the larger modulus and using the mean value property for the logarithm. At equal nonzero moduli the same formula follows by taking a radial limit, since the logarithmic singularity is integrable. For example, for $`1/2\le r\le1`$, $`|1-re^{i\theta}|^2\ge 2\sin^2(\theta/2)`$. For $`a=b=0`$ both sides mean $`-\infty`$.

Apply (5) to each finite zero $`z_i`$. With $`\log 0=-\infty`$ this gives

```math
G(s):=-H(t(s))=\mathrm{const}+\sum_{z_i\ne\infty}\max(s,\log |z_i|)-F(s).
```

Here $`F'=nt`$ and $`F''=nv(t)`$. Taking the right derivative includes the points on the boundary in the count, giving

```math
G'_+(s)=N_X(\{t\le t(s)\})-nt(s).
\tag{6}
```

On an interval where $`v(t(s))\le W`$, the function $`G(s)+nWs^2/2`$ is convex.

### The integral forced by a cap

Suppose a cap of area $`0\lt x\lt1`$ has excess $`D=nd>0`$. Then $`x+d\le1`$. As the cap expands, (6) gives $`G'_+(s)\ge n(x+d-t(s))`$. Integrating to area $`x+d`$ and using $`G\le0`$ gives, for $`x\le t\lt x+d`$,

```math
H(t)\ge n\int_t^{x+d}\frac{x+d-y}{v(y)}\,dy
\ge \frac{n(x+d-t)^2}{2V},\qquad
V=\max_{x\le y\le x+d}v(y).
```

When $`x+d=1`$, first stop short of the endpoint and then take a limit. Consequently

```math
\int_x^{x+d} H(t)\,dt\ge \frac{nd^3}{6V}\ge\frac{nd^3}{3}.
\tag{7}
```

For all sufficiently small $`d`$ there is an interval $`I\subset[0,1]`$ of length at most $`2d`$ with

```math
\int_I H(t)\,dt\ge (2/3-Cd)nd^3
\tag{8}
```

for an absolute constant $`C`$. If $`V\le1/4`$, (7) suffices. Otherwise $`v_0=v(x)\ge1/4-2d`$ since $`|v'|\le2`$. Let $`t(s_0)=x`$, and take $`W`$ and $`m`$ to be the maximum and minimum of $`v(t(s))`$ on $`|s-s_0|\le 2d/v_0`$. Both equal $`v_0+O(d)`$, uniformly, since $`dt/ds\le1/2`$.

Put $`a=d/W`$. The supporting line at $`s_0`$ for the convex function following (6) gives

```math
0\ge G(s_0+a)\ge G(s_0)+nda-\frac{nWa^2}{2},
\qquad H(x)\ge\frac{nWa^2}{2}.
```

Now $`H(t(s_0+h))-nWh^2/2`$ is concave. Interpolating its values at $`0`$ and $`a`$, and at $`0`$ and $`-a`$, with $`H\ge0`$ at the endpoints, yields

```math
H(t(s_0+h))\ge\frac{nW}{2}(a-|h|)^2,\qquad |h|\le a.
```

The corresponding interval in $`t`$ has length at most $`2Wa=2d`$. Its integral is at least $`nm d^3/(3W^2)`$, which proves (8) since $`m/W^2=1/v_0+O(d)`$ and $`v_0\le1/2`$. Both halves of the interval enter the coefficient in (8).

## 3. A local comparison with the minimum

For $`0\lt w\le n`$ write

```math
S_w(p)=\max_{\substack{I\subset[0,1]\ \mathrm{interval}\\ |I|=w/n}}
\int_I H(t)\,dt .
```

The integral is continuous in the endpoints by (4), so a maximizing interval exists. Shorter intervals have integral at most $`S_w(p)`$ since $`H\ge0`$.

**Local comparison lemma.** There are absolute constants $`C,K`$ such that for $`K\sqrt n\le w\le n`$ and $`\|p\|=1`$,

```math
(1-Cn/w^2)S_w(p)\le B(p)+Cw/n,\qquad 1-Cn/w^2\ge1/2.
\tag{9}
```

The term $`M_n`$ in (4) can be removed by comparing $`p`$ with a random polynomial of norm at most one. Near a maximizing interval the expected logarithm of its weighted modulus is bounded below. Outside that interval a small change of radius allows comparison with the original logarithm. The same construction with two extra terms will give the lower bound in the theorem.

The letters $`C`$ and $`c_1,c_2,\ldots`$ below denote positive absolute constants, with $`C`$ allowed to increase. All estimates before the final choice of $`K`$ hold uniformly for sufficiently large $`K`$. Write $`A\ll B`$ for $`|A|\le CB`$ and $`A\asymp B`$ for mutual bounds between nonnegative quantities.

### Removing a band of coefficients

Let $`c\in\mathbb R`$ and $`\ell\ge0`$. For $`y_+=\max(y,0)`$ define

```math
h(y)=(1+y_+^4)^{-1/2},\quad
\rho(z)=h\left(\frac{|z-c|-\ell}{w}\right),\quad a(z)=1-\rho(z)
\quad(z\in\mathbb R).
```

If $`p(z)=\sum_{k=0}^n p_k z^k`$, set $`Q(z)=\sum_{k=0}^n a(k)p_k z^k`$. In particular, all coefficients with $`|k-c|\le\ell`$ vanish. Direct differentiation gives

```math
|a'|\ll\rho^{3/2}/w,\qquad |a''|\ll\rho^2/w^2,\qquad
\rho(z)\le C\rho(j)(1+|z-j|/w)^2.
\tag{10}
```

Indeed $`h'`$ and $`h''`$ vanish at zero and decay as $`O(y^{-3})`$ and $`O(y^{-4})`$ at positive infinity. The last inequality follows from $`h(y)\asymp(1+y_+)^{-2}`$ and the Lipschitz bound for $`(|z-c|-\ell)_+`$. The functions are twice continuously differentiable even when $`\ell=0`$. These estimates also hold for each of the two choices $`\pm(z-c)`$ in place of $`|z-c|`$, with the corresponding $`\rho`$. The resulting two functions $`a`$ add up to the original $`a`$.

At $`0\lt t\lt1`$, put $`j=nt`$ (a real number), $`\mu=\rho(j)`$ and

```math
g(y)=e^{-ijy-F(s)}p(e^{s+i\phi+iy}).
```

The entire function $`g`$ is a finite sum of exponentials with frequencies $`k-j`$. For $`r=\mathop{\mathrm{Im}}y`$,

```math
|g(y)|\le \exp(jr+F(s-r)-F(s))\le e^{nr^2/4},
\tag{11}
```

because $`F'(s)=j`$ and $`F''\le n/2`$. In particular $`|g'(0)|\ll\sqrt n`$ and $`|g''(y)|\ll n`$ for $`|y|\le n^{-1/2}`$ by Cauchy's estimates on circles of radius $`n^{-1/2}`$.

The required coefficient estimate is

```math
Q_*(t,\phi)=a(j)g(0)-i a'(j)g'(0)+O((n/w^2)\mu^2).
\tag{12}
```

The error must be independent of the number of frequencies. Put

```math
R(x)=a(j+\sqrt n\,x)-a(j)-\sqrt n\,x a'(j).
```

By (10), $`|R''(x)|\ll(n/w^2)\mu^2(1+|x|)^4`$. Since $`R(0)=R'(0)=0`$, the same bound with exponent six holds for $`R,R',R''`$ together.

Choose a smooth function $`\chi`$ supported in $`[-1,1]`$ with $`\sum_{m\in\mathbb Z}\chi(x-m)=1`$ by dividing a smooth bump positive on $`(-1,1)`$ by its periodization. Set $`\epsilon_m=\mathop{\mathrm{sgn}}(m)`$, with $`\epsilon_0=0`$, and

```math
B_m(x)=R(x)\chi(x-m)e^{-\epsilon_m x},\qquad
\widehat B_m(u)=\frac1{2\pi}\int_{\mathbb R}B_m(x)e^{-iux}\,dx.
```

On $`|u|>1`$ integrate by parts twice, and on $`|u|\le1`$ take absolute values. This yields

```math
\|\widehat B_m\|_1\ll\|B_m\|_1+\|B_m''\|_1
\ll (n/w^2)\mu^2(2+|m|)^6e^{-|m|}.
```

At $`x=(k-j)/\sqrt n`$, Fourier inversion writes the contribution of $`R(x)\chi(x-m)`$ to the weighted polynomial sum as

```math
\int_{\mathbb R}\widehat B_m(u)\,
g\big((u-i\epsilon_m)/\sqrt n\big)\,du.
```

Indeed the imaginary shift restores the factor $`e^{\epsilon_m x}`$. By (11) this costs at most $`e^{1/4}`$ in the bound. Summing in $`m`$ proves (12), including for either one-sided choice in (10).

It follows from (12) that

```math
|Q_*|\le1-\mu+C(\mu^{3/2}/K+\mu^2/K^2)\le1-\mu/2.
\tag{13}
```

The bound extends to the poles by continuity. Each of the two one-sided polynomials separately has norm at most one.

### A small change of radius

Let $`E=\{t\in[0,1]:|nt-c|\ge\ell+5w\}`$. On $`E`$ one has $`a(j)\ge1/2`$. Put

```math
u=u(t)=a'(j)/a(j),\qquad
T(t)=t(s+u)=\frac{t e^{2u}}{1-t+t e^{2u}}.
```

Here $`|u|\ll\mu^{3/2}/w\le C/(K\sqrt n)`$. Expanding $`g(-iu)`$ at zero and using the bound on $`g''`$ gives

```math
\begin{aligned}
Q_*&=a(j)g(-iu)+O((n/w^2)\mu^2),
\\ |g(-iu)|&=e^{F(s+u)-F(s)-ju}|p_*(T(t),\phi)|
\ge |p_*(T(t),\phi)|.
\end{aligned}
\tag{14}
```

The inequality follows from convexity of $`F`$. Also $`|du/dt|\ll n\mu^2/w^2`$ by (10). Differentiating the displayed expression for $`T`$ gives

```math
T'(t)=\frac{e^{2u}}{(1-t+t e^{2u})^2}
       \left(1+2t(1-t)\frac{du}{dt}\right).
```

Consequently

```math
|nT(t)-nt|\ll n\mu^{3/2}/w,\qquad
|T'(t)-1|\ll(n/w^2)\mu^2+\mu^{3/2}/w.
\tag{15}
```

For large $`K`$ the displacement in the first estimate is less than $`w`$, and $`1/2\le T'\le 2`$. Thus the two components, when both present, have disjoint images on their respective sides of the band, and $`\rho(nT(t))\asymp\mu`$ by (10) in both directions.

The resulting integral estimate is

```math
\int_E H(T(t))\,dt\le\int_{T(E)} H(y)\,dy+C(n/w^2)S_w(p).
\tag{16}
```

In fact, with $`y=T(t)`$ the inverse derivative differs from one by at most $`C(n/w^2)\rho(ny)^{3/2}`$, using $`w\le n`$ in (15). Partition each side into intervals of length $`w`$ in $`ny`$ measured outwards from $`c\pm\ell`$. In the interval at distances between $`mw`$ and $`(m+1)w`$ from that edge, $`\rho(ny)^{3/2}\ll(1+m)^{-3}`$. The integral of $`H`$ over the portion of each interval in the image is bounded by $`S_w(p)`$. Summing proves (16). The same decay of $`\rho`$, now with power two in $`1+m`$, gives $`\int_E\mu\,dt\ll w/n`$.

### Adding monomials with independent phases

For $`0\le k\le n`$ put $`E_k(z)=z^k/\|z^k\|`$ and $`e_k(t)=|(E_k)_*(t,\phi)|`$, independent of $`\phi`$. The maximum of the weighted monomial is at $`t=k/n`$, so

```math
\begin{aligned}
e_k(t)&=\exp\left(-\frac n2 I(k/n,t)\right),
\\ I(r,t)&=r\log(r/t)+(1-r)\log((1-r)/(1-t)).
\end{aligned}
\tag{17}
```

At the endpoints use limits for each fixed $`r`$, with zero terms omitted. For $`0\lt t\lt1`$, $`I(t,t)=\partial_r I(t,t)=0`$ and $`\partial_r^2 I=1/(r(1-r))\ge4`$. In particular $`e_k(t)\le e^{-(k-nt)^2/n}`$.

Take $`m=\lceil\sqrt n\rceil`$ and let $`k_i`$ be a nearest integer to $`n\sin^2(i\pi/(2m))`$, $`0\le i\le m`$. Repeated indices are kept. Uniformly in $`t`$ one has

```math
\sum_{i=0}^m\rho(k_i)e_{k_i}(t)\le C\mu,\qquad
\max_{i:\, |k_i-nt|\le4\sqrt n}\rho(k_i)e_{k_i}(t)\ge c_1\mu.
\tag{18}
```

For the first, write $`t=\sin^2\alpha`$ and $`k_i/n=\sin^2\beta_i`$ with angles in $`[0,\pi/2]`$. Since $`|\sin^2\alpha-\sin^2\beta|\ge\sin^2|\alpha-\beta|`$ in that quadrant, rounding changes each grid angle by $`O(n^{-1/2})`$. Every interval of length $`n^{-1/2}`$ therefore contains only a bounded number of the $`\beta_i`$. Concavity of the logarithm with weights $`r,1-r`$ gives

```math
I(r,t)\ge-2\log(\sqrt{rt}+\sqrt{(1-r)(1-t)}).
```

For $`r=\sin^2\beta_i`$ the right side is $`-2\log\cos(\alpha-\beta_i)\ge(\alpha-\beta_i)^2`$. By (10) and $`|k_i-nt|\le n|\alpha-\beta_i|`$, the sum divided by $`\mu`$ is bounded by a constant times the sum of $`(1+|y_i|)^2 e^{-y_i^2/2}`$, where $`y_i=\sqrt n(\beta_i-\alpha)`$. This sum is bounded.

For the second estimate, within angular distance $`n^{-1/2}`$ of an endpoint take the corresponding pole index. Its modulus is at least $`\cos^n(n^{-1/2})`$, bounded away from zero, and $`|k_i-nt|\le1`$. Otherwise $`t(1-t)\gg1/n`$. The nearest unrounded angle is within $`\pi/(4\sqrt n)`$. Taylor's formula for $`\sin^2`$ and rounding give

```math
|k_i/n-t|\ll\sqrt{t(1-t)/n}+1/n,\qquad |k_i-nt|\le4\sqrt n.
```

Using $`\log y\le y-1`$ in (17) yields $`I(r,t)\le(r-t)^2/(t(1-t))`$. Thus $`I(k_i/n,t)\ll1/n`$. The weight at the chosen index is comparable to $`\mu`$ by (10), proving (18).

Choose a sufficiently small absolute $`\lambda>0`$. For a set of grid positions $`\mathcal I`$, add to $`Q`$ the polynomial

```math
\lambda\sum_{i\in\mathcal I}\rho(k_i)e^{i\theta_i}E_{k_i},
```

with independent uniform angles in $`[0,2\pi)`$. By (18) these terms together have weighted modulus at most $`\mu/4`$. Denote the result by $`Z`$, allowing also two extra independent terms of combined weighted modulus at most $`\mu/4`$ in Section 5. By (13), $`\|Z\|\le1`$ for all choices of phases.

By (5), $`\mathcal L(t,\phi)=\mathbb E\log|Z_*(t,\phi)|`$ is at least $`\log|Q_*|`$ and at least the log modulus of each weighted added term. For the latter assertion integrate the other angles first, then the chosen one. Since $`\log|Z_*|\le0`$, Tonelli's theorem applies to its negative. The lower estimates below give finite integrals and exclude an identically vanishing polynomial except possibly on a null set of angles.

Suppose that at each $`t\in E`$ the sum retains every index within $`4\sqrt n`$ of $`nt`$. Then

```math
\mathcal L(t,\phi)\ge
\log\max\{|Q_*|,\lambda c_1\mu\}
\ge \log |p_*(T(t),\phi)|-C\mu.
\tag{19}
```

Indeed, denoting the maximum by $`R`$, (14) implies

```math
a(j)|p_*(T(t),\phi)|\le R+C(n/w^2)\mu^2\le R(1+C\mu).
```

Now $`\log a(j)=\log(1-\mu)\ge-2\mu`$ on $`E`$. Integrating (19), then using (16) and $`\int_E\mu\,dt\ll w/n`$, gives

```math
\int_E\int_0^{2\pi}\mathcal L(t,\phi)\,\frac{d\phi}{2\pi}\,dt
\ge -\int_{T(E)}H(y)\,dy-C(n/w^2)S_w(p)-Cw/n.
\tag{20}
```

### Proof of the local comparison lemma

Center the band at the midpoint $`c`$ of a maximizing interval for $`S_w(p)`$ in the $`nt`$ coordinate. Take $`\ell=w`$, use the entire grid and add no extra terms. On $`|nt-c|\le6w`$ one has $`\mu\ge h(5)>0`$, so (18) and (5) give $`\mathcal L\ge-C`$. This region has measure at most $`12w/n`$. On the exterior, (15) shows that $`T(E)`$ misses the maximizing interval, even if it touches a pole. By (3), (4) and (20),

```math
-M_n\ge\mathbb E J(Z)\ge
-M_n-B(p)+S_w(p)-C(n/w^2)S_w(p)-Cw/n.
```

This proves (9) after fixing $`K`$ sufficiently large. The coefficient of $`B(p)`$ on the right of (9) is one.

## 4. Upper bounds

Consider a tuple with $`B(p)\le b`$ and a positive cap excess $`D=nd`$. Pole caps can be treated by taking limits of nondegenerate caps. An excess $`D\le K\sqrt n`$ already satisfies the upper bound in (1), and is $`o(U_n(b))`$ in (2). Otherwise take $`w=D`$ in (9). By (7),

```math
nd^3\ll b+d.
\tag{21}
```

For $`b=o(n)`$ this forces $`d=o(1)`$ uniformly in the tuple and cap. In particular $`2D\le n`$ for large $`n`$. Now (8) and (9) with $`w=2D`$ yield

```math
b\ge\frac{2D^3}{3n^2}-C(nd^4+d),
\tag{22}
```

since $`(n/D^2)nd^3=d`$.

For $`b\le B`$, (21) gives $`d=O_B(n^{-1/3})`$ and $`nd^4=O_B(d)`$. Write $`U=U_n(b)`$. If $`D>U`$, then $`D^3-U^3\ll_B nD`$. Division by $`D^2+DU+U^2`$ gives $`D-U\ll_B n/D\ll_B\sqrt n`$, proving the upper bound in (1) for large $`n`$.

In (2), $`U/\sqrt n\to\infty`$. It suffices again to consider $`D>U`$. Both errors in (22) are $`o(nd^3)`$, since $`d=o(1)`$ and $`d/(nd^3)=n/D^2\to0`$. Thus $`D\le(1+o(1))U`$ uniformly.

## 5. Matching configurations

Fix an exact minimizer, and use its polynomial $`p`$ normalized by $`\|p\|=1`$. Thus $`J(p)=-M_n`$ and $`B(p)=0`$. Take

```math
c=\lfloor n/2\rfloor,\qquad
w=\lceil K\sqrt n\rceil,\qquad
\ell=q+w,
```

where $`q`$ is an integer with $`q\ge2w`$ and $`q=o(n)`$. For large $`n`$ all indices used below lie in $`[0,n]`$. Construct $`Q`$ as in Section 3 and put

```math
Z=Q+\lambda\sum_{i:\,|k_i-c|\ge q+w}
\rho(k_i)e^{i\theta_i}E_{k_i}
+\lambda e^{i\theta_-}E_{c-q}+\lambda e^{i\theta_+}E_{c+q}.
\tag{23}
```

All angles are independent and uniform. For $`k=c\pm q`$, $`\rho(k)=1`$. By (10) and (17),

```math
e_k(t)\le C\mu(1+|k-nt|/w)^2e^{-(k-nt)^2/n}\le C'\mu .
```

Thus the two extra terms have combined weighted modulus at most $`\mu/4`$, provided the absolute $`\lambda`$ in Section 3 is chosen sufficiently small from the outset. This choice is independent of $`K`$ for $`K\ge1`$, so $`K`$ can be fixed afterwards. In particular $`\|Z\|\le1`$.

### Cost of the change

On $`E=\{|nt-c|\ge q+6w\}`$ every grid index within $`4\sqrt n`$ of $`nt`$ is retained. By (9), $`S_w(p)\ll w/n`$ for the minimizer. Since $`H\ge0`$ and $`\int H=M_n`$, the right side of (20) is at least $`-M_n-O(w/n)`$.

On the remaining interval put $`y=nt-c`$. Use the term $`E_{c+q}`$ for $`y\ge0`$ and $`E_{c-q}`$ for $`y\lt0`$ in (5). In (17) both arguments of $`I`$ lie within $`O((q+w)/n)`$ of $`1/2`$. Taylor's formula in the first argument, with second derivative $`4+O((q+w)/n)`$, gives

```math
\mathcal L(t,\phi)\ge\log\lambda-
\left(1+C\frac{q+w}{n}\right)\frac{(|y|-q)^2}{n}.
```

Since $`dt=dy/n`$, the integral of the quadratic term without the factor in parentheses is

```math
\frac{2}{n^2}\int_0^{q+6w}(y-q)^2\,dy
=\frac{2(q^3+(6w)^3)}{3n^2}.
```

Here $`w^3/n^2=O(w/n)`$, and the integrated cost of the constant $`\log\lambda`$ is $`O(q/n)`$. Taking phases with $`J(Z)\ge\mathbb E J(Z)`$ and using $`\|Z\|\le1`$ in (3) gives

```math
B(Z)\le\frac{2q^3}{3n^2}+C\left(\frac qn+\frac{q^4}{n^3}\right).
\tag{24}
```

### Counting zeros for every choice of phases

The terms other than $`E_{c\pm q}`$ in (23) form two polynomials $`Z_+`$ and $`Z_-`$. Their indices satisfy $`k\ge c+q+w`$ and $`k\le c-q-w`$, respectively. Each has norm at most an absolute constant $`C`$ by the one-sided assertion after (13) and the first bound in (18).

If a polynomial $`L`$ of norm at most $`C`$ contains only powers $`k\ge k_0`$, then

```math
|L_*(t,\phi)|\le C e_{k_0}(t)\qquad (t\le k_0/n).
\tag{25}
```

Indeed $`L/E_{k_0}`$ is holomorphic in the disk bounded by $`t=k_0/n`$, and on the boundary $`e_{k_0}=1`$. Apply the maximum modulus principle. For powers $`k\le k_0`$ the same conclusion holds at $`t\ge k_0/n`$ by applying it to $`z^nL(1/z)`$, which exchanges $`t`$ and $`1-t`$ and preserves the norm. Only $`0\lt k_0\lt n`$ is needed.

Consider the circle $`t_1=(c+w)/n`$. Extend $`L(k)=\log e_k(t_1)`$ to real $`k\in(0,n)`$ by (17). Then

```math
L'(k)=\frac12\log\frac{t_1(1-k/n)}{(1-t_1)k/n},
\qquad L'(c+w)=0,\qquad L''(k)\le-2/n.
```

Integrating on each side of the maximum gives

```math
\begin{aligned}
L(c+q)-L(c+q+w)&\ge 2(q-w)w/n,
\\ L(c-q)-L(c-q-w)&\ge 2(q+w)w/n.
\end{aligned}
```

At $`t=1/2`$ the modulus at $`c+q`$ is at least that at $`c-q`$ by symmetry about $`n/2`$ and monotonicity on either side. Moving to $`t_1`$ adds $`q\log(t_1/(1-t_1))`$ to the difference of their logarithms. Since the log odds have derivative $`1/(t(1-t))\ge4`$,

```math
L(c+q)-L(c-q)\ge4q(w-1)/n.
```

By (25), the sum of the moduli of the other three terms $`Z_+, Z_-`$ and $`\lambda e^{i\theta_-}E_{c-q}`$, divided by the modulus of $`\lambda e^{i\theta_+}E_{c+q}`$, is at most

```math
e^{-4q(w-1)/n}+\frac C\lambda
\left(e^{-2(q-w)w/n}+e^{-4q(w-1)/n-2(q+w)w/n}\right).
```

For $`q\ge C_0\sqrt n`$ with $`C_0`$ a sufficiently large absolute constant, this is strictly less than one. Rouché's theorem now gives exactly $`c+q`$ zeros inside the circle and none on it, for every choice of phases. The excess of the closed cap of area $`t_1`$ is therefore

```math
(c+q)-nt_1=q-w.
\tag{26}
```

### Fitting the prescribed ratio

First let $`0\le b\le B`$, put $`U=U_n(b)`$, and take $`q=\lfloor U-L\sqrt n\rfloor`$ for a constant $`L>0`$ to be chosen in terms of $`B`$. If $`q\ge\max(2w,C_0\sqrt n)`$, then $`q\le U=O_B(n^{2/3})`$, so the error in (24) is at most $`C_B' q/n`$. On the other hand,

```math
b-\frac{2q^3}{3n^2}
=\frac{2(U^3-q^3)}{3n^2}
\ge\frac{2Lq^2}{3n^{3/2}}.
```

Choose $`L`$ so that $`2LC_0/3>C_B'`$. Then $`B(Z)\lt b`$ and (26) gives excess at least $`U-O_B(\sqrt n)`$. The inequality is strict and there are no boundary zeros, so a small perturbation of the zero tuple makes its points distinct while preserving admissibility and the cap count.

If $`q`$ is below the threshold, $`U=O_B(\sqrt n)`$ and a cap of excess zero suffices. Use the whole sphere and a minimizing tuple, perturbed to distinct points when $`b>0`$. The same choice covers the finitely many smaller $`n`$ after enlarging $`C_B`$, since $`D(X)\le n`$. This proves (1).

Finally suppose $`b=o(n)`$ and $`b\sqrt n\to\infty`$. Fix $`0\lt\eta\lt1`$ and take $`q=\lfloor(1-\eta)U\rfloor`$. Then $`q=o(n)`$ and $`q/\sqrt n\to\infty`$. Relative to $`q^3/n^2`$, the two errors in (24) are $`O(n/q^2)`$ and $`O(q/n)`$, both tending to zero. Thus $`B(Z)\le((1-\eta)^3+o(1))b\lt b`$. By (26) the excess is at least $`(1-\eta-o(1))U`$, again with distinct points available. Letting $`\eta`$ decrease to zero and applying Section 4 proves (2).

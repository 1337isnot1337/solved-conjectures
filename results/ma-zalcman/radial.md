# Controlling a second index from a nearly extremal coefficient

[Main argument and notation](README.md) · [Kernel estimate](kernel.md)

Suppose $`L\to\infty`$ and write
$`\epsilon=1-|a_L|/L\gt0`$. Assume
$`\epsilon\log^2 L\to0`$. Set $`s=\exp(-1/(100L))`$.
We prove there is an input rotation after which

```math
 \begin{aligned}
 E(s)&:=\sum_{k\ge1} k|g_k|^2 s^k\lesssim\epsilon,
 \\ T_j/j&\lesssim\epsilon
 \quad(L\le j\le 2L,\quad L\text{ even or }j\text{ odd}).
 \end{aligned}
 \tag{1}
```

In addition, when $`L`$ is even we have
$`1-|t_1|^2\lesssim\epsilon`$. When $`L`$ is odd and $`j`$ even,

```math
 T_j/j\lesssim \epsilon+1-|t_1|^2\qquad(L\le j\le2L).
 \tag{2}
```

We use the analytic lemmas of
[Cheung, Hu and Tang (CHT)](https://hexagonmath.org/pdf/2611.01232v1)
and [Zhang (Z)](https://arxiv.org/pdf/2612.08910).
The deficit $`D=L\epsilon`$ here can be unbounded. We give the
estimates needed to work in that range. In particular we do not
apply CHT Lemma 3.1 with an enlarged deficit.

## 1. Fitting the first L coefficients

Use $`A_j,L_j`$ as on the [main page](README.md), and put
$`d_j=j-A_j`$. By Z Lemma 1.6,
$`0\le L_j\le L_L\le-\log(1-\epsilon)\le2\epsilon`$ for
$`j\le L`$ and large $`L`$. By [Z Lemma 5.1](https://arxiv.org/pdf/2612.08910#page=36),

```math
 d_j\le D+2\sqrt{j D}\qquad(1\le j\le L).
 \tag{3}
```

We first show that

```math
 \Gamma_L=\sum_{0\le i\lt j\lt L}
 |t_{j-i}-c_j\overline{c_i}|^2\lesssim LD.
 \tag{4}
```

For fixed $`j`$, project the vector $`(t_{j-i})_{i\lt j}`$ onto
$`(\overline{c_i})_{i\lt j}`$. The scalar is $`jc_j/A_j`$ since
$`zC'=C\sum t_kz^k`$. By Z Lemma 1.6, equation (1.10), the sum
of the squared residuals over $`j\lt L`$ is at most $`L^2 L_L`$.
The remaining squared error for row $`j`$ is
$`|c_j|^2d_j^2/A_j`$. For $`j\ge25D`$ we have $`A_j\ge j/2`$
by (3), and $`|c_j|^2\le1.367`$ by Z (5.1).
These remaining errors sum to $`O(LD)`$ since $`d_j^2\lesssim jD`$
on this range.

For $`1\le j\lt25D`$, bound the whole row by
$`2\sum_{k\le j}|t_k|^2+2|c_j|^2 A_j`$.
The Milin inequality at $`2j`$ gives
$`\sum_{k\le j}|t_k|^2\lesssim j\log(2j)`$.
Thus these rows cost at most $`O(D^2\log(2L))=O(LD)`$, proving (4).

Apply [Z Lemma 5.3](https://arxiv.org/pdf/2612.08910#page=38)
with $`z_0=0`$, $`u=\epsilon`$ and the absolute constant in (4)
as its parameter $`g`$. The conditions $`u\le7/500`$ and
$`gu\le11/500`$ hold eventually. After its minimizing input
rotation there is $`|\alpha|=1`$ with

```math
 \sum_{i\lt L}|c_i-\alpha|^2\lesssim D.
 \tag{5}
```

In particular [Z Lemma 5.4](https://arxiv.org/pdf/2612.08910#page=40),
equation (5.30) with bounded $`e,\ell`$, gives

```math
 \sigma_L=\sum_{1\le k\lt L}(1-k/L)k|g_k|^2
 \lesssim\epsilon .
 \tag{6}
```

Indeed its right side for $`\sqrt{\sigma_L/\epsilon}`$ is
$`O(1+\sqrt{\epsilon\log L})`$.

## 2. A preliminary bound at two radii

Let $`K(z)=z/(1-z)^2`$ and $`\gamma=\overline{\alpha}^2`$. For
$`0\lt u\lt1`$ put

```math
 h(u)=1-\Re(\gamma f(u)/K(u))=(1-u)^2\sum_{j\ge1}
 (j-\Re(\gamma a_j))u^{j-1}.
```

All summands are nonnegative. For $`j\le L`$, CHT (5.1), or expansion
of the square in the convolution for $`a_j`$, bounds its deficit by
$`d_j+2\sum_{i\lt j}|c_i-\alpha|^2=O(L\sqrt{\epsilon})`$
using (3) and (5).

Fix a large absolute $`R`$ and put $`r=\exp(-R/L)`$.
By [CHT Lemma 4.1](https://hexagonmath.org/pdf/2611.01232v1#page=7)
we have $`h(s)\le C(100R)^b h(r)`$ with absolute $`C,b`$.
The part of $`h(r)`$ with $`j\le L`$ is
$`O(R^2\sqrt{\epsilon})`$, while its tail is at most
$`(100R)^2e^{-R+1/100}h(s)`$. Choose $`R`$ large enough to absorb
the tail. We may increase this fixed constant again below. We obtain
$`h(r),h(s)=O_R(\sqrt{\epsilon})`$.

At either radius $`u`$, write $`V(u)=\log(K(u)/|f(u)|)`$ and
$`\mathcal K(u)=\log(K'(u)/|f'(u)|)`$. By Z (1.15),

```math
 0\le V(u)\le\mathcal K(u)\le2V(u)
 \le-2\log(1-h(u))=O_R(\sqrt{\epsilon}).
 \tag{7}
```

In particular $`\mathcal K(u)\log L=o(1)`$.

## 3. Derivative deficits and their growth

Write $`\tau=(1-u)/(1+u)`$ and define

```math
 B(u)=1-\frac{|f'(u)|}{K'(u)},\qquad
 H(u)=\tau^4\left(\frac{|f'(-u)|}{K'(-u)}-1\right),\qquad
 A(u)=B(u)-H(u).
```

These letters without subscripts denote radial functions. By the
distortion theorem $`B,H\ge0`$. We record the estimates

```math
 0\le H(u)\le B(u),\qquad H(u)\lesssim 1-\Re t_1,
 \qquad
 P(s)\le C(100R)^b P(r)\quad(P=A,B).
 \tag{8}
```

Here $`C,b`$ can differ from those in Section 2. For details,
put $`U(x)=|(d/dx)f(\tanh x)|`$, $`u=\tanh x`$. Then
$`B=1-e^{-4x}U(x)`$ and $`H=e^{-4x}(U(-x)-e^{-4x})`$.
By [CHT (4.1)–(4.2) and Lemma A.1](https://hexagonmath.org/pdf/2611.01232v1#page=8),
$`U''=16U-F`$ with $`F\ge0`$ and $`U(0)=1`$,
$`U'(0)=2\Re a_2`$. On each interval of length one the values of
$`F`$ are comparable by an absolute factor. Indeed in CHT's notation
$`2dU\le F\le6dU`$, $`|d'|\lesssim d`$ and $`|(\log U)'|\le4`$.
Variation of constants gives

```math
 \begin{aligned}
 B&=(1-\Re t_1)e^{-4x}\sinh(4x)+I_+(x),
 \\ H&=(1-\Re t_1)e^{-4x}\sinh(4x)-I_-(x),
 \\ I_\pm(x)&=e^{-4x}\int_0^x \frac{\sinh(4(x-v))}{4}F(\pm v)\,dv.
 \end{aligned}
```

This proves the first two estimates. For $`x\ge1`$, $`I_\pm'(x)\lesssim
I_\pm(x)`$. On $`v\le x-1/2`$ this follows from the kernels, and the
remaining derivative integral is bounded by a constant times the
integral for $`I_\pm`$ on $`[x-1,x-1/2]`$ by the local comparison of
$`F`$. The elementary term in $`B`$ obeys the same differential
bound. Use $`A=I_++I_-`$ and
$`\exp(2(\mathrm{arctanh}(s)-\mathrm{arctanh}(r)))\le 200R`$
to obtain (8).

## 4. Upgrading the bound to the original scale

Define

```math
 W_p(u)=\frac{(1-u)^3}{1+u}
 \sum_{\substack{j\ge1\\j\equiv p\pmod 2}}j T_j u^{j-1},
 \quad
 Q(u)=\sum_{k\ge1}(1+(1-u)k)k|g_k|^2u^k .
```

For $`u=r,s`$ the two-radius estimates of
[Z Lemma 7.1, equation (7.4)](https://arxiv.org/pdf/2612.08910#page=55)
give

```math
 A(u)\asymp W_1(u)+Q(u),\qquad
 B(u)+H(u)\asymp W_0(u)+Q(u).
 \tag{9}
```

To check the parameters, take both index and lower index in that
lemma equal to $`200L`$, its radius parameter equal to $`200R`$
or $`2`$, and its small bound equal to the larger of the two
$`\mathcal K`$ values plus $`1/L`$. Both conditions in (7.1)
hold and that bound times $`\log(200L)`$ tends to zero by (7).
In (7.4) the parity sums are $`2W_p`$, both $`\alpha`$ parameters
tend to one, $`u_*`$ stays bounded and the coefficient $`q`$ is
asymptotic to half the radius parameter. Thus the second and
third inequalities there give (9) with absolute comparison constants
for any fixed $`R`$ once $`L`$ is sufficiently large.

Take $`p\equiv L\pmod 2`$ and put $`J=W_p+Q`$. By (8)–(9),
$`J(s)\le C(100R)^b J(r)`$, since $`B\le B+H\le2B`$.
By [Z Lemma 3.3, equation (3.14)](https://arxiv.org/pdf/2612.08910#page=14),

```math
 \sum_{\substack{j\le L\\j\equiv L\pmod 2}}jT_j
 \le\frac{L(L+1)}2 T_L,\qquad T_L\le 2L\epsilon.
```

Hence the part of $`W_p(r)`$ through $`L`$ is $`O(R^3\epsilon)`$.
By (6) the part of $`Q(r)`$ through $`L/2`$ is $`O((1+R)\epsilon)`$.
The remaining terms together are at most
$`(100R)^3e^{-(R-1/100)/2}J(s)`$, by comparing factors termwise.
Fix $`R`$ sufficiently large to absorb this tail too. This gives
$`J(s)\lesssim\epsilon`$.

## 5. Recovering the required parities

If $`L`$ is even, (9) gives $`B(s)\lesssim\epsilon`$, so
$`W_1(s)\lesssim\epsilon`$ as well. The formula for $`B`$ in
Section 3 gives $`1-\Re t_1\lesssim\epsilon`$ and hence
$`1-|t_1|^2\lesssim\epsilon`$.

If $`L`$ is odd, (9) gives $`A(s)\lesssim\epsilon`$. Also
$`|t_1-1|^2\lesssim E(s)\le Q(s)\lesssim\epsilon`$.
Using (8),

```math
 W_0(s)\lesssim B(s)+H(s)=A(s)+2H(s)
 \lesssim\epsilon+1-|t_1|^2,
```

because $`2(1-\Re t_1)=|t_1-1|^2+1-|t_1|^2`$.
Now [the individual kernel comparison (5)](kernel.md#consequence-for-univalent-functions)
proves (1) and (2).

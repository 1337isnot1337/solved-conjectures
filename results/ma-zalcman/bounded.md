# The bounded smaller indices and a finite-exception theorem

[Large smaller indices](README.md) · [Kernel differences](oscillation.md) ·
[Mass at a single frequency](motion.md) · [Neighboring sums](neighbors.md)

**Theorem.** There is an absolute $`M_0`$ such that the sharp
inequality

```math
 |a_n a_m-a_{n+m-1}|\le(n-1)(m-1)
 \tag{1}
```

holds for every normalized univalent function on the disk and all
integers $`2\le n\lt m`$ with $`m\ge M_0`$. Equality there holds
only for Koebe rotations. In particular only a finite set of
off-diagonal pairs remains to be considered. This argument gives no
numerical bound on that set.

The [argument for large smaller index](README.md) reduces the proof to fixed
$`n\ge2`$ and $`m\to\infty`$. Suppose, along such a sequence of
pairs and functions, that the left side of (1) is at least the right
side and that none of the functions is a Koebe rotation.
Pass to a subsequence of constant parity for $`m`$.
Set $`h=n-1`$, $`N=m+h`$ and

```math
 d=1-|a_m|/m,\qquad W=1-|t_1|^2,\qquad \tau_j=T_j/j.
```

Here and below use the [notation for the coefficients](README.md#plan-and-dependencies).
In particular $`t_1=a_2/2`$, and $`d\gt0`$.
Constants may depend on the fixed $`n`$.

## 1. Eliminating larger deficits

The [arc estimates](arc.md) give a rotation with
$`a_N-a_m=O(m^{1-1/20})`$. By (1)'s assumed reverse and
$`|a_n-1|\le n+1`$ this forces $`|a_m|\gtrsim_n m`$.
By (2) and (5) of the same estimates,

```math
 \frac{|a_n-1|^2}{h^2}\le1+2\log(m/|a_m|)+O_n(m^{-1/20}),
```

because $`\sum_{j=1}^{n-1}(n-j)^2/j\le h n(2n-1)/6`$ and
$`2(2n-1)/(3h)\le2`$. For $`x\ge0`$,
$`1-(1+2x)e^{-2x}\ge2x^2e^{-2x}`$.
With $`x=-\log(1-d)`$ and $`1-d`$ bounded below, this proves

```math
 (1-1/m)^2\le\frac{|a_n a_m-a_N|^2}{h^2m^2}
 \le1-c_n d^2+O_n(m^{-1/20})
```

for some $`c_n\gt0`$. Thus $`d\to0`$ and
$`d\le(\log m)^{-3}`$ eventually.

## 2. The cost of a low-frequency perturbation

Use [the radial estimates](radial.md) at $`L=m`$ and their fitted
rotation from now on. We have
$`\sum_{j\le2m}j|g_j|^2=O(d)`$, so $`W=O(\sqrt d)`$ and
$`a_n=n+O(\sqrt d)`$.
We claim that for each fixed $`b`$,

```math
 \sum_{j=1}^{b}|t_j-1|^2/j \le d-\tau_m+o(d).
 \tag{2}
```

Repeat the [perturbation argument](arc.md#resetting-the-low-logarithmic-coefficients)
with $`H(z)=\sum_{j=1}^{b}(1-t_j)z^j/j`$ and the probability
measure $`d\nu=|P(e^{i\theta})|^2d\theta/(2\pi A_m)`$ for
$`P(z)=\sum_{i\lt m}c_i z^i`$. This time we retain the exact
coefficient weights. For fixed $`j`$,

```math
 \int z^j\,d\nu
 =\frac1{A_m}\sum_{i=0}^{m-1-j}c_i\overline{c_{i+j}}
 =1-j/m+O_j(d+\sqrt{d/m}),
 \qquad z=e^{i\theta}.
```

Indeed write $`c_i=\alpha+v_i`$ using the fit
$`\sum_{i\lt m}|v_i|^2=O(md)`$. The two first-order sums differ
from their counterparts in $`A_m`$ only in $`j`$ terms at the ends.
The quadratic sums are $`O(md)`$ and $`A_m=m(1+O(d))`$.
This also gives $`\int|z-1|^2d\nu=o(1)`$. As
$`|H(z)-H(1)|\lesssim_b\sqrt d\,|z-1|`$, the integrated error
after the linear term in $`\exp(H-H(1))`$ is $`o(d)`$.
Taking the logarithm, the square of the integrated linear term
is $`o(d)`$ as well. Consequently

```math
 \log\left|\int e^H\,d\nu\right|
 =\Re\sum_{j\le b}(1-j/m)(1-t_j)/j+o(d).
```

The same inner product and formal Lebedev–Milin bounds as in
the arc proof give
$`\sum_{j\le b}(1-j/m)|t_j-1|^2/j\le L_m+o(d)`$.
Now $`L_m\le-\log(1-d)-\tau_m`$ gives (2).
In particular (5) of the arc proof, specifically the interpolation
bound for $`|a_n-n|`$, implies

```math
 \frac{|a_n-n|^2}{2nh}
 \le\frac{2}{nh}\sum_{j=1}^{n-1}\frac{(n-j)^2}{j}(d-\tau_m)
 +o(d)
 \le\frac{2n-1}{3}(d-\tau_m)+o(d).
 \tag{3}
```

## 3. How large a jump is necessary?

Use $`\Delta=d`$ if $`n`$ is odd and $`\Delta=d+W`$ if $`n`$ is even.
By [radial propagation](radial.md), $`\tau_N=O(\Delta)`$.
Put $`J=\tau_N-\tau_m`$ and $`c=N/m`$. We will use

```math
 a_N/a_m=c\left(1-J+o(\Delta)+i O(\sqrt d/m)\right),
 \tag{4}
```

where the quantity after $`i`$ is real.
For details, if $`\Phi_j(z^k)=(1-k/j)_+`$, then
$`a_j/j=\Phi_j(e^{2G})`$. We may truncate $`G`$ below degree
$`N`$. Its absolute coefficient sum is $`O(\sqrt{d\log m})=o(1)`$,
and the weights of $`\Phi_N-\Phi_m`$ differ from zero by at most
$`h/m`$. The part of $`e^{2G}`$ beyond the constant and linear
terms therefore contributes $`O(d\log m/m)=o(d)`$ to the difference.
For $`\mu_j=\Phi_j(G)`$ we have
$`|\mu_N-\mu_m|=O(\sqrt d/m)`$ by Cauchy–Schwarz since
$`\sum_{k\lt N}|(\Phi_N-\Phi_m)(z^k)|^2/k=O(m^{-2})`$.
The real part of $`2(\mu_N-\mu_m)`$ equals
$`-J+O(d/m)`$ by (5) of the main argument and the change in the
weights of $`\sigma_j`$. Finally division by
$`a_m/m=1+O(\sqrt{d\log m})`$ changes the small difference by
$`o(d)`$, proving (4).

The assumed violation gives
$`(n-c)^2\le(1-d)^2|a_n-a_N/a_m|^2`$ since
$`n-c=h(1-1/m)`$. The imaginary error in (4) contributes $`o(d)`$
to the square since $`\Im a_n=O(\sqrt d)`$.
Expanding and using
$`|a_n-c|^2-(n-c)^2=(c/n)|a_n-n|^2+(1-c/n)(|a_n|^2-n^2)`$
gives

```math
 J\ge h d-\frac{|a_n-n|^2}{2nh}
      +(1+O(1/m))\frac{n^2-|a_n|^2}{2n}
      +o(\Delta).
 \tag{5}
```

A multiplicative error is kept on the nonnegative last deficit.
It is bounded below before this factor by
$`n(1-e^{-2T_n/n})/2=(1+o(1))T_n`$ via Lebedev–Milin,
since the low coefficients tend to the Koebe values.

## 4. The jump bound and the last case

The [neighboring-sum estimates](neighbors.md) give $`J=o(d)`$ for
odd $`n`$. This contradicts (3) and (5) because
$`h-(2n-1)/3=(n-2)/3\gt0`$.

For even $`n`$ those estimates provide a number $`w\ge0`$ with

```math
 w\le W+o(\Delta),\qquad
 T_n\ge w-o(\Delta),\qquad T_n\gtrsim_n W,\qquad
 J\le \sqrt{2w\tau_m}+w/2+o(\Delta).
 \tag{6}
```

In addition, if $`w`$ and $`\tau_m`$ are both bounded below
by a positive constant times $`\Delta`$ and $`w=2\tau_m+o(\Delta)`$,
equality up to $`o(\Delta)`$ in the last bound is impossible.

If $`n\ge4`$, (3) and (5) force
$`J\ge \tau_m+c'_n d+(1+o(1))T_n+o(\Delta)`$
for some $`c'_n\gt0`$, since $`\tau_m\le d+O(d^2)`$.
For $`0\lt\eta\lt1`$,

```math
 \sqrt{2w\tau_m}+w/2
 \le(1+\eta)\tau_m+
 \left(\tfrac12+\tfrac1{2(1+\eta)}\right)w .
```

Choosing $`\eta\lt c'_n`$ gives a contradiction by (6),
as $`d+T_n\gtrsim_n\Delta`$.

For $`n=2`$, $`T_2=W`$ and (5) becomes
$`J\ge d-|t_1-1|^2+W+o(\Delta)`$.
Use (2) with $`b=2`$ and the identity

```math
 \tau_m+w-(\sqrt{2w\tau_m}+w/2)
 =(\sqrt{\tau_m}-\sqrt{w/2})^2 .
```

The only remaining possibility has $`W=w+o(\Delta)`$,
$`w=2\tau_m+o(\Delta)`$, $`|t_2-1|^2=o(\Delta)`$,
and equality to leading order in (6).
By the strictness assertion this requires $`W=o(\Delta)`$
and $`\tau_m=o(\Delta)`$, passing to subsequences if necessary.
But the exterior area theorem for the reciprocal of the odd
univalent map $`z C(z^2)`$ gives

```math
 3|(t_1^2-t_2)/2|^2\le 1-|t_1|^2=W.
```

Indeed $`[z^2]C^{-1}=(t_1^2-t_2)/2`$. This forces
$`|t_1-1|^2=o(\Delta)`$ since $`t_1\to1`$.
Now (5) and (6) contradict $`d\sim\Delta`$.
This finishes the reduction to a finite set of pairs.

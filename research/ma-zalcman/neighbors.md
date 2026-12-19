# Jumps of nearby Milin sums

[Finite-exception theorem](bounded.md) · [Kernel differences](oscillation.md) ·
[Single-frequency bound](motion.md)

In the setting of [Section 2 of the finite-exception proof](bounded.md),
let $`m\to\infty`$, $`n\ge2`$ fixed, $`h=n-1`$, and put

```math
 d=1-|a_m|/m\in(0,(\log m)^{-3}],\qquad
 W=1-|t_1|^2,\qquad \tau_j=T_j/j,\qquad J=\tau_{m+h}-\tau_m.
```

Use the fitted input rotation at $`m`$. We prove the following
estimates.

* If $`n`$ is odd then $`J=o(d)`$.
* If $`n`$ is even, put $`\Delta=d+W`$. There is $`w\ge0`$ with

```math
 w\le W+o(\Delta),\quad T_n\ge w-o(\Delta),\quad T_n\gtrsim_n W,
 \qquad J\le\sqrt{2w\tau_m}+w/2+o(\Delta).
 \tag{1}
```

  If $`w=2\tau_m+o(\Delta)`$ and $`w\gtrsim\Delta`$, the last
  inequality cannot hold with equality up to $`o(\Delta)`$.

## 1. A common integral and the matching-parity comparison

Use the [chain notation](motion.md) $`R_k,D_k,\beta`$, and
the [kernel notation](oscillation.md) $`H_{j,k}`$ with
$`y=e^{-u/2}`$ and $`p=1-e^{-u}`$. Here $`D_k`$ denotes the chain
quantity only. By [Zhang (2.16) and (3.9)](https://arxiv.org/pdf/2612.08910#page=8),

```math
 T_j=\int\sum_{k\ge1} H_{j,k}|R_k|^2\,d\beta .
 \tag{2}
```

Write $`\Delta=d`$ for odd $`n`$. We have the full version of
the [single-frequency lemma](motion.md) except when both $`n,m`$
are odd, in which case we use its odd version. More precisely, with
$`\chi_k`$ as there and $`\rho,c`$ from the
[radial kernel formula](kernel.md#an-exact-radial-sum) for $`L=m`$,

```math
 \frac1m\int\sum_{k\ge1}\chi_k\frac{\rho^k}{c}|R_k|^2d\beta
 \lesssim\Delta .
 \tag{3}
```

Indeed by [radial estimates (8)–(9)](radial.md#5-recovering-the-required-parities)
the relevant $`W_p(s)`$ are $`O(\Delta)`$, using both parities
in the full version and odd alone in the odd version. Insert (2)
and use the lower bound (3) of the kernel argument, since
$`\min(1,m^2p)\asymp\min(1,m^2u)`$.
For $`u\le A/m`$ and $`k\le7m`$, $`\rho^k/c\gtrsim1`$
for every fixed $`A`$ and large $`m`$. This verifies the hypothesis
of the single-frequency lemma. Also
$`T_j=O(m\Delta)`$ for $`j=m+O(1)`$ in the relevant parities,
by the same kernel estimates. Hence replacing the denominator
$`j`$ in $`\tau_j`$ by $`m`$ costs $`o(\Delta)`$.

For any fixed shift to $`j=m+O(1)`$ we now have

```math
 \tau_{j+2}-\tau_j=o(\Delta)
 \tag{4}
```

in the full version, and for odd $`j`$ in the odd version.
Here are the details on passing from the kernel bounds to (4).

1. For $`mp`$ large the first [difference estimate](oscillation.md)
   bounds the kernel difference by a small multiple of
   $`\rho^k/c`$. The limiting upper bound on the multiple goes to
   zero as the lower cutoff for $`mp`$ tends to infinity.
2. On $`mp\le A`$ the difference is uniformly small outside a
   fixed window $`|k-m|\le B`$, with limiting upper bound going
   to zero as $`B\to\infty`$, by estimate 2. Where
   $`\chi_k\lt1`$ in the odd version, $`j-1-k`$ is odd.
   Estimate 3 gives the bound $`O(\chi_k/m)`$ there.
3. Inside the window the absolute difference is $`O(\chi_k)`$ by
   [kernel bound (2)](kernel.md). Its normalized integral is
   $`o(\Delta)`$ for fixed $`A,B`$ by the single-frequency lemma,
   since $`u\le2A/m`$ eventually.

Use (3) in the first two steps and then let the cutoffs increase.
This proves (4), hence the assertion for odd $`n`$.
For even $`n`$, (4) gives
$`J=\tau_{m+1}-\tau_m+o(\Delta)`$.

## 2. Comparing the two shifts

From now on $`n`$ is even. The same argument for the difference
$`H_{m+1,k}-H_{m,k}`$ shows that the part with $`mp\ge\eta`$ has
absolute integral against $`|R_k|^2d\beta/m`$ summed over $`k`$
of size $`o(\Delta)`$, for each fixed $`\eta\gt0`$.
Choose $`\eta_m\downarrow0`$ sufficiently slowly that this remains
true, by successive use of $`\eta=1,1/2,1/3,\ldots`$.
Write $`I=\{u:mp\lt\eta_m\}`$, an initial interval of length
$`o(1/m)`$.

Define the squared norm and two shifted vectors by

```math
 \|X\|_*^2=\frac1m\int_I\sum_{k=1}^{m-1}
 H_{m,k}|X_k|^2\,d\beta,\qquad
 R_k^+=R_{k+1},\quad R_k^-=R_{k-1}.
```

This is an $`L^2`$ norm for the indicated measure. Both signs give

```math
 J=\|R^\pm\|_*^2-\|R\|_*^2+o(\Delta),\qquad
 \|R\|_*^2\le\tau_m .
 \tag{5}
```

Indeed, [the first small-time estimate](oscillation.md#proof-of-the-small-time-estimates)
allows the replacement of $`H_{m+1,k\pm1}`$ by $`H_{m,k}`$ in
the shifted sums with error $`o(\Delta)`$ by (3).
At the top the omitted terms have $`k=m+O(1)`$ and the
single-frequency lemma applies. At the bottom $`R_0=0`$, and the
term at $`k=1`$ costs $`O(W/m)`$ since
$`W=T_2=\int e^{-u}|R_1|^2d\beta`$.

Return to the fixed rotation at time zero. From (1) of the
single-frequency proof, (3) and Cauchy–Schwarz,

```math
 \begin{aligned}
 \frac1m\int_I\sum_{k=1}^{m+1}|t_k(u)-1|^2\,du
 &\lesssim |I| d + m^2|I|^2\Delta=o(\Delta).
 \end{aligned}
 \tag{6}
```

For the initial values use $`\sum_{k\le m+1}|t_k-1|^2/k=O(d)`$.
For the changes integrate $`kD_k`$ over the time interval up to
$`u`$, then square and sum. It follows, since $`H_{m,k}`$ is
bounded on $`I`$, that

```math
 R^+-R=C^++o_{*}(\sqrt\Delta),\qquad
 R^--R=C^-+o_{*}(\sqrt\Delta),
 \quad C_k^+=\bar\xi^k(1+\bar\xi),\quad
 C_k^-=-\bar\xi^{k-1}(1+\bar\xi).
 \tag{7}
```

Here $`o_*`$ is in the displayed norm. The differences in (7)
use only the two adjacent $`t`$ values, including $`t_0(u)=1`$.

Take $`w=\int_I|1+\xi|^2d\beta`$.
For index one, the change in $`t_1`$ is bounded by
$`(|I|\int_I|R_1|^2d\beta)^{1/2}`$.
Together with $`|t_1(0)-1|^2=O(d)`$ this gives
$`\int_I|t_1(u)-1|^2d\beta=o(\Delta)`$.
Using $`T_2`$ in (2) therefore gives
$`w\le W+o(\Delta)`$. For fixed even $`n`$ the weight $`H_{n,1}`$
tends uniformly to one on $`I`$, so $`T_n\ge w-o(\Delta)`$.
Finally $`T_n\gtrsim_n T_2`$ follows directly from the common
nonnegative Legendre expansion
[Zhang Lemma 3.3, (3.12)–(3.13)](https://arxiv.org/pdf/2612.08910#page=14),
using the term of degree one.

The sum of the positive-frequency weights $`H_{m,k}`$ is
$`(m-H_{m,0})/2`$ by evaluation at angle zero.
Here $`H_{m,0}=O(1)`$, so $`\|C^\pm\|_*^2=w/2+o(\Delta)`$.
Cauchy–Schwarz in (5) with (7) gives (1).

## 3. Strictness at the critical ratio

Suppose $`w=2\tau_m+o(\Delta)`$, $`w\gtrsim\Delta`$ and the
bound for $`J`$ in (1) is attained up to $`o(\Delta)`$.
Equations (5) and (7) imply for both signs

```math
 \|R-C^\pm\|_*^2=o(\Delta).
 \tag{8}
```

Indeed $`2\Re\langle R,C^\pm\rangle_*=J-w/2+o(\Delta)
=2\tau_m+o(\Delta)`$, while both squared norms are at most
$`\tau_m+o(\Delta)`$. Taking the difference between the two
comparisons in (8) gives

```math
 \int_I |1+\xi|^4d\beta=o(\Delta).
 \tag{9}
```

We first show that for every fixed $`B\gt0`$,

```math
 \int_{I\cap[0,B/m^2]} |1+\xi|^2d\beta=o(\Delta).
 \tag{10}
```

On this time interval
$`\sum_{j\le m}|t_j(u)-1|^2/j\lesssim_B\Delta`$.
This follows from (2) of the single-frequency proof and the
Cauchy–Schwarz bound on the change, with squared cost at most
$`(B/m^2)\int_I\sum_{j\le m}j|R_j|^2d\beta=O_B(\Delta)`$.
For $`1\le k\le b m`$, $`0\lt b\lt1/2`$, we obtain

```math
 |R_k-R_k^0|\lesssim_B b m\sqrt\Delta,\qquad
 R_k^0=(1+\bar\xi)\sum_{i=0}^{k-1}\bar\xi^i .
```

Thus the squared norm of the error restricted to these times
and frequencies is $`O_B(b^3\Delta)`$. Where
$`|1+\xi|\le1/2`$, the geometric sum gives

```math
 |R_k^0-C_k^+|
 = |1+\xi|\frac{|1-(2-\bar\xi)\bar\xi^k|}{|1-\bar\xi|}
 \gtrsim |1+\xi| .
```

On $`I`$ the sum of the weights through $`b m`$ is at least
$`b m/4`$ for large $`m`$ by the consecutive-pair bound in
[the small-time estimates](oscillation.md#proof-of-the-small-time-estimates).
Combine with (8) to bound the integral in (10) on
$`|1+\xi|\le1/2`$ by $`O_B(b^2\Delta)+o_b(\Delta)`$.
The complement costs $`o(\Delta)`$ by (9).
Let $`b`$ tend to zero to prove (10).

Choose $`B_m\to\infty`$ sufficiently slowly that (10) holds with
$`B_m`$ in place of $`B`$. On the remainder
$`I\cap(B_m/m^2,\infty)`$, $`mp\to0`$ and $`m^2p\to\infty`$
uniformly. The last small-time estimate gives $`H_{m,k}\ge1/4`$
through $`m/2`$ for large $`m`$. Use the unweighted squared norm
with measure $`d\beta/m`$ and counting measure over
$`1\le k\le m/2-1`$ there. In this norm (8) bounds both
$`R_k-C_k^+`$ and $`R_{k+1}-C_{k+1}^+`$ by $`o(\sqrt\Delta)`$.
Equation (7) bounds $`R_{k+1}-R_k-C_k^+`$ in the same way.
Consequently $`C_{k+1}^+-2C_k^+`$ also has this bound.
But its modulus is at least $`|1+\xi|`$ since
$`|C_{k+1}^+|=|C_k^+|=|1+\xi|`$.
The integral of $`|1+\xi|^2`$ on the remainder is therefore
$`o(\Delta)`$ as well. This contradicts $`w\gtrsim\Delta`$,
completing the proof of strictness.

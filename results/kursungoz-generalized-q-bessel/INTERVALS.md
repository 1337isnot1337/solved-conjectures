# Fourier error certificates

This note proves (11) for U and F and the remaining sign checks
for F in the [main proof](PROOF.md). It describes all reductions to
the interval operations in [fourier.cpp](fourier.cpp). See the
[verification guide](VERIFICATION.md) for the build and run.
The argument uses closed interval covers. Individual samples inside
an interval are never used as evidence for the whole interval.

## 1. Common cost

Use the notation of (7)–(11). For one selected occurrence put

```math
 \Pi=p-(p-d)u^4(1-X/W)^{-\lambda}.
```

When $`p=d`$ take $`\Pi=p`$. The required inequality is nonnegative
mean of $`\Pi-\mathcal{E}_j/\gamma_j`$. In particular it is harmless
for this expression to be negative on some branches.

The routine $`\mathrm{local\_error}`$ implements (9)–(10). To handle
a scale approaching zero, suppose the cost must be divided by $`l\gt 0`$
and we have already divided $`\delta,D,B`$ by $`f\gt 0`$. Compute
$`c_n/f`$ starting at $`n=1`$, namely

```math
 c_1/f=\delta/f,\qquad
 c_2/f=(\delta c_1/f-D/f)/2,\qquad
 c_3/f=(\delta c_2/f-Dc_1/f-3B/f)/3 .
```

Continue by (9) using the undivided parameters. Multiply the phase
part of (10) by $`f/l`$ and supply $`h_4/l`$ as the box coefficient.
Thus no interval division by a vanishing scale is needed.

Besides $`J`$ pass in $`z_*=1/Q`$. The weights $`w_n,M_k,U_j`$
are nondecreasing in their argument, so use upper endpoints.
For the box term the argument is $`z_* /(1-Dz_*)`$, increasing
in both variables. For the prefactor $`J/(1-Dz_*)`$ take an upper
bound on $`J`$ and a lower bound on the denominator. These
operations enclose the cost even when $`D`$ can have either sign.

One other common function is

```math
 S_\lambda(x)=\frac{(1-x)^{-\lambda}-1}{x}
       =\int_0^1\lambda(1-tx)^{-\lambda-1}\,dt,\qquad x\lt 1 .
```

The integral gives the continuous value at zero and shows monotonicity.
With $`y=1-x`$ the routine $`\mathrm{slope}`$ evaluates
$`(1+y+y^2)/y^3`$ for $`\lambda=3`$ or
$`\sum_{i=0}^6 (\sqrt y)^i/((1+\sqrt y)y^{7/2})`$ for $`\lambda=7/2`$.
This removes cancellation and division by $`x`$.

## 2. Certificate U

Here $`p_0=32`$, with **all** $`p\ge1`$ in the induction. Define
$`\beta=p/N`$, $`q_0=1/p`$, $`t=p/(36W)`$ and take
$`(A_1,C_1)=(16,13)`$, $`(A_2,C_2)=(17,14)`$. The two $`C_j`$
here are just constants in a zero-mean term, unrelated to the
high-frequency bound. For each selected length we prove

```math
 \frac{\Pi-(A_j+C_j\beta)t\delta}{l}
 \ \ge\ \frac{\mathcal{E}_j}{l\gamma_j},
 \qquad l=\begin{cases}\beta&a=1,\\d&a\gt 1.\end{cases}
\tag{U1}
```

Averaging after restoring the positive scale proves (11) because the
multiplier of $`\delta`$ before division depends only on the parent
and auxiliary variance.

### 2.1. Seven real parameters

The array $`\mathrm{Cell}`$ in the namespace $`\mathrm{uniform\_case}`$
has the following entries. The initial intervals are deliberately
allowed to include impossible points.

| Position | Parameter | Range |
| --- | --- | --- |
| 0 | $`z=1/a`$ | separate $`1\le a\le15`$, then $`[0,1/16]`$ |
| 1 | $`\beta`$ | $`[0,1]`$ |
| 2 | $`v_*=q_0`$ if $`a=1`$, $`d/p`$ otherwise | $`[0,1]`$ |
| 3 | $`h`$ in (M4) | $`[0,1]`$ |
| 4 | $`D/f`$ | $`[-.1,.4]`$ if $`a=1`$, $`[-.04,.084]`$ otherwise |
| 5 | $`B/f`$ | $`[0,.011]`$ if $`a=1`$, $`[0,c_a]`$ otherwise |
| 6 | $`t`$ | $`[0,1.7]`$ |

Use $`f=\beta`$ if $`a=1`$ and $`f=1`$ otherwise. The bounds on $`D,B`$
are from [MOMENTS.md](MOMENTS.md). In the last range of position
0 the program uses the sentinel $`a=0`$ and the universal $`c_a`$
in (M3). In **all** nonsingleton ranges use

```math
 q_0=v_* z/(1-z),\qquad y=\beta v_* /(1-z),\qquad 1/d=z/(1-z).
```

Thus the limit $`z=0`$ needs no artificial upper bound on $`a`$.
The upper bound on $`t`$ follows already from $`W\ge .6p/36`$.

The routine $`\mathrm{eval}`$ intersects these intervals with necessary
bounds. In code $`b`$ denotes $`\beta`$. First use
$`\beta(1+q_0)\le1`$ and $`0\le y\le1`$. Use (M4)–(M6) to enclose
$`h,\delta,s,\mathop{\mathrm{Var}}x`$ with the notation there. In
particular $`\mathrm{loss}=\ell`$, $`\mathrm{gap}=g`$,
$`\mathrm{w}=(1-s)g`$, and $`\mathrm{var}`$ supplies the upper bound
on $`\mathop{\mathrm{Var}} x/\beta`$. The quantity $`\mathrm{ds}`$
is the undivided $`\delta`$. If $`a=1`$ then $`\delta/f=-\ell`$.
In particular $`\mathrm{var}`$ has lower endpoint zero. Its upper
endpoint uses $`s\ell`$ and, when available, $`(1-s)g/z`$. These are
bounds, so their own intervals need not overlap.

Use the comparisons in Sections 2 and 3 of the moment note to
intersect the $`D/f,B/f`$ intervals. The first lower bound from
(M8) uses the minimum of three **upper** bounds. The second line of
(M7) gives the additional bounds

```math
 \frac1{12}-H_0(s)-\mathop{\mathrm{Var}}x-.037y
 \le D\le
 \frac1{12}-H_0(s)+M/(2-s)^2+.012y ,
```

where the final $`.012y`$ may be omitted for a singleton. Also
$`D\ge1/12-.172s-.037y`$. Bounds needing division by $`z`$ or
$`\beta`$ may be skipped if the divisor interval touches zero.

Let $`R`$ be the maximum of zero and the available lower bounds
on $`36v/p`$ from (2) and Section 4 of the moment note. The code
uses both bounds for $`\mathbb E G/\beta`$, and for $`a\gt 1`$ the
child bound. Thus

```math
 \begin{aligned}
 t&\le\frac1{.6+.4R+2.34(32q_0-1)_+},
 \\ J&=\frac{.78}{1+(.38\cdot36v/p-.6)t}
 \le\frac{.78}{1+(.38R-.6)t},
 \\ 1/Q&=36q_0tJ\le36/31.
 \end{aligned}
```

The code uses the upper bound on $`J`$ only if its denominator is
certifiably positive. The last cap follows from (2) and the
auxiliary variance. The lower endpoints on $`J,1/Q`$ can safely
be set to zero.

### 2.2. Normalized inequality

For $`a\gt 1`$ put $`r=1/(1-z)`$, $`\epsilon=(.5+3z)y\beta q_0`$.
Expanding the finite sums gives

```math
 L/l=(3-3y+y^2-\epsilon)/36,\qquad
 J_0/l=((2-y)(\beta r-1)+\epsilon)/36.
```

For $`a=1`$ these are $`0`$ and $`(2-y)/36`$. In both cases use

```math
 X/l=.4(D/f)(f/l)+.6J_0/l+.22 L/l .
```

For the box coefficient use $`h_4/l=0`$ at $`a=1`$ and otherwise
$`(1-2y+2y^2-y^3+y^4/5)/2880\le1/2880`$. With
$`U=1+u+u^2+u^3`$ the program evaluates the left of (U1) as

```math
 P_0-t\left[P_1\,36(X/l) S_\lambda(X/W)
      +(A_j+C_j\beta)(f/l)(\delta/f)\right],
```

where

| Case | $`P_0`$ | $`P_1`$ | $`X/W`$ |
| --- | --- | --- | --- |
| $`a=1`$ | $`U`$ | $`u^4`$ | $`36ty(X/l)`$ |
| $`a\gt 1`$ | $`1+(1-v_*)\beta r U`$ | $`(1-v_*)u^4`$ | $`36tv_*(X/l)`$ |

Indeed $`1-u^4=yU`$. All occurrences of the apparent singularities
have now cancelled. The right side is the common cost from Section 1
divided by $`\gamma_j`$. An interval reaching $`X/W\ge.97`$ is
split before using the formula. At each successful nonempty leaf
the left lower bound exceeds the right upper bound for both orders.

## 3. Certificate F

Here $`p_0=12`$ and $`1\le p\le31`$. The set of nonsingleton
shapes is finite. For each partition of $`p`$ add one to each part to
obtain a sorted list $`A`$ with sum $`n`$. Write $`s`$ for the number
of singletons, $`N=n+s`$. The namespace $`\mathrm{shape\_case}`$
uses

```math
 r=n/N\in[0,1],\qquad k=1/N=r/n .
```

The interval reaching $`r=0`$ covers arbitrarily many fixed points.

### 3.1. Recovering the functions of $`r`$

The variance as a function of $`s`$ has degree at most two, and
$`K`$ has degree at most three. This follows directly from (M1).
All pure singleton contributions to the variance cancel against
$`F(s)`$, leaving $`F(n+s)-F(s)`$ and subsets with at most two
singleton indices. For $`K`$ all pure singleton terms vanish,
so at most three singleton indices occur.

Thus four samples at $`s=0,1,2,3`$ suffice. For those samples the
routine $`\mathrm{build}`$ uses conditional moments to compute

```math
 \begin{aligned}
 V&=\mathbb E_a[V_c+N^2 L+(N\delta)^2],
 \\ K&=\mathbb E_a[K_c+(V_c+N^2 L)N\delta/2+(N\delta)^3/6].
 \end{aligned}
```

The new uniforms have zero third central moment. After a nonsingleton
deletion the child has smaller excess and has already been processed.
For a singleton use the preceding sample. The empty nonsingleton
shape has zero moments at every $`s`$. Interpolate by forward differences.
As a consistency check the cubic coefficient in the variance
interpolation must enclose zero.

The routine $`\mathrm{normalize}`$ converts a polynomial of degree
at most $`e`$ in $`s`$ to its quotient by $`N^e`$ by replacing
$`s^i/N^e`$ by $`(1-r)^i(r/n)^{e-i}`$.
For a nonsingleton, subtract child from parent before normalizing
to get $`D+L,B`$. Use

```math
 L=\frac d{36}(3-3ak+(a^2-a/2-3)k^2),\qquad
 J_0=\frac{(2-y)(ap k-d)+d(a/2+3)k^2}{36}.
```

For a singleton $`D/k,B/k`$ come from the backward differences
$`V(s)-V(s-1),K(s)-K(s-1)`$ normalized at degrees one and two,
respectively, and $`J_0/k=p(2-y)/36`$. The difference at $`s=0`$
is immaterial since there is then no such branch. In the expression
for $`\delta`$, isolate the contribution of the nonsingletons,

```math
 \delta_0=\frac12\sum_{b\in A}\frac{b(a-b)}{a+b},\qquad
 \delta=k\delta_0+(1-r)\frac{a-1}{2(a+1)}.
```

In particular $`\delta/k=\delta_0`$ for the singleton branch.

### 3.2. Integrated comparison

Use $`l=f=k`$ for a singleton, and $`l=f=1`$ otherwise.
Multiply (11) by $`N`$ and group equal lengths. Thus
$`(\Pi-\mathcal{E}_j/\gamma_j)/l`$ has weight $`1-r`$ for the
singleton branch, and $`a n_a`$ for a nonsingleton branch.
For a singleton compute

```math
 \Pi/k=p\left(1+u+u^2+u^3-u^4 (X/k) W^{-1} S_\lambda(X/W)\right).
```

Otherwise evaluate $`\Pi`$ directly. For the auxiliary variance use
an independent parameter $`t\in[0,1]`$ with

```math
 w_*=W^{-1}=\frac{t}{.4v+.6p/36+.78(12-p)_+/12},\qquad
 J=\frac{.78}{1+(.38v-.6p/36)w_*},\qquad
 1/Q=w_*J.
```

For fixed $`v`$ the last product is increasing in $`w_*`$. This gives
a second upper bound by using the upper endpoint for $`w_*`$ in both
places in the product.

Each $`\Pi`$ is concave in $`t`$ since $`X/W`$ is linear in $`t`$
and $`(1-x)^{-\lambda}`$ is convex. Therefore the sum of payments
is bounded below by its smaller endpoint bound on each interval
of $`t`$. The costs are bounded above over the **entire** same
interval. This is the test in $`\mathrm{local\_check}`$. It proves
(11) on the whole square in $`r,t`$, including the sizes where (7)
is required only as an inductive auxiliary result.

### 3.3. Signs

The second test $`\mathrm{sign\_check}`$ uses precisely (12) and
(13) with $`\kappa=K/N^3`$ from the interpolation. In (6) use
the exact expressions for $`C_j`$ and the smallest of the seven
upper bounds from $`h=5.5,6,\ldots,8.5`$. In (3) bound
$`e^{-z^2/2}`$ above by $`(1+z^2/2048)^{-1024}`$.
For $`x\ge0`$ a lower bound on $`\phi(x)`$ is

```math
 .39894\sum_{j=0}^7\frac{(-x^2/2)^j}{j!},
```

by the Taylor remainder and $`.39894\lt 1/\sqrt{2\pi}`$. This remains
a lower bound if the truncated sum is negative.

For a given interval of $`r`$ take the largest $`w=b/64`$,
$`1\le b\le56`$, passing the second-difference test. Require the
first-difference test for **all** branches with that same $`w`$,
using the lower and upper endpoints of the distance bounds for
the interval. Subdivide if any test is inconclusive. For
$`p=12,13`$ impose these tests through $`r=n/(3p)`$, for
$`14\le p\le19`$ through $`r=n/(2p)`$ and for $`20\le p\le31`$
through $`r=1`$. In the other ranges only the integrated comparison
is required. The interval for the cut point is rounded so that the
two subranges overlap.

## 4. Checking the interval calculation

The program assumes IEEE 754 binary64 arithmetic, correctly rounded
basic operations and square root in round-to-nearest mode, gradual
underflow, and the specified build without fused contraction or
reassociation. It uses no trigonometric, exponential or general
power library calls. Each computed endpoint of a basic arithmetic
operation moves one representable value outwards. The functions
$`\mathrm{up},\mathrm{dn}`$ implement these steps by unsigned bit
operations, accounting for the sign and for zero. Except for exact
dyadics, decimal endpoints used as numerical bounds have outward
padding or are deliberately looser than the proved range. For
example the initial upper endpoint 1.7 exceeds $`1/.6`$.
A denominator interval must be strictly positive in any division.
Failure to verify such positivity requires subdivision or fails the
run. The final test may compare endpoints directly since it uses
strict inequalities. An interval excluded by a necessary bound in
U is also a successful leaf.

For U the program considers a selection of possible midpoint splits
and chooses one based on the two trial bounds. The scores guide
the order of work only. Both closed halves must pass. In F the
program tries subdivision of $`t`$ and on failure splits $`r`$,
testing the whole $`t`$ interval anew in each child. Here too both
children must pass. The program has finite depth and work limits.
Hitting a limit on an unresolved cell cannot cause success.
No saved leaf data, guesses about a parameter mesh or external
solver results are used.

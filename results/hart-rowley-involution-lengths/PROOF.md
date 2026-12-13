# Unimodality of the length profile of a signed involution class

**Theorem.** Fix a rank $`n`$ and one involution class in $`W(B_n)`$.
Read its Coxeter length counts at the even lengths if the class has
even length, and at the odd lengths otherwise. This sequence is
weakly increasing up to some index and weakly decreasing thereafter.

This is the type B assertion of [Hart and Rowley, Conjecture 6.2(i), p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
Together with the [type A consequence of the proof for Kurşungöz](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/PROOF.md)
this would give all of part (i). The result on type A is used below
at the boundary. We count one class at a time. Part (ii) adds different
classes together and is outside the theorem.

This is a computer-assisted proof. The [class calculation](CLASS.md)
gives the recurrence, boundary reductions, exact moments and tiling
representation. The other supporting arguments treat the [small cases](SMALL.md),
[low frequencies](MOMENTS.md) and [high frequencies](FREQUENCIES.md).
See the [verification guide](VERIFICATION.md) for commands and review status.

## 1. Induction and coverage

Use $`m`$ for the transposition count and $`a,b`$ for the numbers of
positive and negative fixed points. With $`n=2m+a+b`$,
$`q=t^2`$ and $`[j]=\sum_{i=0}^{j-1} q^i`$, [the class calculation](CLASS.md)
identifies the required polynomial after removing $`t^{m+b^2}`$ as

```math
 P_{m,a,b}=P_{m,a-1,b}+q^{2m+a}P_{m,a,b-1}
               +[2n-2]P_{m-1,a,b}.
\tag{1}
```

Use $`P_{0,0,0}=1`$ and omit impossible branches. Reversal exchanges
$`a,b`$. By induction on $`n`$ we prove unimodality for all parameters,
taking $`a\ge b`$ at each step. Thus $`p=m+\min(a,b)=m+b`$ here.

* The cases $`m=0`$ or $`b=0`$ follow from the boundary reductions.
* [Exact signs](SMALL.md) prove the induction step for $`p\le14`$
  at every rank, and for $`n\lt 112`$ for all $`p`$.
* It remains to assume $`m,b\ge1,\ n\ge112,\ p\ge15`$.

Normalize $`P`$ by $`P(1)`$. Write $`X`$ for the corresponding integer
random variable, $`\mu`$ for its mean, $`V=S^2`$ for its variance and
$`c_k=\Pr(X=k)`$, extended by zero. The branches of (1) enter with
probabilities $`a/n,b/n,2m/n`$. Each branch is unimodal by induction,
since a shift and multiplication by an interval preserve unimodality
as proved in [the small cases](SMALL.md).

Mode locations may differ. Following the induction idea from
[the type A argument](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/PROOF.md),
take $`w=16/25`$ and set

```math
 j_-=\lceil\mu-w S\rceil,\qquad j_+=1+\lfloor\mu+w S\rfloor .
```

It suffices to show the following two claims.

1. Every branch has positive first difference at $`j_-`$ and negative
   first difference at $`j_+`$. First differences here are the value at
   the given index minus the preceding value.
2. The mixture satisfies $`c_{k+1}-2c_k+c_{k-1}\lt 0`$ for $`j_-\le k\lt j_+`$.

Indeed to the left of $`j_-`$ the branch first differences are
nonnegative by unimodality. To the right of $`j_+`$ they are
nonpositive. Between the two indices the first differences of the
mixture strictly decrease. This proves the induction step.

## 2. The Fourier estimates we need

Use $`\psi(\theta)=\mathbb E e^{i\theta(X-\mu)}`$ and
$`\phi(x)=e^{-x^2/2}/\sqrt{2\pi}`$. The two estimates are valid
also for classes with a missing type of cycle. In these estimates
$`S`$ denotes the standard deviation of the class being tested.

For $`n\ge110`$ the [moment argument](MOMENTS.md) gives

```math
 \frac{1}{\pi}\int_0^4 u^i
       \big|\psi(u/S)-e^{-u^2/2}\big|\,du
 \le
 \begin{cases}
 .046,& i=1,\ p\ge14,
   \\  .102,& i=2,\ p\ge15 .
 \end{cases}
\tag{2}
```

For $`n\ge110,\ p\ge14`$ the [high-frequency argument](FREQUENCIES.md)
proves $`V/n^2\ge p/24`$ and

```math
 \frac{1}{\pi}\int_4^{\pi S} u^2|\psi(u/S)|\,du \lt  .078.
\tag{3}
```

For $`u`$ in this last integral, $`u\le u^2/4`$. This also gives an
upper bound $`.078/4`$ for the first power. The Gaussian integrals
on $`[4,\infty)`$ with powers one and two, divided by $`\pi`$, are
respectively $`e^{-8}/\pi\lt .00011`$ and at most
$`(4+1/4)e^{-8}/\pi\lt .00046`$, by integration by parts.

### Curvature of the mixture

In Fourier inversion at location $`k-\mu`$ the central second
difference has multiplier $`-4\sin^2(\theta/2)`$. Compare with
$`\phi''`$ by substituting $`u=S\theta`$ and multiplying the second
difference by $`S^3`$. The multiplier in the resulting integral has
magnitude at most $`u^2`$. On the Gaussian inside the cutoff replace it
by $`-u^2`$ at cost at most

```math
 \frac{1}{12\pi S^2}\int_0^\infty u^4 e^{-u^2/2}\,du
 =\frac{1}{4\sqrt{2\pi}S^2} \lt  .00005.
```

Indeed $`0\le \theta^2-4\sin^2(\theta/2)\le\theta^4/12`$ in this
range. The use of positive frequencies and divisor $`\pi`$ follows
from conjugate symmetry. Hence

```math
 \big|S^3(c_{k+1}-2c_k+c_{k-1})-\phi''((k-\mu)/S)\big|
 \le .102+.078+.00046+.00005 \lt  .19.
```

For $`|x|\le w`$ we have
$`-\phi''(x)=(1-x^2)\phi(x)\ge (1-w^2)\phi(w)\gt .19`$, proving claim 2.

### Slopes of every branch

A branch is a shifted child plus an independent uniform variable on
$`0,\ldots,l-1`$, with $`l=1,1,2n-2`$ respectively. Use $`T`$ for the
child standard deviation, $`\mu_{\rm br}`$ for the branch mean, and
$`c^{\rm br}`$ for its probabilities. The child rank is at least 110
and its parameter $`p`$ is at least 14, also if reversal is needed.

At $`j=j_\pm`$ set $`x=(j-1/2-\mu_{\rm br})/T`$ and $`z=l/(2T)`$.
The first difference of the branch is the difference of two child
probabilities spaced $`l`$ apart, divided by $`l`$. After scaling by
$`T^2`$ we therefore compare it with

```math
 G(x,z)=\frac{\phi(x+z)-\phi(x-z)}{2z}.
```

The scaled multiplier for both expressions is
$`-i\sin(zu)/z`$, of magnitude at most $`|u|`$. Thus (2) and (3)
applied to the **child** give

```math
 \big|T^2(c^{\rm br}_j-c^{\rm br}_{j-1})-G(x,z)\big|
 \le .046+.078/4+.00011 \lt  .067.
```

This comparison keeps the full box width even in the third branch.
The sign of $`G`$ is opposite to the sign of $`x`$ when $`x\ne0`$.
Also

```math
 |G(x,z)|= |x|\phi(x)e^{-z^2/2}
           \frac{\sinh(|x|z)}{|x|z}
 \ge |x|\phi(x)e^{-z^2/2}.
```

With $`\delta=\mu_{\rm br}-\mu`$ the two midpoints differ by at most
$`1/2`$ from the respective endpoints $`\mu\pm wS`$. Define

```math
 L=\frac{w S-|\delta|-1/2}{T},\qquad
 H=\frac{w S+|\delta|+1/2}{T}.
```

The check in Section 3 proves $`L\gt 0`$ and

```math
 \min\{L\phi(L), H\phi(H)\} e^{-z^2/2}\gt .067.
\tag{4}
```

Therefore the standardized locations have opposite signs, with
magnitudes between $`L`$ and $`H`$. The function $`y\phi(y)`$ has no
interior minimum on the positive half-line. This proves claim 1 and
finishes the induction, subject to the stated checks.

## 3. Certifying the slope comparison

Here are the exact inputs to `slopes` in [fourier.cpp](fourier.cpp).
Let $`\alpha=m/p,\ t=p/n,\ h=1/p,\ r=th`$. Start with

```math
 0\le\alpha\le1,\qquad 0\le t\le1/2,\qquad 0\le h\le1/15.
```

Keep $`h\le\alpha\le1-h`$ because $`m,b\ge1`$ and
$`r\le1/112`$ by rank. Write $`M,A,B,Y`$ for the transposition count
divided by $`p`$, positive fixed point count divided by $`n`$,
negative fixed point count divided by $`p`$ and rank divided by $`n`$.
Even for the child the two denominators refer to the parent.
By [the moment formulas](CLASS.md) the variance divided by $`n^2p`$ is

```math
 \mathcal V(M,A,B,Y)=
 \frac{M(40Y^2-48YMt+16M^2t^2+8r(Y-2Mt)-35r^2)
                      +BA(15Y-10Mt+15r)}{180}.
```

For the parent the inputs are
$`(\alpha,1-(1+\alpha)t,1-\alpha,1)`$. For the three children
subtract respectively

```math
 (0,r,0,r),\quad(0,0,h,r),\quad(h,0,0,2r).
```

The respective values of $`|\delta|/n`$ are
$`t(2\alpha/3+B/2),\ 2\alpha t/3+A/2,\ (1-2t)/3`$ using
the parent inputs. Denote the variances in these units by $`v,v_c`$.
The interval calculation encloses both $`L,H`$ in

```math
 \frac{w\sqrt v+[-1,1]\sqrt h(|\delta|/n+r/2)}{\sqrt{v_c}},
 \qquad z=\frac{\sqrt h}{\sqrt{v_c}}
   \begin{cases}r/2 & l=1,\\ 1-r & l=2n-2.\end{cases}
```

Using the whole enclosing interval only strengthens (4).
At both endpoints $`y`$ check positivity and the lower bound using
$`e^{-u}\ge(1-u/1024)^{1024}`$ for
$`u=(y^2+z^2)/2\le1024`$. A failed test bisects one input interval,
choosing the largest of the widths weighted by $`1,2,12`$.
The subdivision takes 199 visits and accepts 88 nonempty final cells
at maximum depth 12. Outward rounding and the other interval checks
are described in [the frequency estimates](FREQUENCIES.md).
[check_constants.py](check_constants.py) verifies the scalar margins
used above by rational arithmetic.

# Parity unimodality for signed involutions

[Source and verification](VERIFICATION.md) · [Finite check](check_range.py) ·
[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1684)

## The result

A signed permutation has a window $`w=(w_1,\ldots,w_n)`$ of integers
whose absolute values permute $`1,\ldots,n`$. Extend by $`w(-i)=-w(i)`$.
Throughout, sum over $`w^2=1`$ including the identity. Put

```math
 \begin{aligned}
  L_D(w)&=\#\{i\lt j:w_i\gt w_j\}+\#\{i\lt j:w_i+w_j\lt 0\},
 \\ L_B(w)&=L_D(w)+\#\{i:w_i\lt 0\}.
 \end{aligned}
```

Write $`D_n(t),O_n(t)`$ for the sums of $`t^{L_D(w)}`$ on windows with
even, respectively odd, numbers of negative entries. Write $`B_n(t)`$
for the sum of $`t^{L_B(w)}`$ on all windows. A profile is the sequence
of coefficients in one parity of the exponent, with internal zeros
retained. Unimodality is weak throughout.

**Theorem.** For every $`n\ge4`$ both profiles of each of $`D_n,O_n`$
are unimodal. The odd profile of $`B_n`$ is unimodal too. The even
profile of $`B_n`$ is unimodal except at $`n=6`$.

This answers **(iv) and (v)** of [Dukes, Conjecture 4.1, p. 11](https://arxiv.org/pdf/math/0412222#page=11)
with the same pair statistic on the two sign sectors, and in
particular [Hart–Rowley, Conjecture 6.1(c), p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
Hart and Rowley already disproved (iii) by exhibiting the type B
exception. We show that it is the only one. The polynomial $`O_n`$
uses the extension of the type D formula to the odd-sign coset.
See the [source discussion](VERIFICATION.md) for the distinction
between the statistics and some earlier formulas for them.

The basic idea is that after removing the parity constraints, every
product in the recurrence has exactly the same center. Restoring one
constraint replaces fixed-point cosines by sines in a correction term.
The number of fixed points usually grows with the rank, making that
correction small. We need estimates only for differences near the
center. Induction handles everything else.

## 1. A common recurrence

Set $`\delta=0`$ for type B and $`\delta=1`$ for the two type D
polynomials. Let $`F_n`$ be any of them and $`F_n^*`$ the other sign
sector if $`\delta=1`$, or $`F_n`$ itself if $`\delta=0`$. Put
$`[j]=1+t^2+\cdots+t^{2j-2}`$. We use

```math
 F_n=F_{n-1}+t^{2n-1-\delta}F^*_{n-1}
       +t(1+t^{2n-2-2\delta})[n-1]F_{n-2},\qquad n\ge2.
 \tag{1}
```

The initial triples $`(B_n,D_n,O_n)`$ are $`(1,1,0)`$ at zero
and $`(1+t,1,1)`$ at one. Equation (1) agrees with
[Hart–Rowley, Corollary 4.1](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=13).

Here is a direct proof. Put $`\pi_i=|w_i|`$. In each pair $`i\lt j`$
with $`\pi_i\gt \pi_j`$ exactly one of the two tests defining $`L_D`$
holds. If $`\pi_i\lt \pi_j`$ both tests hold when $`w_j\lt 0`$ and neither
holds otherwise. The statistic is therefore

```math
 \mathrm{inv}(\pi)+
 \sum_{j:w_j\lt 0}\bigl(2\#\{i\lt j:\pi_i\lt \pi_j\}+1-\delta\bigr).
```

The permutation $`\pi`$ is an involution, with equal signs at the two
ends of each transposition. A final fixed point adds 0 or
$`2n-1-\delta`$. For a transposition $`(r,n)`$, delete its positions
and relabel in increasing order. No smaller-predecessor count for a
surviving position changes. The pair contributed $`2(n-r)-1`$ ordinary
inversions. If both entries were negative there is an additional
$`4(r-1)+2(1-\delta)`$. Summing over $`1\le r\lt n`$ gives the last term
of (1). Only a negative fixed point toggles the sign sector.

## 2. The induction leaves a short interval

Put $`N=n(n-\delta)`$ and $`h_n=N/2`$. Extend
$`c_i=[t^i]F_n`$ by zero to all integers. Call the profiles
**centered** if the signs of their differences satisfy

```math
 c_i-c_{i-2}\ge0\quad (i-1\lt h_n),\qquad
 c_i-c_{i-2}\le0\quad (i-1\gt h_n).
 \tag{2}
```

When $`i-1=h_n`$ either sign works. In each parity there is at most
one such comparison, so (2) implies unimodality.

The exact [finite calculation](VERIFICATION.md) verifies the theorem
for $`4\le n\le511`$ and (2) at $`n=510,511`$ for all three polynomials.
Assume (2) at both preceding ranks. Each copy of a smaller polynomial
on the right of (1) has its shifted center at distance less than
$`2n`$ from $`h_n`$. Indeed the singleton shifts have offsets
$`\pm(2n-1-\delta)/2`$. The transposition shifts range from 1 to
$`4n-5-2\delta`$ and $`h_n-h_{n-2}=2n-2-\delta`$.
Thus all summands give the required weak sign when
$`|i-1-h_n|\gt 2n`$. It remains to establish the strict signs in

```math
 n\ge512,\qquad x=i-1-h_n,\qquad 1/2\le |x|\le 2n.
 \tag{3}
```

The half-unit lower bound covers every nonzero offset.

## 3. Fourier expression for the differences

Expand (1) by tilings of $`1,\ldots,n`$. A singleton at $`k`$
accounts for the choice of a fixed-point sign at rank $`k`$. A domino
ending at $`k`$ accounts for a transposition at rank $`k`$. If the tiling
has $`f`$ singletons and $`m=(n-f)/2`$ dominoes, its unrestricted weight is

```math
 w(T)=2^f\prod_{k\ \mathrm{domino\ end}} 2(k-1).
```

Write $`b`$ for the number of negative singletons. The parity of the
statistic is that of $`m+(1-\delta)b`$. Fix the desired length parity
$`p=i\bmod 2`$ and make the following selection.

* For type D keep the tilings with $`m\equiv p\pmod 2`$. Require
  $`b\equiv a_T\pmod 2`$, with $`a_T=0`$ for $`D_n`$ and $`a_T=1`$ for $`O_n`$.
* For type B keep every tiling and require $`b\equiv a_T=p-m\pmod 2`$.

Let $`W`$ be the sum of unrestricted weights over the kept tilings.
Use $`\mathbb E`$ for their average with weights $`w(T)/W`$.
Write $`\mathrm{i}=\sqrt{-1}`$. At $`t=e^{\mathrm{i}\theta}`$ the normalized
centered domino factors in (1) are

```math
 H_k(\theta)=
 \begin{cases}
 \dfrac{\sin((2k-2)\theta)}{(2k-2)\sin\theta}&(\delta=0),
 \\ \dfrac{\cos((k-2)\theta)\sin((k-1)\theta)}{(k-1)\sin\theta}&(\delta=1).
 \end{cases}
```

Use continuous values at zero. Set $`d_k=(2k-1-\delta)/2`$ and

```math
 P_T=\prod_{\mathrm{dominoes}} H_k(\theta)\prod_{\mathrm{singletons}}\cos(d_k\theta),
 \qquad
 Q_T=\prod_{\mathrm{dominoes}} H_k(\theta)
             \prod_{\mathrm{singletons}}(-\mathrm{i}\sin(d_k\theta)).
```

For each tile, $`k`$ denotes its right endpoint. Every product has center
$`h_n`$, since the centers of the singleton and domino are precisely
$`h_k-h_{k-1}`$ and $`h_k-h_{k-2}`$. Selecting $`b`$ modulo two by adding
or subtracting the signed product gives the part of $`F_n`$ of parity
$`p`$ on the unit circle as

```math
 \frac{W}{2} e^{\mathrm{i} h_n\theta}\mathbb E\bigl(P_T+(-1)^{a_T}Q_T\bigr).
```

This identity includes tilings with no singletons. Their two terms
either cancel or add.

In extracting $`c_i-c_{i-2}`$ use the difference of the two Fourier
kernels. It is $`-2\mathrm{i}\sin\theta`$ times the kernel at $`i-1`$.
The integrand is periodic with period $`\pi`$ by the parity selection.
Combining conjugate values gives

```math
 -\frac{\pi}{2W}(c_i-c_{i-2})
 =
 \int_0^{\pi/2}\sin\theta\left(
   \sin(x\theta)\mathbb E P_T
   -\mathrm{Im}\left(e^{-\mathrm{i}x\theta}\mathbb E((-1)^{a_T}Q_T)\right)
 \right)\,d\theta.
 \tag{4}
```

We show that the integral has the sign of $`x`$.

## 4. The main term

Set $`\phi=3/(2n)`$. For $`0\le\theta\le\phi`$ every factor in $`P_T`$
is nonnegative, since the cosine arguments are at most $`3/2`$
and the numerator sine arguments at most 3. Also $`|x|\theta\le3`$
in (3), so the first term in (4) has the required sign throughout
this interval.

On $`0\le\theta\le n^{-3/2}`$ we have $`P_T\ge1/2`$.
Indeed, it is the characteristic function of the sum of independent
centered tile variables. A singleton has variance $`d_k^2\le n^2`$.
The domino variances in the two cases are

```math
 \frac{(2k-2)^2-1}{3},\qquad
 (k-2)^2+\frac{(k-1)^2-1}{3}.
```

These follow from the uniform progression of step 2 and, in the
second case, an independent random sign times $`k-2`$. Each variance
is at most $`2n^2`$. Thus the total variance is at most $`n^3`$ and
$`\cos y\ge1-y^2/2`$ gives the claim.
Using $`\sin y\ge y/2`$ on $`[0,1]`$ and (3), the magnitude of the main
integral on $`[0,\phi]`$ is at least

```math
 \int_0^{n^{-3/2}}\frac{|x|\theta^2}{8}\,d\theta
 =\frac{|x|}{24n^{9/2}}\ge\frac1{48n^{9/2}}.
 \tag{5}
```

## 5. How many singleton factors are there?

Put $`\mu=\sqrt{2n}\ge32`$. Before selecting the parity of $`b`$, the
mass at an allowed $`f`$ is

```math
 w_f=\frac{n!2^f}{f!\,m!},\qquad m=(n-f)/2.
```

This counts ordinary matchings with one of two signs for each singleton
and for each pair. Allowed values have the parity of $`n`$ in type B
and satisfy $`f\equiv n-2p\pmod4`$ in type D. Thus at least one whole
residue class modulo four up to $`n`$ is available.

Let $`f_0=0`$ or 1 according to the parity of $`n`$. Taking successive
ratios in the unrestricted formula gives, for a common constant $`K`$,

```math
 w_f=K\frac{\mu^f}{f!}R_f,\qquad
 R_f=\prod_{j=f_0,f_0+2,\ldots,f-2}(1-j/n).
```

We claim $`W\ge K e^\mu/20`$. First, for $`f\le3\mu/2`$,

```math
 -\log R_f\le\sum_j\frac{j}{n-j}
 \le\frac{f^2}{4(n-f)}
 \le\frac{9}{8(1-3\mu/(2n))}\lt \frac54.
```

Here $`\sum j\le f^2/4`$, and $`3\mu/(2n)\le3/32`$. Hence $`R_f\gt 1/4`$.
Second, in any one residue class $`a`$ modulo four, expanding the
exponentials at the fourth roots of unity gives

```math
 \sum_{f\ge0,\ f\equiv a\ (4)}\frac{\mu^f}{f!}
 \ge \frac{e^\mu-e^{-\mu}-2}{4}\gt \frac{249}{1000}e^\mu.
```

For $`f\gt 3\mu/2`$ the sum over all residues is at most
$`(2/3)^{3\mu/2}e^{3\mu/2}\lt e^\mu/22`$, by weighting each term with
$`(3/2)^f`$. We used $`\log(3/2)\gt 2/5`$ and $`e^{16/5}\gt 22`$.
Since $`3\mu/2\lt n`$ and $`(249/1000-1/22)/4\gt 1/20`$, the claim follows.

Using $`R_f\le1`$ for the upper bounds now gives

```math
 \mathbb E u^f\le 20 e^{-\mu(1-u)}\quad(u\ge0),\qquad
 \Pr(f\gt n/5)\le 20 e^{2\mu}3^{-n/5}.
 \tag{6}
```

For the second inequality take $`u=3`$. We take $`0^0=1`$.

## 6. Bounding the other terms

The errors consist of the term with $`Q_T`$ on $`[0,\phi]`$ and both
terms beyond $`\phi`$. All tile factors have modulus at most 1. We
bound the errors after multiplying by $`n^{9/2}`$, the scale in (5).

**Many singletons.** For the error coming from tilings with $`f\gt n/5`$,
use (6) and $`\int_0^{\pi/2}\sin\theta\,d\theta=1`$. This costs at most

```math
 E_1=40n^{9/2}e^{2\mu}3^{-n/5}.
```

From here through the end of this section restrict the error estimates
to $`f\le n/5`$, so $`m\ge 2n/5`$.

**Small angles.** For $`0\le\theta\le\phi`$ we have

```math
 0\le H_k(\theta)\le \exp\bigl(-2(k-2)^2\theta^2/3\bigr).
```

To see this, use $`\cos y\le e^{-y^2/2}`$ for $`0\le y\lt \pi/2`$
and, for $`L\ge1,\ 0\lt L\theta\lt \pi`$,

```math
 \frac{\sin(L\theta)}{L\sin\theta}\le
 e^{-(L^2-1)\theta^2/6}.
```

The latter follows by integrating
$`\cot y-1/y\le-y/3`$ from $`\theta`$ to $`L\theta`$. Indeed
$`(1-y^2/3)\sin y-y\cos y`$ vanishes at zero and has derivative
$`y(\sin y-y\cos y)/3\ge0`$ up to $`\pi`$. The cosine inequality follows
by integrating $`\tan y\ge y`$. Apply these inequalities to the two
formulas for $`H_k`$. In each case the exponent bound follows from
the variance in Section 4 being at least $`4(k-2)^2/3`$.

The $`j`$th domino from the left ends at $`k\ge2j`$. Hence the product
of domino factors is bounded above by $`e^{-n^3\theta^2/18}`$, because

```math
 \frac23\sum_{\mathrm{dominoes}}(k-2)^2
 \ge \frac89(m-1)^3
 \ge \frac89(2/5-1/n)^3 n^3 \gt  n^3/18.
```

Write $`u=n\theta`$. For $`0\le u\le1`$ each singleton sine is bounded in
absolute value by $`u`$. Thus by (6),

```math
 \mathbb E\bigl(\mathbf{1}_{\{f\le n/5\}} |Q_T|\bigr)
 \le 20 e^{-\mu+\mu u-nu^2/18}\le 20 e^{9-\mu}.
```

The last inequality completes the square using $`\mu^2=2n`$.
For $`1\le u\le3/2`$ discard the singleton factors and use
$`e^{-n/18}`$. Integrating with $`\sin\theta\le\theta`$ gives respective
costs bounded by

```math
 E_2=10n^{5/2}e^{9-\mu},\qquad E_3=n^{5/2}e^{-n/18}.
```

**Large angles.** For $`\phi\le\theta\le\pi/2`$ at least $`3n/20`$
dominoes end at $`k\ge n/2`$. Indeed the positions strictly above
$`n/2`$ number at least $`n/2`$, and at most $`n/5`$ are singletons.
For each of these dominoes

```math
 |H_k(\theta)|\le M(\theta)=\frac{1+1/\sin\theta}{n-2}
 \le\frac{17}{25}.
```

For type D use the identity

```math
 H_k=\frac{1+\sin((2k-3)\theta)/\sin\theta}{2k-2}.
```

The final bound follows from $`\sin\phi\ge99\phi/100`$. Retain three
of these factors in the integral and bound the others by $`17/25`$.
Since

```math
 \int_\phi^{\pi/2}\sin\theta\,M(\theta)^3\,d\theta
 \le\frac8{(n-2)^3}\cot\phi\le\frac6{n^2},
```

the two terms together cost at most

```math
 E_4=12n^{5/2}(17/25)^{3n/20-3}.
```

## 7. Comparison and conclusion

Each $`E_j`$ decreases for $`n\ge512`$. The four logarithmic derivatives
in order are

```math
 \frac9{2n}+\frac2\mu-\frac{\log3}{5},\quad
 \frac5{2n}-\frac1\mu,\quad
 \frac5{2n}-\frac1{18},\quad
 \frac5{2n}+\frac3{20}\log(17/25).
```

All are negative, using $`\mu^2=2n`$, $`\log3\gt 1`$ and
$`\log(17/25)\le -8/25`$. At $`n=512`$ we have

```math
 E_1\lt 10^{-6},\qquad E_2\lt 8\cdot10^{-3},\qquad
 E_3\lt 10^{-5},\qquad E_4\lt 10^{-4}.
```

For example use $`27/10\lt e\lt 11/4`$ and $`\sqrt{512}\lt 23`$, rounding the
exponents $`n/5,n/18,3n/20-3`$ down to $`102,28,73`$ in the denominators.
The [rational checks](check_bounds.py) include these substitutions.

The normalized error is below $`1/100`$, whereas (5) gives at least
$`1/48`$. This proves the asserted sign of (4) and the strict comparisons
in (3). The induction in Section 2 now proves (2) at every rank from
512 on. Together with the checked finite range this proves the theorem.

In fact (2) holds for both type D sectors from rank 14 on and for type B
from rank 20 on, by the same finite check. The small ranks distinguish
unimodality from having a mode at a nearest point to $`h_n`$.

# Unimodality of the generalized $`q`$-Bessel polynomials

**Theorem.** For every $`k\ge 2`$ and every vector of nonnegative integers
$`(n_k,\ldots,n_1)`$, the coefficients in $`q`$ of Kurşungöz's polynomial
$`b(n_k,\ldots,n_1)`$ form a unimodal sequence. In particular this holds
for every multiplicity vector separately, without a lower bound on the
weight or an upper bound on $`k`$.

This is [Conjecture 4 of Kağan Kurşungöz, *An Alternative Generating
Function for k-Regular Partitions*, v1, pp. 8–9](https://arxiv.org/pdf/2502.17117v1#page=9).
It is also the conjecture on [p. 24 of the journal version,
following Theorem 1.3](https://pjm.ppu.edu/sites/default/files/papers/PJM_15%28Special%20Issue%20III%29_2026_17_to_24.pdf#page=8).
The $`k`$-tuple is the same in both versions. We use weak unimodality,
allowing ties and a mode at either endpoint.

We give a computer-assisted proof. Its three supporting notes cover
[the moments](MOMENTS.md), [the Fourier error certificates](INTERVALS.md)
and [small excess](SMALL.md). The [verification guide](VERIFICATION.md)
gives the commands, provenance and review status.

The main difficulty is that different summands in the recurrence can
have different modes. We prove concavity of the sum in a central window
and the correct first-difference signs for **every branch** at its two
edges. Unimodality of the branches then controls both tails. The error
estimate used to find this window is inductive as well. Keeping the
variance of boxes already extracted makes the estimate apply all the
way down to one remaining cycle.

## 1. The polynomial and the induction

Let $`A`$ be the multiset with $`n_i`$ copies of $`i`$. Write

```math
N=\sum_{a\in A}a,\qquad m=|A|,\qquad p=N-m,\qquad
[j]=1+q+\cdots+q^{j-1}.
```

We call $`p`$ the excess. Unless indicated otherwise, sums over cycles
count occurrences. Write $`A-a`$ for deletion of one occurrence of $`a`$.
In Theorem 3 of the source the branch for $`a`$ has shift
$`\sum_{b\in A}(b-a)_+`$ and box factors $`[N-h]`$ for $`1\le h\lt a`$.
Put

```math
D_0(A)=\sum_{a\in A}\binom{a-1}{2}
       +\sum_{\{a,b\}\subset A}(\max(a,b)-1)\min(a,b),
```

where the second sum ranges over pairs of distinct indices. The change
in $`D_0`$ on deletion is the shift plus the degree of these boxes. Indeed
after the within-cycle contribution, each other cycle $`b`$ contributes
$`(a-1)b+(b-a)_+`$. Thus the reversal $`C_A=q^{D_0(A)}b(q^{-1})`$ satisfies

```math
 C_{\varnothing}=1,\qquad
 C_A=\sum_{a\ {\rm distinct\ in}\ A} C_{A-a}\prod_{h=1}^{a-1}[N-h].
\tag{1}
```

The constant term of $`C_A`$ is positive. The constant term of $`b`$
is also positive by repeatedly deleting a longest cycle. Reversal
preserves unimodality. For example, $`A=\{1,2\}`$ gives
$`C_A=1+[2]=2+q`$ and $`b(1,1)=1+2q`$.

There is an equivalent statement about permutations. Start each cycle
at its minimum, order cycles by increasing minima and erase parentheses.
Then $`C_A`$ counts inversions of the resulting word for the conjugacy
class with cycle lengths $`A`$. Indeed, after the initial $`1`$ of a cycle
of length $`a`$, its next entry can have any rank in the remaining set.
Its number of inversions with later entries ranges from zero to one
less than the size of that set. This gives exactly (1). In particular

```math
 C_A(1)=\frac{N!}{\prod_i i^{n_i}n_i!}.
```

**Consequence for involutions.** A class with $`r`$ transpositions and
$`s`$ fixed points in $`S_{2r+s}`$ has ordinary Coxeter length polynomial

```math
 L_{2r+s,r}(t)=t^r C_{2^r 1^s}(t^2).
```

Here the subscript on $`C`$ denotes a multiset with multiplicities.
This identification is [Schubr, edition 2, (1.4)](https://doi.org/10.5281/zenodo.25030971).
Indeed [Hart and Rowley, Theorem 1.1](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=3)
give the sum of the term with one fewer fixed point and the term with
one fewer transposition times $`t[2r+s-1]_{t^2}`$, omitting impossible
terms. After dividing by $`t^r`$ this is exactly (1), including the
initial cases of the identity and a single transposition in $`S_2`$.
Consequently the length profile **within the appropriate parity**
is unimodal, allowing initial zeros. This gives the type A part of
[their Conjecture 6.2(i)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
We make no assertion here about type B or the aggregate in part (ii).

### The induction criterion

Normalize $`C_A`$ by $`C_A(1)`$ and let $`X_A`$ have the resulting distribution,
with probabilities $`P(k)`$ extended by zero. By the formula for $`C_A(1)`$ the first
deletion chooses a length $`a`$ with probability $`a n_a/N`$, or an
individual cycle with probability $`a/N`$ after uniform labelling. Its conditional distribution
is the normalized product in (1), called branch $`a`$. Inductively on $`N`$
each branch is unimodal. Multiplication by a box $`[j]`$ preserves
unimodality since the new first differences are $`c_t-c_{t-j}`$ for the
old coefficients. These differences are nonnegative to the left of a
mode, nonincreasing while the two arguments straddle it, and
nonpositive once both arguments are to its right.

Write $`\mu=\mathbb E X_A`$, $`V=\mathop{\mathrm{Var}}X_A`$, $`\sigma=\sqrt V`$,
$`K=\mathbb E(X_A-\mu)^3/6`$. For positive variance we will use a number
$`0\lt w\lt 1`$. It suffices to verify the following signs.

* $`P(k+1)-2P(k)+P(k-1)\lt 0`$ at integers $`|k-\mu|\le w\sigma`$.
* For each branch, its first difference at index $`j`$, the coefficient
  at $`j`$ minus that at $`j-1`$, is positive at
  $`j=\lceil\mu-w\sigma\rceil`$ and negative at
  $`j=1+\lfloor\mu+w\sigma\rfloor`$.

Indeed the first differences of the mixture decrease between those two
indices. Further out, every branch has the desired weak signs by
unimodality. This proves the induction step.

### Coverage

The following is the entire division into cases. The interval certificates
also need auxiliary comparisons below their stated sign ranges.

| Excess $`p`$ | Direct arguments and exact integer checks | Central signs |
| --- | --- | --- |
| $`0,1,2`$ | elementary for all $`N`$ | |
| $`3\le p\le11`$ | rational functions for at least 96 fixed points and integer checks below 96 | |
| $`12,13`$ | integer checks for $`N\lt 3p`$ | certificate F for $`N\ge3p`$ |
| $`14\le p\le19`$ | integer checks for $`N\lt 2p`$ | F for $`N\ge2p`$ |
| $`20\le p\le31`$ | | F for all $`N`$ |
| $`p\ge32`$ | | certificate U for all $`N`$ |

[Small excess](SMALL.md) proves every entry in the middle column.
The rest of this proof establishes the right column. Each sign test
there has $`N\ge21`$.

## 2. Branch notation and Fourier inversion

Write $`\psi_A(\theta)=\mathbb E e^{i\theta(X_A-\mu)}`$.
For branch $`a`$ use $`d=a-1`$, $`y=a/N`$, $`u=1-y`$ and subscript $`c`$ for
the child $`A-a`$. Let

```math
 \delta=\frac{\mu_{\rm branch}-\mu}{N}
       =\frac1{2N}\sum_{b\in A}\frac{b(a-b)}{a+b},
\qquad
 L=\frac{1}{12N^2}\sum_{h=1}^{d}((N-h)^2-1),
```
```math
 v=\frac V{N^2},\qquad
 D=\frac{V-V_c}{N^2}-L,\qquad B=\frac{K-K_c}{N^3},\qquad
 v_a=v-D=\frac{V_c}{N^2}+L .
```

For the mean identity, each unordered pair $`a,b`$ contributes $`(a-1)b/2`$
to the mean conditional on their order if $`a`$ precedes $`b`$, or
$`(b-1)a/2`$ in the reverse order. The first case has probability
$`a/(a+b)`$, as seen by running independent exponential clocks of rates
given by the lengths. Conditioning on the first deletion leaves the
relative-order law of the remaining cycles unchanged. This proves the
formula, including $`\sum_a(a/N)\delta=0`$. In the sign ranges
$`N|\delta|\le N/2-1`$ since $`|a-b|/(a+b)\le1-2/N`$ for different indices.

The [moment bounds](MOMENTS.md) used here are

```math
 \frac{p-1}{36}\le v\le\frac p6,\qquad
 0\le\frac K{N^3}\le\frac1{20}\left(v-\frac{p-1}{36}\right),
\qquad
 -.04\le D\le\frac1{12},\qquad 0\le B\le .00878.
\tag{2}
```

Take $`\phi(t)=e^{-t^2/2}/\sqrt{2\pi}`$. Fourier inversion for centered
second differences uses the multiplier $`-4\sin^2(\theta/2)`$ and location
$`k-\mu`$. For first differences the multiplier is $`-2i\sin(\theta/2)`$
and the location is the midpoint $`j-1/2`$ minus the branch mean.
Use $`j=1,2`$ from now on for the **order** of the difference. For a
distribution with standard deviation $`S`$, scale the difference by
$`S^{j+1}`$ and compare it to $`\phi^{(j)}`$ at the location divided by $`S`$.
The latter Fourier integral uses $`(-i\theta)^j e^{-S^2\theta^2/2}`$
over the whole real line. Absolute integral bounds use positive
frequencies and divisor $`\pi`$ by symmetry.

We split at $`T/N`$ with $`T=5.5`$. At low frequencies the multiplier
has modulus at most $`\theta^j`$. On the comparison Gaussian we may
replace the multiplier by $`(-i\theta)^j`$ at scaled cost at most
$`.0266/S^2`$ for $`j=1`$, $`.1/S^2`$ for $`j=2`$. Indeed the pointwise
errors are at most $`\theta^3/24,\theta^4/12`$, respectively.
With $`r=S/N`$ and $`z=Tr`$, the scaled omitted Gaussian tail is at most

```math
 \frac{e^{-z^2/2}}{\pi}
 \begin{cases}1&j=1,\\z+1/z&j=2.\end{cases}
\tag{3}
```

This follows by integration by parts. Sections 3 and 4 bound the
remaining error.

## 3. High frequencies

Conditional on the full order of deletions we sum $`p`$ independent
uniforms. For a uniform on $`0,\ldots,l-1`$ write

```math
 H_l(\theta)=\frac{\sin(l\theta/2)}{l\sin(\theta/2)}
```

for its centered characteristic function. If $`0\le l\theta\lt 2\pi`$,
then $`0\lt H_l\le\exp(-(l^2-1)\theta^2/24)`$, by the log-sinc expansion
given below, with values at zero interpreted by continuity.

### 3.1. A Laplace bound for the variance of the boxes

Write $`Y`$ for the sum of the box variances given the order. For
$`0\le tN\le T`$ we claim

```math
 \mathbb E e^{-t^2Y/2}\le
 \exp\!\left(-\frac{t^2(p-1)N^2}{72}\right).
\tag{4}
```

The empty case is immediate. Induct on $`N`$, keeping $`t`$ fixed.
After the first deletion the change in the comparison variance has

```math
\begin{aligned}
36N^2 L+(p-d-1)(N-a)^2-(p-1)N^2
 &= (2N-a)(ma-N)
 \\ &\quad +2a(N-a)+(a-2)(a-3)/2.
\end{aligned}
```

The sum $`2a(N-a)+(a-2)(a-3)/2`$ is nonnegative for integer lengths. Put $`b=ma/N`$ and
$`x=(tN)^2/36\le121/144`$. Since the law of the first cycle has
$`\mathbb E(1/b)=1`$, it suffices to show

```math
 e^{x(1-b)(1-b/(2m))}
 \le 1+x\left(1-\frac1{2m}\right)(1/b-1).
\tag{5}
```

For $`m=1`$ or $`b=1`$ this is equality. For $`m\ge2`$ consider
$`R(b)=(1-(1+b)/(2m))/(b(1-b/(2m))^2)`$.
It decreases on $`0\lt b\le m`$. Indeed the sign of its logarithmic
derivative is the sign of
$`-(2m-1)(2m-b)+2b(2m-1-b)`$, an increasing quadratic
on this interval with value $`-m`$ at the right endpoint.
For $`b\lt 1`$ use $`e^z\le1+z+z^2`$ for $`0\le z\le1`$ in (5).
This needs $`x\le R(b)`$, and $`R(1)\ge8/9`$.
For $`b\gt 1`$ and $`m=2,3`$, the bound $`e^{-z}\le1-z+z^2/2`$ for
$`z\ge0`$ needs $`x/2\le R(b)`$, and $`R(m)\ge4/9`$.
For $`b\gt 1`$ and $`m\ge4`$, use $`e^{-z}\le1/(1+z)`$. The required bound is

```math
 x\le \frac{1-(1+b)/(2m)}{(1-1/(2m))(1-b/(2m))},
```

whose right side is at least $`(1-1/m)/(1-1/(2m))\ge6/7`$.
This proves (4). With the first branch prescribed its right side
may be multiplied by $`e^{121/144}\lt 2.32`$ by the same calculation
before averaging.

For $`T\le N\theta\le8.5`$ each box satisfies

```math
 |H_l(\theta)|\le e^{-(l^2-1)T^2/(24N^2)}.
```

Before the first zero this follows as above. Beyond it, use
$`|\sin z|/z\le\min(z-\pi,1)/z\le1/(\pi+1)`$ for $`z\ge\pi`$ and
$`\sin(\theta/2)/(\theta/2)\ge1-(17/80)^2/6`$ since $`N\ge20`$.
Their ratio is less than $`e^{-T^2/24}`$. Thus (4) at $`t=T/N`$
bounds the modulus on this whole band by
$`M_j=.657^{p-1}`$ for the parent ($`j=2`$), and by
$`M_j=2.32\cdot .657^{p-1}`$ for a branch ($`j=1`$).

### 3.2. The remaining frequencies

Under a **uniform** random order of labelled cycles the average product
of the box lengths is

```math
 E=\frac{N!}{m!\prod_{a\in A}a}.
```

This follows by expanding (1) at one, or by telescoping the conditional
probabilities. The actual order law weights uniform orders by their box
product divided by $`E`$. With a prescribed first cycle $`a`$ the analogous
average, still including all boxes, is $`E_a=(am/N)E`$. In the product
of the $`H_l`$, the denominators $`l`$ cancel the weight. Consequently the
modulus is at most $`C_j/(N\sin(\theta/2))^p`$, with

```math
 C_2=\frac{N^p}E
     =\frac{\prod_{a\in A}a}{\prod_{h=0}^{p-1}(1-h/N)},\qquad
 C_1=\frac{C_2}{a(1-p/N)}.
```

We can also use $`C_2\le e^p`$, $`C_1\le e^{p+1}`$. Indeed
$`\prod a\le(N/m)^m`$ and
$`\log(N!/m!)\ge\int_m^N\log t\,dt`$ give $`E\ge(N/e)^p`$.
For $`E_a`$ apply the same calculation with $`N-1,m-1`$ since
the remaining lengths sum to at most $`N-1`$. When $`m=1`$
use $`(N-1)!\ge((N-1)/e)^{N-1}`$. Now
$`(N/(N-1))^p\le e`$.

For any $`T\le h\le8.5`$ the scaled actual tail is therefore at most

```math
 r^{j+1}\left(
 \frac{M_j(h^{j+1}-T^{j+1})}{(j+1)\pi}
 +\frac{C_j(2/(.978h))^p h^{j+1}}{\pi(p-j-1)}
 +\frac{C_j\pi^j}{(j+1)\,.34^p N^{p-j-1}}
 \right).
\tag{6}
```

Use the band bound up to $`h/N`$. Then
$`\sin(\theta/2)\ge .978\theta/2`$ until $`\theta=.7`$,
where we extend the power integral to infinity for an upper bound.
Above $`.7`$ use $`\sin(\theta/2)\ge .34`$. All applications have
$`p\ge12`$ and $`8.5/N\lt .7`$.

## 4. The low-frequency comparison

Set $`G_A(\theta)=\exp(-V\theta^2/2-iK\theta^3)`$.
For $`j=1,2`$ let $`\lambda=(j+5)/2`$ and introduce an auxiliary variance
$`b\ge (p_0-p)_+N^2/12`$. The key bound is

```math
 \frac1\pi\int_0^{T/N}\theta^j e^{-b\theta^2/2}
             |\psi_A(\theta)-G_A(\theta)|\,d\theta
 \le\frac{\gamma_j p N^4}{(N^2 W)^\lambda},
\qquad
 W=.4v+.6p/36+.78b/N^2.
\tag{7}
```

Use zero on both sides for $`p=0`$, including the empty state. We
prove (7) twice with the same argument and different local certificates.

| Certificate | Profiles in (7) | $`p_0`$ | $`\gamma_1`$ | $`\gamma_2`$ |
| --- | --- | --- | --- | --- |
| U | all | 32 | .001 | .0023 |
| F | $`p\le31`$ | 12 | .00057 | .00130 |

These ranges are closed under deletion. Crucially, we only use (7)
with $`b=0`$ when $`p\ge p_0`$.

### 4.1. Single-step expansion

Put $`x=N\theta`$, $`Q=v+b/N^2`$, $`J=W/Q`$.
Let $`H`$ denote the product of the new centered box factors. Write

```math
 H=\exp(-Lx^2/2-R),\qquad
 0\le R\le h_4 x^4\sum_{k\ge0}\frac2{k+2}\left(\frac{x^2}{39.4}\right)^k,
\qquad
 h_4=\frac{d}{14400}(1+u+u^2+u^3+u^4).
\tag{8}
```

Indeed Euler's sine product gives
$`-\log(\sin z/z)=\sum_{k\ge1}\zeta(2k)(z/\pi)^{2k}/k`$ for
$`|z|\lt \pi`$, by taking logs and expanding. The quadratic contribution
per length $`l`$ is $`(l^2-1)\theta^2/24`$ and the fourth-order one
is $`(l^4-1)\theta^4/2880`$. For higher powers use decreasing
$`\zeta(2k)`$, $`l\le N`$ and $`4\pi^2\gt 39.4`$, dropping the subtracted
terms after the quadratic. To bound the sum of $`(l/N)^4`$ use
convexity. The $`d`$ interior equally spaced points of $`[u,1]`$
are the expectations of the order statistics of $`d`$ independent
uniforms there. Their average fourth power is at most the interval
average $`(1+u+\cdots+u^4)/5`$. This proves (8) also for $`d=0`$.

Induct in (7) and replace $`\psi_c`$ by $`G_c`$ in each branch.
Since $`H\le e^{-Lx^2/2}`$, the child can use auxiliary variance
$`b+N^2L`$. It is admissible because each new length is at least
$`N-a+1`$, giving $`N^2 L\ge d(N-a)^2/12`$. The child integration
interval contains the parent interval. In units of $`N^2`$ the child
denominator before taking the power is

```math
 W-X=.4(v-D)+.38L+.6(p-d)u^2/36+.78b/N^2,
```
```math
 X=.4D+.6J_0+.22L,\qquad
 J_0=\frac{p-(p-d)u^2}{36}-L.
```

After the replacement, the ratio of the branch approximation to
$`G_A`$ is

```math
 F(x)e^{-R},\qquad
 F(x)=\exp(i\delta x+D x^2/2+iB x^3)=\sum_{n\ge0} c_n(ix)^n.
```

The average over branches of the terms through degree three is one.
Indeed each child approximation agrees with its characteristic function
through that degree, so the averaged approximation agrees with
$`G_A`$ through the same degree. This cancellation is why a cubic phase
is retained. The real coefficients satisfy $`c_0=1`$ and

```math
 n c_n=\delta c_{n-1}-D c_{n-2}-3B c_{n-3},
\tag{9}
```

with negative subscripts interpreted as zero.

### 4.2. Explicit residual cost

For $`z\gt 0`$ put

```math
 w_n(z)=\min(T^2,(j+n+1)z),\qquad
 M_k(z)=\prod_{i=0}^{k-1} w_{4+2i}(z),\qquad
 U_j(z)=1+\sum_{k=1}^7 \frac{2 e_k M_k(z)}{(k+2)39.4^k},
```

where $`e_7=4.4`$ and all earlier $`e_k=1`$. Define

```math
\begin{aligned}
 A_j(z)&=\sum_{k=0}^{9} f_k M_k(z)
   \sqrt{c_{4+2k}^2+w_{4+2k}(z)c_{5+2k}^2},
 \\ \mathcal{E}_j&=g_j\left[
  J^\lambda A_j(1/Q)+h_4
     \left(\frac{W}{Q-D}\right)^\lambda U_j(1/(Q-D))\right],
\end{aligned}
\tag{10}
```

where $`f_8=f_9=2`$, the others are one, $`g_1=2.548`$ and $`g_2=5.985`$.
Here $`Q-D`$ is positive. For example, (2) and the auxiliary variance
give $`Q\ge(p_0-1)/36`$.

The integral of the residual after averaging is at most the average of
$`\mathcal{E}_j/(N^{j+1}W^\lambda)`$. To see this, first split it into the
tail of $`F`$ after degree three and the term $`F(e^{-R}-1)`$.
For $`0\le x\le T`$ the absolute series from degree 24 onward has sum at
most $`\rho`$ times that from degree 21 onward, by (9), with

```math
 \rho=(T/2+T^2/12+3\cdot .00878 T^3)/24,\qquad
 \sqrt2\,\rho/(1-\rho)\lt 1 .
```

Thus we can pair consecutive even and odd powers, whose complex
directions are perpendicular, and pay twice for each of the last
two pairs to cover this tail. Indeed, if $`S_n`$ is the sum of absolute terms from index $`n`$ on,
then $`S_{24}\le\rho S_{21}`$ implies
$`S_{24}\le\rho(S_{21}-S_{24})/(1-\rho)`$. The absolute sum of
terms 21 to 23 is at most $`\sqrt2`$ times the sum of the two
pair norms for 20–21 and 22–23. For the second term use
$`|F(1-e^{-R})|\le e^{D x^2/2}R`$ and (8). In (8) the terms starting
at $`k=7`$ are bounded by $`4.4`$ times that term, by a geometric series.

For either precision $`P=Q`$ or $`P=Q-D`$, the integral of
$`x^{j+4}e^{-Px^2/2}/\pi`$ up to $`T`$ is at most $`g_j/P^\lambda`$
by integration to infinity. Increasing the exponent from $`j+n`$ to
$`j+n+2`$ costs a factor at most $`w_n(1/P)`$ by integration by parts
and the cutoff. On each even-odd pair apply Cauchy–Schwarz to
average the square root. These are exactly the terms in (10).

### 4.3. The local inequality

In the same units, the induction cost of the child is
$`\gamma_j(p-d)u^4(1-X/W)^{-\lambda}`$, with zero used when $`p=d`$.
Consequently it suffices that

```math
 \mathbb E_a\left[p-(p-d)u^4(1-X/W)^{-\lambda}
                         -\mathcal{E}_j/\gamma_j\right]\ge0 .
\tag{11}
```

[The interval certificates](INTERVALS.md) prove (11) on the entire
domain for both rows of (7). U subtracts a term proportional to
$`\delta`$ with zero expectation and checks each branch separately.
F sums before making the comparison. This finishes the induction
for (7).

## 5. The sign tests

Let $`\mathcal{T}_j(V_*)`$ denote the sum of the multiplier error, (3) and
(6) with $`S^2=N^2 V_*`$ and the appropriate choice of $`C_j,h`$.
Put $`\kappa=K/N^3`$. The error in the scaled **second** difference
from the corresponding $`\phi''`$ is at most

```math
 E_2=\frac{\gamma_2 p v^{3/2}}{(.4v+.6p/36)^{7/2}}
       +2.547\,\frac{\kappa}{v^{3/2}}+\mathcal{T}_2(v).
\tag{12}
```

For the first term apply (7) at $`b=0`$. For the second remove the
cubic phase using $`|e^{iz}-1|\le |z|`$ for real $`z`$ and integrate
against the Gaussian. The factor is at most $`8/\pi`$ rounded up.

For a branch use (7) on the child with $`b=N^2 L`$, admissible by
Section 4.1 since $`p\ge p_0`$. If the child has excess zero,
the corresponding error is zero. Replacing the
boxes by their Gaussian costs the second term below by the same
calculation as in (10), now with precision $`v_a`$. Removing the
child phase costs the third term, since the integral of
$`x^4 e^{-x^2/2}/\pi`$ on the positive half-line is $`3/\sqrt{2\pi}`$.
The error in the scaled **first** difference from $`\phi'`$ is at most

```math
\begin{aligned}
 E_{1,a}={}&
 \frac{\gamma_1(p-d)u^4 v_a}{(.4v_a+.38L+.6(p-d)u^2/36)^3}
 + \frac{2.548\,h_4 U_1(1/v_a)}{v_a^2}
 \\ &+1.197\,\frac{\kappa-B}{v_a^{3/2}}+\mathcal{T}_1(v_a).
\end{aligned}
\tag{13}
```

Since $`\phi''(t)=(t^2-1)\phi(t)`$ and $`|\phi'(t)|=|t|\phi(t)`$,
the following inequalities suffice.

* $`E_2\lt (1-w^2)\phi(w)`$.
* For each branch let

```math
 l_a=\frac{w\sqrt v-|\delta|-1/(2N)}{\sqrt{v_a}},\qquad
 r_a=\frac{w\sqrt v+|\delta|+1/(2N)}{\sqrt{v_a}} .
```

Require $`l_a\gt 0`$ and
$`E_{1,a}\lt \min(l_a\phi(l_a),r_a\phi(r_a))`$.
Indeed the two midpoints from Section 1 are then on opposite sides
of each branch mean and their standardized distances are in
$`[l_a,r_a]`$. The function $`x\phi(x)`$ on the positive half-line
has no interior minimum.

For F, [the same interval calculation](INTERVALS.md) checks these
inequalities for the stated ranges. We finish with the uniform bounds
for U, taking $`p\ge32`$ and $`w=.7`$.

### 5.1. Uniform curvature and tails

Use $`h=8.5`$. We have $`v\ge31/36`$, $`v_a\ge(31-3)/36`$, and below
we show $`v_a\ge29/36`$. Both variances in normalized units are
at most $`p/6+.04`$. With the latter upper bound on $`r^2`$ in (6),
$`C_j\le e^{p+2-j}`$ and $`N\ge p+1`$, the bounds decrease from
$`p=32`$ onwards. Indeed, even replacing $`N`$ by 33 in the last term,
the three geometric ratios are bounded by $`.657`$,
$`2e/(.978\cdot8.5)`$ and $`e/(.34\cdot33)`$, all below $`.66`$, while $`r^{j+1}`$ in this
upper bound grows by a factor below $`1.05`$ per step. Using the
lower variance bounds in (3) and in the multiplier error gives

```math
 \mathcal{T}_1(v_a)\lt .0004,\qquad \mathcal{T}_2(v)\lt .002 .
```

For (12), $`R^{3/2}/(.4R+.6)^{7/2}`$ is maximal at $`R=9/8`$
where $`R=36v/p`$. By (2),

```math
 \frac{\kappa}{v^{3/2}}\le \frac{.116}{\sqrt{p-1}},
```

using $`\max_{t\ge1}(t-1)t^{-3/2}=2/\sqrt{27}`$.
Thus $`E_2\lt .094+.054+.002\lt .159\lt (1-w^2)\phi(w)`$.
The rational checks in $`\mathrm{constants}`$ of
[check_algebra.py](check_algebra.py) use the elementary bounds
$`3.14159\lt \pi\lt 3.14160`$ and bound exponentials at positive arguments
by partial sums and geometric tails.

### 5.2. Uniform branch slopes

Put $`q_0=1/p`$, $`f=d/p`$, $`k=1/N`$ and define

```math
 Z=(1-f)u^2,\qquad
 H=36L/p=f(1+u+u^2-\epsilon),\qquad
 \epsilon=(a/2+3)k^2,\qquad P=Z+H .
```

Here $`\epsilon\le .6q_0`$ and $`\epsilon\lt .02`$ since $`N\ge33`$.
The inequality $`N\ge p+1`$ gives $`f\ge 1-u-q_0u`$. Hence

```math
 P=u^2+f(1+u-\epsilon)
 \ge 1-q_0(u+u^2+.6(1-u))\ge1-2q_0.
```

In particular $`b_*=q_0/P\le1/30`$. Apply (2) to the child to get

```math
 v_a\ge\frac{pP-u^2}{36}\ge\frac{29}{36},
\quad
 t=\frac{36v_a}{pP}\ge1-b_*\ge29/30,\qquad \eta=Z/P\in[0,1].
```

The child cubic satisfies

```math
 \kappa-B\le\frac{u}{20}\left(v_a-\frac{pP-u^2}{36}\right).
```

The inequality also holds for the empty child. Furthermore
$`(1+u+\cdots+u^4)/5\le (1+u+u^2)/3`$, so
$`h_4\le p H/(2880\cdot 2.94)`$. Substituting in (13) gives

```math
\begin{aligned}
 E_{1,a}-\mathcal{T}_1(v_a)
 &\le \frac1{30}\left(
   \frac{1.296\,\eta t}{(.4t+.38+.22\eta)^3}
   +\frac{.46(1-\eta)}{t^2}\right)
   +.066\frac{t-29/30}{t^{3/2}}
 \\ &\le .059 .
\end{aligned}
\tag{14}
```

For the first inequality use $`u\le1`$, $`U_1(1/v_a)\le U_1(36/29)`$
and $`2.548\cdot1296\,U_1(36/29)/(2880\cdot2.94)\lt .46`$.
For the last term use $`1.197\cdot6/(20\sqrt{30})\lt .066`$.
The second inequality has a short rational certificate. Put
$`s=\sqrt t\ge .98`$ and $`\eta=b/(1+b)`$, $`b\ge0`$. Clear the
positive denominators of .059 minus the first line of (14).
On each of $`[.98,1.15],[1.15,1.3],[1.3,1.6],[1.6,2]`$
substitute $`s=(l+r a)/(1+a)`$ for the corresponding endpoints
$`l,r`$, clearing $`(1+a)^{10}`$. On the last ray substitute
$`s=2+a`$. All coefficients in $`a,b`$ are nonnegative.
Continuity includes the endpoints. See `first_inequality`
in [check_algebra.py](check_algebra.py), which also checks the
numerical margins using rational bounds.

Finally $`|\delta|+1/(2N)\le .5`$ and $`-.04\le D\le1/12`$
give $`l_a\gt .157`$ and $`r_a\lt 1.31`$, using $`v\ge31/36`$. Both
endpoint values of $`x\phi(x)`$ on $`[.157,1.31]`$ exceed .061.
This is greater than $`.059+.0004`$, proving the required branch signs.

We have now verified all the induction steps in the table. It follows
that every $`C_A`$, and hence every source polynomial, is unimodal.

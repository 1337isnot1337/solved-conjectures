# Density one at every positive cutoff in Erdős Problem 124

Let $D$ be a finite set of integers at least two. Suppose
$`\gcd(D)=1`$ and
$`\sigma=\sum_{d\in D}1/(d-1)\ge1`$. Fix any integer $s\ge1$.
A label is a pair $`(d,j)`$ with $d\in D$ and $j\ge s$.
It has value $`d^j`$. Let $P$ be the set of finite sums of distinct
labels, including zero. Equal values on different labels are allowed.

**Theorem.** The complement of $P$ has upper Banach density zero.
In other words,

```math
 \lim_{u\to\infty}\ \sup_{v\ge0}
 \frac{|[v,v+u)\cap(\mathbb N_0\setminus P)|}{u}=0.
```

The new case is $`\sigma=1`$. For example, this holds for the powers
of 3, 4 and 7 starting at an arbitrary common positive exponent.
The [conjecture of Burr, Erdős, Graham and Li, p. 133](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7722.pdf#page=1)
asks for only finitely many omissions. This theorem leaves that question
open. See [the source and proof checks](density-audit.md) and
[issue 1427](https://github.com/1337isnot1337/solved-conjectures/issues/1427).

## Ingredients

Order the labelled coins as $a_1\le a_2\le\cdots$, breaking ties arbitrarily.
Let $P_n$ be the subset sums through label $n$. Use
$`L_n=c+\sum_{i\le n}a_i`$, $`I_n=[0,L_n)\cap\mathbb Z`$ and
$`h_n=1_{I_n\setminus P_n}`$, extended by zero off the interval.
Choose an integer $`c\ge\sum_d d^s/(d-1)`$.
At a sufficiently large coin $x=a_n$, with $p_b(x)$ the least power
of $b$ at least $x$, the overlap length satisfies

```math
 r_n=L_{n-1}-x\ \ge\ F(x)
 :=\sum_{b\in D}\frac{p_b(x)}{b-1}-x\ \ge0 .
```

Earlier copies of a tie only add to the overlap. We have
$`a_n\asymp L_n`$ and $`q\le L_n/L_{n-1}\le2`$ for a fixed $q>1$
at all large indices. These follow by summing each geometric progression.
Constants below can depend on $D,s,c$.

We use two earlier prefix estimates, with proofs linked here.

1. By the [density lemma](prefix-density.md), $`\sum h_n/L_n\to\beta`$.
   On every interval of length $u$ inside $I_n$ the average of $h_n$
   is at most $`\beta+o(1)`$ uniformly as $u\to\infty$.
   Also $\beta<1$. Indeed a fixed sufficiently large initial interval
   $I_k$ and its translates by later sums cover $I_n$, since each new
   translation distance is at most the preceding length. The left
   endpoints are represented, so their number is at least $L_n/L_k$.
2. Write $E_n$ for those $`z\in[a_n,L_{n-1})`$ where the indicators at
   $z$ and $z-a_n$ in the previous word $h_{n-1}$ differ. By the
   [overlap estimate, Sections 1 and 2](overlap.md),
   $`\sum_n\epsilon_n<\infty`$ for $`\epsilon_n=|E_n|/L_n`$.
   Whenever $z$ has a legal parent, meaning $z$ or $z-a_n$ inside
   $I_{n-1}$, its indicator agrees with that parent's except possibly
   on $E_n$. Indeed either represented parent represents the child.

For $t>0$ put

```math
 D_t(n)=\frac1{L_n}\sum_{0\le z\lt L_n-t}|h_n(z+t)-h_n(z)|.
```

Our main new input is the [translation estimate](translations.md).
It selects powers $t$ with bounded gaps in the exponents on **each**
base. Write $n(u)$ for the last label with $a_n\le e^u$. For a sequence
of real $M\to\infty$, with $R=3\log M$, we have

```math
 \sum_{\substack{t\ \mathrm{selected}\\M\le\log t\le3M}}
 D_t(n(\log t+R))=o(1).                                      \tag{1}
```

Multiplicities throughout the proof refer to labels. The time at which
each shift is measured in (1) matters. Measuring all the shifts on
the final word could charge too many later overlap errors to each shift.

## A convolution with a changing range

Fix one such $M$. List the selected powers in (1) in increasing order
as $`t_1,\ldots,t_v`$. Write $n_i=n(\log t_i+R)$ and $N=n(3M+R)$.
Let $K_0$ be unit mass at zero. Form the probability kernels

```math
 \nu_t=(2\delta_0+\delta_t+\delta_{-t})/4,\qquad
 K_i=K_{i-1}*\nu_{t_i}.
```

Their support radii are at most $`\sum_{j\le i}t_j\ll t_i`$ by geometric
growth on the finitely many bases.

Starting uniformly on $I_N$, descend from each level $n$ to $n-1$ by
subtracting $a_n$ whenever possible, keeping the point otherwise.
Write $f_n$ for the resulting probability on $I_n$. We have
$`\max f_n\ll1/L_n`$ throughout the range used here. In fact the
vectors are nonincreasing, as the new vector at $z$ is
$`1_{z\lt a_n}f_n(z)+f_n(z+a_n)`$. The new maximum is at most the
old maximum plus $1/a_n$. Summing geometrically gives the bound.

Define the real quantity

```math
 Q(n,i)=\sum_z f_n(z)h_n(z)(K_i*h_n)(z).
```

At a fixed level $n=n_i$, the change from $i-1$ to $i$ is at most
$`O(D_{t_i}(n)+t_i/L_n)`$ in absolute value. This follows by moving the
difference onto $h_n$ in the convolution, using the bound for $f_n$
and $\ell^1$ contraction by $K_{i-1}$. The two ends of the interval
cost at most $2t_i$ in the unnormalized difference.

For a descent with fixed kernel $K_i$ of support radius $A$ we have

```math
 |Q(n,i)-Q(n-1,i)|\ll\epsilon_n+A/L_n .
```

Indeed for each displacement in the kernel both points follow the
same translation unless the first lies within $A$ of a domain end
or the subtraction cut. The exceptional positions cost $O(A/L_n)$
(and none for $A=0$). Away from them both indicators agree with
the descended indicators except on $E_n$ or a translate of $E_n$.
Average this comparison in the displacement.

Descend from $(N,v)$, removing each factor at its prescribed level
$n_i$ in reverse order. While $K_i$ is in use we have $n\ge n_i$,
so $`A/L_n\ll e^{-R}`$. The same bound holds for $t_i/L_{n_i}$,
since $`L_{n(u)}\asymp e^u`$. There are $O(M)$ steps and factors.
By (1), summability of the overlap errors and $`M e^{-R}=o(1)`$,
the total change is $o(1)$. The comparison with $K_0$ alone over the
same levels costs just the overlap tail. Consequently

```math
 Q(N,v)=Q(N,0)+o(1)=\beta+o(1).                             \tag{2}
```

## Separating frequencies

Use the Fourier transform on the circle with phases $e^{2\pi i z\theta}$
and normalized Lebesgue measure. Write $`\|\cdot\|`$ for distance
to an integer. We have

```math
 Q(N,v)=\int\prod_{i=1}^v\cos^2(\pi t_i\theta)\,d\lambda_N(\theta),
 \qquad d\lambda_N=L_N^{-1}|\widehat h_N(\theta)|^2\,d\theta .
```

The measure has total mass $`\beta+o(1)`$ by Parseval. There exists
a constant $\rho>0$ such that, unless $`\|\theta\|\le e^{-M}`$,
at least one $`\|t_i\theta\|`$ exceeds $\rho$. Here is the argument.
Let $\Lambda$ bound consecutive ratios on every selected ray and
take $`(1+\Lambda)\rho<1`$. If all phases have distance at most
$\rho$, the nearest integers on each ray multiply by the exact
integral power ratio, since rounding makes an integer error smaller
than one. Thus $\theta$ lies within $`\rho\Lambda e^{-3M}`$ of a
rational with denominator dividing the first selected power of
that ray in the block. This first power is at most $\Lambda e^M$.
Distinct such rationals differ by at least $`\Lambda^{-2}e^{-2M}`$.
For large $M$ all rays therefore give one rational. Its denominator
is one by the gcd hypothesis. This proves the assertion.

It follows from (2) that $`\lambda_N(\|\theta\|>e^{-M})=o(1)`$.
Let $U$ be uniform on $`\{0,\ldots,\lfloor e^{M/2}\rfloor-1\}`$.
On the remaining arc $`|\widehat U|=1-o(1)`$ uniformly. By the prefix
density bound, $`0\le U*h_N\le\beta+o(1)`$ everywhere. For a window
crossing an endpoint one may majorize by a full window inside $I_N$.
Hence

```math
 \beta-o(1)\le\int |\widehat U|^2\,d\lambda_N
 =L_N^{-1}\sum_z |(U*h_N)(z)|^2
 \le(\beta+o(1))L_N^{-1}\sum_z h_N(z)=\beta^2+o(1).
```

Since $\beta<1$, this forces $\beta=0$. Every fixed interval in the
nonnegative integers lies inside $I_n$ for large enough $n$, and
$P_n\subseteq P$. The uniform prefix bound now gives the theorem.

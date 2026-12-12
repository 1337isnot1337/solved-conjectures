# A uniform range of positive Schur coefficients

Let $\lambda,\nu$ be partitions of $n$, with $f^\lambda$ the number of standard tableaux of shape $\lambda$. Write $b_\lambda(\mu)$ for the number of border-strip tableaux of shape $\lambda$ and weight $\mu$. Add the strips in weakly decreasing order of length, including the single boxes last. The Schur coefficient in [Alexandersson's problem](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) is

```math
C_{\lambda,\nu}
=[s_\nu]\sum_{\mu\vdash n} b_\lambda(\mu)p_\mu
=\sum_{\mu\vdash n} b_\lambda(\mu)\chi^\nu(\mu).
```

Here $\chi^\nu$ is the ordinary irreducible character. We use the inverse Frobenius expansion of a power sum. There is no centralizer denominator.

**Theorem.** For all sufficiently large $n$, simultaneously for all $\lambda$ and every $\nu$ with at most $2n/3$ rows,

```math
C_{\lambda,\nu}\ \ge\ \frac{1}{250} f^\lambda f^\nu.
```

Consequently the number of indices $\nu$ that could violate positivity for **any** input shape of that size is at most $n p(\lfloor n/3\rfloor)$, where $p$ denotes the partition function. Delete the first column to see this. By the Hardy–Ramanujan asymptotic, this is an exponentially small fraction in $\sqrt n$ of all indices. The theorem gives neither an effective starting size nor positivity for the whole remaining range.

## Setup

We shall argue along arbitrary sequences with $n$ tending to infinity and take subsequences as needed. We use two classical character estimates. Write $R^\theta=\chi^\theta/f^\theta$ and $D(\theta)=n-\max(\theta_1,\theta'_1)$.

1. [Roichman's bound](https://doi.org/10.1007/s002220050083) gives an absolute $c>0$ such that for support size $s$,

```math
|R^\theta(\mu)|\le \exp(-c D(\theta)s/n).
```

2. Suppose that row and column lengths of $\theta$, divided by $n$, converge coordinatewise to $a_i$ and $b_i$. For fixed nontrivial cycle lengths $\pi$ and the remaining points fixed, the [Vershik–Kerov formula](https://doi.org/10.1007/BF01106153) gives

```math
R^\theta(\pi,1^{n-|\pi|})\longrightarrow
\prod_{j\in\pi} q_j,\qquad
q_j=\sum_i a_i^j+(-1)^{j-1}\sum_i b_i^j .
```

See [Féray–Śniady, equation (2) and Section 5.3](https://arxiv.org/pdf/math/0701051) for both forms. In the first estimate use $1-u\le e^{-u}$ and decrease the absolute constant to handle the fixed cutoff in (2). For the second, the power sums converge since entries after position $K$ are at most $1/K$ and $j\ge2$. We have $`\sum_i(a_i+b_i)\le1`$ by counting the first $K$ rows and columns with overlap at most $K^2$, then increasing $K$.

For a partition $\pi$ with parts at least two, set

```math
w_n(\pi)= b_\lambda(\pi,1^{n-|\pi|})/f^\lambda ,
```

and use zero beyond degree $n$. We have $w_n(\varnothing)=1$. Appending a part to $\pi$ in decreasing order can only decrease this weight. Indeed, replace that strip by any fixed standard filling of its skew shape and keep the other singletons. The original strip is recovered from the prescribed positions. In particular all weights are in $[0,1]$.

## Indices away from a single row

Suppose $\nu_1/n$ stays bounded away from one. Since $`\ell(\nu)/n\le2/3`$, Roichman's estimate bounds the absolute contribution at support $s$ to $C_{\lambda,\nu}/(f^\lambda f^\nu)$ by $p(s)e^{-c' s}$ for some $c'>0$. After extraction all the $w_n(\pi)$ tend to limits $w(\pi)$ and the row and column proportions of $\nu$ converge. By absolute domination the normalized sum tends to

```math
S=\sum_\pi w(\pi)\prod_{j\in\pi}q_j .
```

We show $S>1/250$. All our estimates for a suffix following a fixed prefix use the same decreasing-weight property, with the starting weight that of the prefix.

If $a_1\ge1/2$, then $q_j\ge0$ even for even $j$ since the total column mass is at most $a_1$. Thus $S\ge1$. If both $a_1,b_1\le1/2$, then $|q_j|\le2^{1-j}$. Sum the terminal twos first. Relative to the weight of any prefix, the factor is in $[1/2,1]$ for $q_2\le0$ by alternation, and in $[1,2]$ otherwise. The total absolute mass of products of the remaining $q_j$ with negative sign is at most

```math
\frac{1/6}{1-(1/6)^2}\cdot\frac{1}{1-1/3}=\frac9{35}.
```

Indeed the negative variables have total magnitude at most $1/6$ (even $j\ge4$), and the odd variables have sum at most $1/3$. When some even variables are positive, a direct bound is needed for those as well. With negative mass $v$ and positive mass at most $1/2-v$, the same count gives $v/((1-v^2)(1/2+v))$, increasing for $0\le v\le 1/6$. Each bound follows by summing ordered lists of positive and negative variables separately, with an odd number of the latter. Thus $S$ is at least $1/2-9/35$ or $1-18/35$, respectively.

It remains to consider $1/2\lt b_1\le2/3$. All even variables are negative, all odd ones positive, and by convexity

```math
|q_j|\le u_j=(2/3)^j+(1/3)^j .
```

Set $x=-q_2\le5/9$, $y=q_3\in[1/8,1/3]$, $z=-q_4\le17/81$. For any prefix with parts larger than four, sum its continuations with parts at most four. Relative to the prefix weight, twos give a factor in $[1-x,1]$. Adding threes gives a sum in $[1-x,3/2]$. Group the possibilities for the number of fours in pairs $2k,2k+1$. For each pair the positive term dominates since $1-x\ge4/9>(3/2)z$ and the weight decreases. In fact the total is at most $3/2$, since pairing instead $2k+1,2k+2$ gives nonpositive pairs.

At the empty prefix we need a sharper lower bound. We have

```math
w(2,2)\ge w(4),\qquad w(3)\ge w(4).
```

To see this, condition on the shape after four boxes, retaining all subsequent singletons. An initial four-strip requires a hook, with one filling. Up to transposition the hooks are $(4)$ and $(3,1)$, each attainable with two dominoes and also with a three-strip followed by one box. The inequalities hold before taking limits.

For continuations with no fours, retain the first two pairs of terms with only twos and the terms with exactly one three. These contribute at least $`(1-x)(1+x^2 w(2,2)+y w(3))`$. The single four costs at most $(3/2)z w(4)$ and higher pairs starting at two fours are nonnegative. Hence the total for parts at most four is at least

```math
\min\{1-x,\ (1-x)(1+x^2+1/8)-(3/2)z\}
\ \ge\ \frac{235}{729}.
```

Here the cubic is decreasing on $[0,5/9]$. Among prefixes with parts at least five, only those with an odd number of even parts can cost anything. Put $`v_j=\sum_{i\ge0}u_{j+2i}`$. The total possible cost, including the factor for parts at most four, is bounded by

```math
\frac32\frac{v_6}{1-v_6^2}\frac1{(1-u_5)(1-v_7)}
=\frac{65941199280}{207460476769}
\lt\frac{235}{729}-\frac1{250}.
```

Indeed we sum ordered lists of even parts, arbitrary copies of five and ordered lists of odd parts at least seven, using $v_6=517/3240$, $u_5=11/81$ and $v_7=343/3240$. This proves the desired strict limit bound.

## Indices near a single row

Now $\nu=(n-r,\rho)$ with $r=o(n)$ and $|\rho|=r$. A single row has only nonnegative contributions, so take $r\ge1$. Write $t=m_1$ for the number of ones in $\mu$, where $m_j$ is the multiplicity of $j$. We use two lemmas proved in [the estimates](ESTIMATES.md).

* **Character lemma.** If $t\to\infty$, $r/t\to0$, $m_2(r/t)^2=O(1)$ and $s(r/t)^3=o(1)$, then for $r\to\infty$ we have $`\chi^\nu(\mu)\ge c_0 f^\rho\binom tr`$ for a positive constant depending only on the bound in the quadratic condition. This also holds for bounded $r$ if $m_2(r/t)^2=o(1)$.
* **Unsigned estimates.** If $s=n-t$ is at least $n/2$, then $`b_\lambda(\mu)/f^\lambda\le C e^{-c D(\lambda)}`$ for absolute positive constants. After transposition if necessary, write $\lambda=(n-d,\sigma)$ with $d=D(\lambda)$. With $J$ the number of distinct nonunit parts we have the coefficient bounds

```math
\begin{aligned}
b_\lambda(\mu)
&\le f^\sigma [u^d](1+u)^t(1-u)^{-2J}
       \prod_{j\ge2}(1+u^j)^{m_j},
\\ |\chi^\nu(\mu)|
&\le f^\rho [u^r](1+u)^t(1-u)^{-1}
       \prod_{j\ge2}(1+u^j)^{m_j}.
\end{aligned}
```

Also $`b_\lambda(\mu)\ge f^\sigma\binom td`$ when $n-t\ge\sigma_1$ and $t\ge d$, taking the first part of the empty partition to be zero.

We use the [Hardy–Ramanujan asymptotic](https://doi.org/10.1112/plms/s2-17.1.75) $`p(k)\sim e^{\pi\sqrt{2k/3}}/(4\sqrt3\,k)`$. In particular $p(k)\le C e^{B\sqrt k}$ for some constants $B,C$. All sequential character estimates below are uniform on the indicated sets, since otherwise a violating sequence could be selected.

### Large row defect

Suppose $r/\sqrt n\to\infty$. For $s\le A(n/r)^2$ with $A$ fixed, $t\sim n$, $m_2(r/t)^2=O(A)$ and $s(r/t)^3=o(1)$. The character lemma gives positivity. All remaining terms together, in absolute value relative to $f^\lambda f^\nu$, contribute at most

```math
\sum_{s>A(n/r)^2} C \exp(B\sqrt s-c r s/n)=o(1)
```

by Roichman's bound with $D(\nu)=r$. Take $c\sqrt A>B+1$ and use $n/r\to\infty$. The identity term alone gives normalized mass one.

### Large defect of the input

Suppose $r=O(\sqrt n)$ and $d/\sqrt n\to\infty$. For $t\ge n/2$, the character lemma applies, since $m_2(r/t)^2=O(1)$, $s(r/t)^3=O(n^{-1/2})$, and the quadratic term tends to zero for bounded $r$. All other terms cost at most $C p(n)e^{-c d}=o(1)$ in normalized units by the unsigned estimate. Again we retain the identity term.

### Both defects of order at most the square root

Let $M=d+r\le K\sqrt n$, with $K\ge1$ fixed. In this case we compare positive and negative contributions before normalizing. Fix $a=1/(8K)$. For the range

```math
a M\sqrt n\le t\le 2a M\sqrt n
```

the unsigned lower estimate applies for large $n$. The number of such partitions is at least $c_K e^{-B_K M}p(n)$ for some positive constants. Indeed, there are $p(n-L)$ partitions with at least $L$ ones. Subtract the two tails with integer endpoints $\lceil a M\sqrt n\rceil$ and $\lfloor 2a M\sqrt n\rfloor+1$. Both arguments of $p$ are at least $3n/4-O(1)$, and the ratio of the smaller count to the larger stays bounded away from one by Hardy–Ramanujan. The larger count is at least the stated order by the same formula.

For any $\epsilon\in(0,a)$ consider $t\ge\epsilon M\sqrt n$. When $r\to\infty$ the character lemma applies, because $r/t\le1/(\epsilon\sqrt n)$ and the quadratic term is bounded by $1/\epsilon^2$. The same holds for bounded $r$ when $M\to\infty$, since then the quadratic term tends to zero. In particular the total positive contribution $P$ when $M\to\infty$ is at least

```math
P\ \ge\ c_K' e^{-B_K M}p(n) f^\rho f^\sigma
                    \frac{(a M\sqrt n/2)^M}{r!\,d!}.
```

Here we used the indicated range with lower endpoint $a M\sqrt n$, so the constants are independent of $\epsilon$.

For $t\lt\epsilon M\sqrt n$, use the two coefficient bounds at $u=1/(\epsilon\sqrt n)$, positive and below $1/2$ for large $n$. Since $J\le\sqrt{2n}$, $`\sum_{j\ge2}m_j u^j\le n u^2`$ and $tu\le M$, the total possible cost is at most

```math
p(n) f^\rho f^\sigma (\epsilon\sqrt n)^M
\exp(2M+O_\epsilon(1)).
```

Dividing by the lower bound for $P$ and using $r!d!\le M^M$, we get $o(1)$ by fixing $\epsilon$ sufficiently small in terms of $K$ and then sending $M$ to infinity.

Finally take $d,r$ fixed. At $u=1/\sqrt n$ the same coefficient bounds give

```math
b_\lambda(\mu)|\chi^\nu(\mu)|
\le C f^\rho f^\sigma n^{M/2}\exp(2t/\sqrt n).
```

For $t\lt\epsilon M\sqrt n$ the proportion of partitions is $O_M(\epsilon)+o(1)$ by the tail formula, so their cost is at most this order times $`p(n)f^\rho f^\sigma n^{M/2}`$. For $t\ge\epsilon M\sqrt n$ and $m_2\le n^{3/4}$ the character lemma gives positivity. The exceptional partitions with $m_2>n^{3/4}$ number at most $p(n-2\lfloor n^{3/4}\rfloor)=o(p(n))$ by deleting twos. On these use the elementary bound $`b_\lambda|\chi^\nu|\le f^\lambda f^\nu\le n^M f^\rho f^\sigma`$, since the tail entries of a standard tableau can be chosen first. The loss is still negligible on our scale because the partition ratio is $O(e^{-c n^{1/4}})$. The lower range $[a M\sqrt n,2a M\sqrt n]$ with the exceptional partitions removed therefore gives $P\ge c_{K,M} p(n)f^\rho f^\sigma n^{M/2}$, independently of $\epsilon$. Letting $\epsilon$ decrease shows that the negative mass is $o(P)$ here too.

In both cases $P$ includes the identity contribution $f^\lambda f^\nu$, hence the normalized lower limit is at least one near a single row. Every hypothetical sequence violating the theorem admits a subsequence in one of the cases above, a contradiction.

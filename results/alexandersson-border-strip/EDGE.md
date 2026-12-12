# A uniform asymptotic near the sign representation

Use [the coefficient and tableau conventions](PROOF.md). Transpose the input if needed and write

```math
\lambda=(n-d,\sigma),\qquad \nu'=(n-r,\rho),\qquad
M=d+r,\qquad L=\frac{n}{M+\sqrt n}.
```

**Theorem.** Along every sequence with $M=o(n)$,

```math
C_{\lambda,\nu}
=f^\sigma f^\rho P_{d,r}(n)\big(1+O(1/L)\big),
```

where the positive main term is defined below. The constants are uniform in both tail shapes. In particular $`C_{\lambda,\nu}/(f^\lambda f^\nu)\to\infty`$. This covers the joint limit of a nearly single-row or single-column input and a nearly single-column Schur index. Neither defect needs to be bounded.

The difficulty here is the sign on the even cycles. Taking absolute values before summing the unmarked cycles would replace partitions into distinct odd parts by all partitions, losing an exponential factor.

## A positive comparison sequence

Set $A_{d,r}(t)=\binom td\binom tr$ and use $A_{d,r}(-1)=0$. Write $`D(x)=\sum_{s\ge0}D_s x^s`$. The elementary identity

```math
D(x)=\prod_{j\ {\rm odd}}(1+x^j)
=\prod_{j\ge1}\frac1{1-(-1)^{j-1}x^j}
```

follows on replacing $(1+x^{2i})^{-1}$ by $(1-x^{2i})/(1-x^{4i})$. The $D_s$ count self-conjugate partitions by their diagonal hooks. We use $`D_s\sim c s^{-3/4}\exp(\pi\sqrt{s/6})`$ for a constant $c>0$, as in [Wildon, page 10](https://arxiv.org/pdf/math/0609175#page=10).

Define

```math
\begin{aligned}
P_{d,r}(x)&=(1-x)D(x)\sum_{t\ge0}A_{d,r}(t)x^t,
\\ P_{d,r}(n)&=[x^n]P_{d,r}(x)
=\sum_{t=0}^n D_{n-t}\big(A_{d,r}(t)-A_{d,r}(t-1)\big).
\end{aligned}
```

We distinguish the series with argument $x$ from its coefficient with argument $n$. Coefficients are nonnegative. For $d+r>0$ Pascal's rule gives, with negative subscripts interpreted as zero,

```math
P_{d,r}(x)=\frac{x}{1-x}
\big(P_{d-1,r}(x)+P_{d,r-1}(x)+P_{d-1,r-1}(x)\big).
\tag{1}
```

We will use two comparisons as $L\to\infty$.

**Removing one unit of defect.** For $d\ge1$,

```math
P_{d-1,r}(n)\le (C/L)P_{d,r}(n)
\tag{2}
```

with the analogous bound for $r$. If $d=1,r=0$, sum the last $\lfloor\sqrt n\rfloor$ coefficients of $D$ below degree $n$ in (1). Each is comparable to $D_n$ by the asymptotic. Otherwise both differences of the $A$'s start at $t=1$ and expand into the three terms of Pascal's rule, for example

```math
\binom{t-1}{d-1}\binom{t-1}{r}
+\binom{t-1}{d}\binom{t-1}{r-1}
+\binom{t-1}{d-1}\binom{t-1}{r-1}
```

for the larger defect. Compare corresponding terms. At $t\ge n/2$ the smaller first binomial is bounded by $O(d/n)$ times its counterpart. At $t\lt n/2$, compare to the corresponding term at $t+h$, $h=\lfloor\sqrt n\rfloor$, using

```math
\binom{t+h-1}{j}\ge h\binom{t-1}{j-1}.
```

The second binomial cannot decrease and $D_{n-t-h}\ge c_1 D_{n-t}$ for an absolute $c_1>0$ by the same asymptotic. The comparison uses each term at most twice. This proves (2), also for every intermediate pair of smaller defects with the original $L$.

**Growth.** For some absolute $c_2>0$ and all sufficiently large $L$,

```math
P_{d,r}(n)\ge A_{d,r}(n)\exp(c_2 L).
\tag{3}
```

When $M=0$ use $P_{0,0}(n)=D_n$. Otherwise take $h=\lfloor b L^2\rfloor$ for a small fixed $b>0$. In the difference sum take $n-2h\le t\le n-h$. There $D_{n-t}\ge\exp(c_3\sqrt b L)$ for an absolute $c_3>0$. The differences sum to at least

```math
A_{d,r}(n-h)(1-e^{-h M/n})
\ge A_{d,r}(n)e^{-4h M/n}(1-e^{-h M/n}).
```

Both estimates follow by taking products of the binomial ratios. In the second, use $d,r=o(n)$ and $h\le bn$. Since $`1/4\le L^2 M/n\le L`$ for $1\le M\le n$, choosing $4b\lt c_3\sqrt b$ proves (3).

## Separating the top row

Write $\mu=(\pi,1^t)$ with $s=|\pi|=n-t$ and all parts of $\pi$ at least two. Treat repeated parts as distinct positions when marking subsets. For a subset $A$ of the positions, let $\pi_A$ denote the selected list in the original order.

Define an auxiliary count $B(\mu)$ by summing over $c\ge0$ and subsets $A$, with $u=c+|\pi_A|\le d$. First fill a column of height $c$ in the lower diagram $\sigma$ with a single label, omitting this step if $c=0$. Add the strips of $\pi_A$ there, then complete $\sigma$ with singletons. Let $F(c,\pi_A)$ count these fillings. Put

```math
B(\mu)=\sum_{c,A} F(c,\pi_A)\binom{t}{d-u}.
\tag{4}
```

The binomial interleaves the lower singletons with the top ones. Refining every nonsingleton in the lower shape by a predetermined standard filling gives $F\le f^\sigma$ and $F(0,\varnothing)=f^\sigma$.

The exact [first-row expansion](ESTIMATES.md#expansion-near-a-row) gives

```math
\chi^\nu(\mu)=(-1)^{s-\ell(\pi)}
  \sum_{i,J}(-1)^i G(i,\pi_J)\binom{t}{r-v},
\qquad v=i+|\pi_J|\le r.
\tag{5}
```

Here $G$ is the character of $\rho/(1^i)$ on $\pi_J$ and $r-v$ singletons. Thus $|G|\le f^\rho$ and $G(0,\varnothing)=f^\rho$. The outer sign comes from transposing the index.

We first sum the product of (4) and (5) over all $\mu$. If $u=v=0$, this gives $f^\sigma f^\rho P_{d,r}(n)$ since the series for unmarked parts at least two is $(1-x)D(x)$.

For the other terms, fix $c,i$ and the marked list, the weakly decreasing union of $A,J$ with each position flagged as belonging to one or both subsets. The factors $F,G$ are then fixed. For each $j\ge2$ suppose this list contains $h_j$ copies of $j$. Inserting those marked positions in the run of $m_j$ copies gives $\binom{m_j}{h_j}$ choices. Set $h=\sum h_j$. The remaining sum including the signs is the coefficient of degree $n$ in

```math
P_{d-u,r-v}(x)
\prod_{j\ge2}
\left(\frac{(-1)^{j-1} x^j}{1-(-1)^{j-1}x^j}\right)^{h_j}.
\tag{6}
```

This follows by summing the binomial coefficients in each run, leaving the unmarked geometric series in $P$. Each extra factor is bounded coefficientwise in absolute value by $x/(1-x)$. By (1) we may absorb each of the $h$ factors by restoring one unit of defect on either side where needed. Since $2h\le u+v$, at least $(u+v)/2$ units remain to be restored. By (2), the absolute coefficient in (6) is at most

```math
P_{d,r}(n)(C/L)^{(u+v)/2}.
```

For $u+v=m\ge1$ there are at most $C_4^m$ choices, since even ordered compositions of weight at most $m$ with three flags per position give only exponentially many possibilities, and $c,i\le m$. If $m=1$ there are no marked parts, so we actually save $C/L$. Summing the geometric bound gives a relative error $O(1/L)$ for the auxiliary count.

## Cost of using the auxiliary count

Write $N=f^\sigma f^\rho A_{d,r}(n)$. We bound

```math
\sum_{\mu\vdash n}|b_\lambda(\mu)-B(\mu)|\,|\chi^\nu(\mu)|
\le N\exp(o(L)).
\tag{7}
```

The case of all singletons costs $O(N)$ by (4), since $`f^\lambda\le f^\sigma\binom nd`$ and similarly for $\nu$. Otherwise let $K=\pi_1$.

In an actual filling let $q_j$ be the number of boxes below the top row in the strip at position $j$ of $\pi$, with $u=\sum q_j$. Deleting the top row leaves each nonempty lower part a ribbon. Thus for prescribed $q_j$ we have at most $`f^\sigma\binom{t}{d-u}`$ fillings, by refining the lower parts. The top row is forced.

For $u\lt K/4$ the first strip must be a hook with $c=q_1$ boxes below the top row. The top row already reaches column $K-c>u$. No subsequent nonsingleton can meet both the top and lower rows, since that requires a lower box beyond the previous end of the top row. Conversely, in (4) with $u\lt K/4$ the first position cannot be marked. Use the initial lower column with $K-c$ top boxes for the first strip. Every later marked strip fits entirely below this initial top row, and every unmarked strip extends the top row. The only remaining possible discrepancy comes when interleaving the final singletons.

At the start of that interleaving the top row has length $s-u$ and the second row has length at most $u$. If a shape fails to be a partition, then for some $a\ge K/2$ at least $a$ lower singletons occur within the first $2a$ positions. For fixed $c,A$, the failed interleavings therefore cost at most

```math
f^\sigma\sum_{K/2\le a\le \min(t,d-u)}
 4^a\binom{t-a}{d-u-a}.
\tag{8}
```

We chose the $a$ positions first, overcounting by at most the indicated binomial majorant.

For $u\ge K/4$ bound the two counts separately. In the actual count let $A$ now be the set of strips wholly below the first row and put $b=u-|\pi_A|$. The remaining positive lower lengths arise from strips meeting both rows. There are at most $8^u$ ways to record them for fixed $A,b$. Indeed, just before any such strip, the top length is at most $u$ by the required vertical connection, and the lower size is at most $u$. All earlier strips have length at least two, so that strip is among the first $u+1$ positions. Choose the positions and a composition of $b\le u$, giving at most $2^{u+1}2^u\le 8^u$ for $u\ge1$. For (4), use $b=c$ with no extra choices. For the errors in (8) use $b=c+a$, allowing the different possible splits and the $4^a$ factor. Thus in every case the cost is bounded by sums of terms

```math
C_5^w f^\sigma\binom{t}{d-w},
\qquad w=b+|\pi_A|\ge K/4,
```

over $b\ge0$ and subsets $A$, with $w\le d$. Here we enlarged $t-a$ to $t$ in (8).

For $0\le w\le d$ and large $L$ we have

```math
\frac{\binom{t}{d-w}}{\binom nd}
\le (2d/n)^w(t/n)^{d-w}
\le (2e/L)^w e^{-d s/n}.
```

The first step compares to $\binom n{d-w}$ and the second uses $s\le n$. Apply this also on the character side of (5) with $v,r$. After division by $N$ the bound for one $\mu$ is therefore at most

```math
C_6 e^{-M s/n} L^{-K/16}
\prod_{j\in\pi}(1+\theta^j)^2 ,
\qquad \theta=C_7 L^{-3/4}.
```

Indeed extract $L^{-w/4}\le L^{-K/16}$, sum over $b,i$ geometrically, and choose the two marked subsets independently.

For any fixed $\epsilon\in(0,1)$,

```math
e^{-Ms/n}\le e^{2\epsilon L}\, e^{-\epsilon s/(2L)}.
```

If $M\ge\sqrt n$ the second factor alone suffices. Otherwise $n/L\le4L$, so the right side is at least one. For large $L$, the product in the previous bound is at most $e^{\epsilon s/(4L)}$, since every part is at least two. Summing over partitions with largest part $K$ and then over $K$ therefore costs at most a constant times

```math
e^{2\epsilon L}\sum_{K=2}^n L^{-K/16}
 \prod_{j=2}^K(1-e^{-\epsilon j/(4L)})^{-1}.
```

For $K\le L$ the product is at most $(C_\epsilon L)^K/K!$ by the linear lower bound on $1-e^{-x}$ for $0\le x\le1$. This portion of the sum is at most $`\exp(C_\epsilon L^{15/16})`$. For $K>L$ the full infinite product is bounded by $\exp(C_\epsilon L)$, since expanding its logarithm gives the upper bound

```math
\sum_{a\ge1}\frac{1}{a(e^{\epsilon a/(4L)}-1)}
\le \frac{4L}{\epsilon}\sum_{a\ge1}\frac1{a^2}.
```

The geometric factor $L^{-K/16}$ then makes this part tend to zero. As $\epsilon$ was arbitrary, this proves (7). By (3) its cost is exponentially small relative to the main term. Combining with (6) finishes the asymptotic. Finally $f^\lambda f^\nu\le N$, so (3) gives the claimed divergence.

## A uniform consequence for all indices

For some absolute $\delta_0>0$, every sufficiently large diagram with $D(\lambda)\le\delta_0 n$ satisfies

```math
C_{\lambda,\nu}\ge f^\lambda f^\nu/250
```

simultaneously for **every** $\nu$. Here $D(\lambda)$ is the minimum defect from a row or column as in [the setup](PROOF.md#setup).

Otherwise choose violations with $D(\lambda)/n\to0$ and $n\to\infty$. By the [first theorem](PROOF.md), we can suppose the column proportion of $\nu$ tends to $\beta\in[2/3,1]$. The case $\beta=1$ is excluded above. For $\beta\lt1$, take convergent row and column proportions throughout. The normalized sum converges absolutely in the limit by Roichman's estimate. For each fixed $\pi$ we have $w_n(\pi)\to1$. Indeed the unsigned strip count bounds the absolute character from above, and the normalized character of the input tends to one in absolute value by the Vershik–Kerov formula.

Thus the normalized sum converges to $\prod_{j\ge2}(1-q_j)^{-1}$ with the power sums for the index. We have $q_{2i}\ge-\beta^{2i}-(1-\beta)^{2i}$ and $q_{2i+1}\ge\beta^{2i+1}$. Since $-\log(1-q)\ge q$, the logarithm of the product is bounded below by

```math
-\frac{\beta^2}{1+\beta}
-\frac{(1-\beta)^2}{1-(1-\beta)^2}
\ \ge\ -\frac58.
```

This also excludes a violation. The compactness argument does not specify $\delta_0$.

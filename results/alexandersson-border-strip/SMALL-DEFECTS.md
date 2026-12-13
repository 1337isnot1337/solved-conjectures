# The estimate when both diagrams have small defects

We prove the direct bound required in [the induction](ALL-DEGREES.md) when

```math
n\ge181,\qquad M=d+r\le m(n)
=\min\{\lfloor n/15\rfloor,\lfloor3\sqrt n/2\rfloor\}.
```

Orient the input as $\lambda=(n-d,\sigma)$. Write $\omega=(n-r,\rho)$ with $\nu=\omega$ or $\nu=\omega'$. Use $\xi_j=1$ in the first case and $\xi_j=(-1)^{j-1}$ in the second. Put

```math
D(X)=\prod_{j\ge1}(1-\xi_j X^j)^{-1}
=\sum_{s\ge0}D_s X^s,\qquad Y=\frac{X}{1-X}.
```

The coefficients count ordinary partitions in the first case. In the second the product equals $\prod_{j\ \mathrm{odd}}(1+X^j)$, by replacing $(1+X^{2j})^{-1}$ with $(1-X^{2j})/(1-X^{4j})$. The coefficients then count partitions into distinct odd parts. This identity keeps the cancellation over unmarked even parts.

If $M=0$, the answer is $D_n\ge1$. For distinct odd parts use $n$ alone if odd, and $1,n-1$ otherwise. Henceforth $M\ge1$.

## The main term

For $a,b\ge0$ define

```math
A_{a,b}(t)=\binom ta\binom tb,\qquad
P_{a,b}(X)=(1-X)D(X)\sum_{t\ge0}A_{a,b}(t)X^t,
\qquad Q_j(X)=D(X)Y^j.
```

We use $P_{a,b}(n),Q_j(n)$ for coefficients of $X^n$ and set $P$ with a negative index to zero. Group an ordered pair of subsets of sizes $a,b$ by the size $j$ of their union. Thus $A_{a,b}(t)$ is a nonnegative combination of $`\binom tj`$ with $\max(a,b)\le j\le a+b$, and $P_{a,b}$ is the same combination of the $Q_j$. Pascal's rule gives, when $a+b>0$,

```math
P_{a,b}=Y(P_{a-1,b}+P_{a,b-1}+P_{a-1,b-1}).
\tag{S1}
```

We use the following [coefficient estimates](SMALL-BOUNDS.md). Put $\delta=7/50$ for ordinary partitions and $\delta=1/10$ for distinct odd parts. Then

```math
Q_{j-1}(n)\le\delta Q_j(n)\qquad(1\le j\le M).
\tag{S2}
```

In particular, lowering either positive index of $P_{a,b}(n)$ by one costs at most a factor $\delta$ if $a+b\le M$. For example, apply (S2) to the expansion of $P_{a-1,b}$ to bound its coefficient by $\delta$ times that of $YP_{a-1,b}$, then use (S1).

Write $\mu=(\pi,1^t)$ with $s=|\pi|=n-t$ and $\pi$ a derangement type, possibly empty. For each $c\ge0$ and subset $A$ of the positions in $\pi$, put $a=|\pi_A|$ and $u=c+a$. When $u\le d$, let $F(c,\pi_A)$ count paths from $(1^c)$ to $\sigma$ using the strips of $\pi_A$ and then $d-u$ singletons. Define

```math
B(\mu)=\sum_{c,A:\ u\le d} F(c,\pi_A)\binom{t}{d-u}.
\tag{S3}
```

This notation is local to the small-defect argument. By [deleting the last rightmost bead](ALL-DEGREES.md#deleting-one-bead), $b_\lambda(\mu)\le B(\mu)$. The binomial chooses the positions of the singletons on the remaining beads. We have $F\le f^\sigma$, with equality at $c=0,A=\varnothing$.

For the character, expand the Jacobi–Trudi determinant of $s_\omega$ on its first row,

```math
s_\omega=\sum_{i=0}^r(-1)^i h_{n-r+i}s_{\rho/(1^i)}.
```

Deleting column $i+1$ shifts the indices in the first $i$ columns of the minor by minus one relative to the determinant for $\rho$. Invalid skew shapes contribute zero. The product with the complete homogeneous function induces with the trivial character on the complement. An invariant subset is a union of cycles. Choosing the nonunit cycles in it at positions $J$ and writing $v=i+|\pi_J|$ gives

```math
\chi^\nu(\mu)=\left(\prod_{j\in\pi}\xi_j\right)
\sum_{i,J:\ v\le r}(-1)^i G(i,\pi_J)\binom{t}{r-v}.
\tag{S4}
```

Here $G$ is the skew character of $\rho/(1^i)$ on $\pi_J$ and $r-v$ singletons. We have $|G|\le f^\rho$ by standard refinement, and $G(0,\varnothing)=f^\rho$.

## Summing over the unmarked positions

Consider $\sum_\mu B(\mu)\chi^\nu(\mu)$. The terms with $u=v=0$ contribute $`f^\sigma f^\rho P_{d,r}(n)`$, since the generating function for the signed nonunit parts is $(1-X)D(X)$.

Fix $c,i$ and the ordered union of the two marked lists, recording the length of each marked part and whether it belongs to the first list alone, the second alone or both. Now $F,G$ are fixed. Write $h_j$ for the number of marked parts of length $j$. The choices of their positions in a run of $k$ equal parts number $`\binom{k}{h_j}`$. Summing over the runs gives, apart from $(-1)^iFG$, the coefficient of $X^n$ in

```math
P_{d-u,r-v}(X)\prod_{j\ge2}
\left(\frac{\xi_j X^j}{1-\xi_j X^j}\right)^{h_j}.
\tag{S5}
```

After taking absolute values of the extra factors, each copy of $X^j/(1-X^j)$ can be replaced by $Y$. For ordinary partitions we can use $Y/j$ in this product. Indeed the remaining factor has nonnegative nondecreasing coefficients, since the coefficients of the ordinary partition series are nondecreasing and all other factors after taking absolute values are nonnegative. Each coefficient sampled at a positive multiple of $j$ is bounded by the average over the preceding block of $j$ shifts ending with that multiple. This applies successively to all copies.

Absorb each $Y$ by restoring one unit of either missing index in (S1). Each marked position has used at least two units, so there are enough units to restore. Use (S2) for the remaining restorations. This bounds the absolute contribution relative to $f^\sigma f^\rho P_{d,r}(n)$ by

```math
\delta^{u+v-\sum_jh_j}\prod_{j\ge2} t_j^{-h_j},
\qquad
t_j=\begin{cases}j&\nu=\omega,\\1&\nu=\omega'.\end{cases}
```

Summing over all markings and $c,i$ and subtracting the unmarked term bounds the relative error by

```math
(1-\delta)^{-2}
\prod_{j\ge2}\left(1-\frac{2\delta^{j-1}+\delta^{2j-1}}{t_j}\right)^{-1}-1
\lt\frac35.
```

Indeed a position of length $j$ uses $j$ units for membership on one side and $2j$ for both. For the inequality take the reciprocal product before subtracting one. Keep the factors for $j=2,3,4$ and bound the remaining product from below by

```math
1-\left(\frac{2\delta^4}{1-\delta}+
          \frac{\delta^9}{1-\delta^2}\right)/t_5.
```

After multiplying by $(1-\delta)^2$ and the first three factors the lower bound exceeds $5/8$ for both choices. Therefore

```math
\sum_\mu B(\mu)\chi^\nu(\mu)
\ge \tfrac25 f^\sigma f^\rho P_{d,r}(n).
\tag{S6}
```

## Charging collisions

We bound the cost of replacing $b_\lambda$ by $B$ in (S6). For each fixed reduced path and first-side choice $c,A$, we charge its failed interleavings to a binomial $\binom{t}{d-w}$ for a suitable $w\ge1$. Negative lower arguments give zero. Let $K$ be the largest part of $\pi$, or zero if it is empty.

* If $K>0$ and $u\ge K$, take $w=u$ and charge every interleaving. When $K=0$ and $c>0$ do the same. Given $A,w$ there is only one possible $c$ in this case.
* Suppose $u\lt K$. The first strip is on the deleted bead because $a\lt K$. In the translated coordinates of the [bead construction](ALL-DEGREES.md#deleting-one-bead) the deleted bead starts at $-c$ and jumps to $K-c$. Throughout the nonsingleton stage the other beads are at most $a$ if $c\ge1$, since their diagram starts with a column and gains $a$ boxes. For $c=0$ they are at most $a-1$. Thus the jump and all later nonsingleton moves are legal, as $K-c>a$.
* At the start of the singleton stage the distinguished bead is at $s-a-c$. Its lead over every other bead is at least
  $`g=s-2a-c+\mathbf1_{\{c=0\}}`$, a positive integer. This also holds in the remaining case $K=c=0$, with $g=1$.

In the last two bullets track a walk starting at $g$ with a down-step for each singleton on a retained bead and an up-step for each singleton on the distinguished bead. The actual lead is at least this walk. Any failure requires the walk to reach zero, since the distinguished bead must remain strictly rightmost. There are $d-u$ down-steps and the walk ends at $`g+t-2(d-u)=n-2d+c+\mathbf1_{\{c=0\}}>0`$. Reflecting the steps through the first hit of zero interchanges $g$ more down-steps than up-steps and is reversible. Hence at most

```math
\binom{t}{d-u-g}=\binom{t}{d-w},\qquad
w=s-a+\mathbf1_{\{c=0\}},
```

interleavings fail. Here $w\ge K$ because the first strip was unmarked when $\pi$ was nonempty. Also $w=u+g>u$, so $s\le2w-1$. For fixed $w,A$ there are at most $w$ choices for $c$ in this reflection case, since $0\le c\lt K-a\le w$ for nonempty $\pi$, and the empty case gives just $c=0,w=1$.

In every charge $w\ge a$. Fix $w,v$ from the charge and (S4), and write $h=w+v$. For fixed $J,v$ the value of $i$ is determined. By (2) in [the main proof](ALL-DEGREES.md), the number of choices of $A,J$ is at most $`\binom hw N_h(\pi)`$. Each costs at most

```math
f^\sigma f^\rho\binom{n-s}{d-w}\binom{n-s}{r-v}
```

per possible $c$. The reflection charges occur only for $s\lt2h$ and have multiplicity at most $h$. All charges have $K\le h$.

## Reducing the discrepancy to scalar bounds

Write $(m)_h=m(m-1)\cdots(m-h+1)$ in this proof. Put $N=n-M+1$. We have

```math
\frac{\binom{n-s}{d-w}\binom{n-s}{r-v}}{A_{d,r}(n)}
\le\frac{(d)_w(r)_v}{N^h}(1-s/n)^{M-h}.
\tag{S7}
```

Compare first with the same binomials at $n$, then restore the $w,v$ removed units. Use $0^0=1$. Summing the weight $`\binom hw(d)_w(r)_{h-w}`$ over $w$ gives $(M)_h$, by ordering $h$ distinct objects from the two sets. Thus the normalized discrepancy

```math
\mathcal E=
\frac{\sum_{\mu\vdash n}(B(\mu)-b_\lambda(\mu))|\chi^\nu(\mu)|}
     {f^\sigma f^\rho A_{d,r}(n)}
```

satisfies

```math
\mathcal E\le
\sum_{h=1}^M\frac{(M)_h}{N^h}
\sum_{\pi:\ 2\le \mathrm{parts}\le h,\ s\le n}
 N_h(\pi)(1-s/n)^{M-h}
 \left(1+h\mathbf1_{\{s\lt2h\}}\right).
\tag{S8}
```

Include the empty type in each inner sum. The [scalar estimates](SMALL-BOUNDS.md) prove

```math
\mathcal E+\frac23\le\frac25\min_{1\le j\le M}\frac{Q_j(n)}{\binom nj}.
\tag{S9}
```

As $P_{d,r}$ and $A_{d,r}$ have matching nonnegative expansions, the minimum is at most $`P_{d,r}(n)/A_{d,r}(n)`$. Combining (S6) and (S9) yields

```math
C_{\lambda,\nu}\ge \tfrac23 f^\sigma f^\rho A_{d,r}(n)
\ge\tfrac23 f^\lambda f^\nu.
```

For the last inequality choose the labels in the tail and fill it as a standard tableau. The first row is forced, and ignoring the column inequalities across that row can only increase the count.

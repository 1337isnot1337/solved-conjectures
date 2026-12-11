# The sharp Goodman estimate for polynomial compositions at large indices

## Theorem

Let $`f`$ be normalized univalent in the disk, $`P`$ a polynomial of degree
at most $`p`$, and $`b_m=[z^m]P(f(z))`$. For the following ranges we have

```math
 |b_n|\le\sum_{k=1}^{p}\frac{2k(n+p)!}
 {(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}\,|b_k|.
\tag{1}
```

| Degree bound | Sufficient index |
| --- | --- |
| $`p=2`$ | $`n\ge10^{17}`$ |
| $`p=3`$ | $`n\ge10^{13}`$ |
| $`p=4`$ | $`n\ge64\,000\,000`$ |
| $`p\ge5`$ | $`n\ge2000p^3`$ |

The cutoffs are uniform in both functions. Each weight is sharp in
this class, and for $`P`$ nonconstant equality requires $`f`$ to be a
rotation of $`K(z)=z/(1-z)^2`$. The case $`p=1`$ for all $`n>1`$ is the
Bieberbach theorem.

This addresses a range of the Lyzzaik–Styer determinant problem.
The [source notes](audit.md) discuss its relation to the open
Goodman conjecture for arbitrary functions of valence $`p`$.

## 1. Alternating weights

Rotate $`f`$ to make $`a_2=[z^2]f\ge0`$ real. The change
$`f(z)\mapsto e^{-i\theta}f(e^{i\theta}z)`$ is absorbed by a change of
variable in $`P`$ and a rotation of the final series. Use these notations.

```math
\begin{aligned}
u_m&=a_m/m,\qquad a_m=[z^m]f,\qquad \delta=2-a_2,
\\ K_j(N)&=[z^N]K^j=\binom{N+j-1}{2j-1},\qquad
R_j=[z^n]f^j/K_j(n),
\\ D_j&=\frac{k}{j}\binom{2j}{j-k},\qquad
\xi_j=(-1)^{j-k}[v^j](f^{-1}(v))^k/D_j.
\end{aligned}
```

The binomial coefficient in $`K_j(N)`$ is zero if $`N\lt j`$.
Throughout the proof $`1\le k\le p`$. By de Branges and the
[inverse estimate](inverse.md) all $`u_m,R_j,\xi_j`$ have modulus at most one.
For later use put $`d(z)=1-\Re z`$ on the closed unit disk and
$`L=1+2\log n`$. The [square-root estimate](root-estimate.md) and
the inverse estimate give

```math
d(u_m)\le3000 n^2 L\delta\quad(m\le n),\qquad
d(\xi_j)\le (j-k)^3\delta/2,\qquad
1-|\xi_p|\ge(p-k)\delta/(32p).
\tag{2}
```

For fixed $`k`$, put $`W_j=D_j K_j(n)`$ and

```math
C_j=\frac{n^2-j^2}{n^2-k^2}\, W_j\qquad(k\le j\le p),
\qquad C_{k-1}=0.
```

Direct cancellation gives $`W_j=C_j+C_{j-1}`$ and

```math
 \frac{W_{j-1}}{W_j}=\frac{j^2-k^2}{n^2-(j-1)^2}\qquad(j>k).
\tag{3}
```

In particular $`C_p`$ is the weight of $`|b_k|`$ in (1). The Taylor
polynomial through degree $`p`$ of $`\sum_{k=0}^p b_k(f^{-1}(v))^k`$ equals
$`P(v)`$. Substituting $`v=f(z)`$ shows that the multiplier taking $`b_k`$ to
its contribution to $`b_n`$ is

```math
 (-1)^{p-k}\sum_{j=k}^p(-1)^{p-j}W_j\xi_j R_j.
```

For $`f=K`$ the signed sum without the prefactor equals $`C_p`$ by
telescoping. One can prescribe the first $`p`$ coefficients freely by
the same Taylor polynomial construction. This proves sharpness once
the bounds are shown.

Take an arbitrary unit complex number $`\zeta`$ and let
$`F_j=d(\zeta\xi_j R_j)`$. We aim to prove

```math
 \sum_{\substack{j\lt p\\p-j\ \mathrm{odd}\\j\ge k}} W_j F_j < W_p F_p
\tag{4}
```

whenever $`k\lt p`$ and $`\delta>0`$. Indeed, after multiplying the signed
sum by $`\zeta`$ and taking real parts, the left side is the total
increase from the negative terms and the right side is the loss
in the leading positive term. For $`k=p`$, Bieberbach and convolution
suffice, with strictness for $`\delta>0`$ since some compositions of $`n`$
into $`p`$ positive parts include a part $`2`$. If $`\delta=0`$, the equality
case of the second coefficient theorem gives $`f=K`$ after normalization.

Henceforth set $`h=p-k\ge1`$ and assume $`\delta>0`$. By (2),

```math
 \delta\le (32p/h) F_p,\qquad F_p>0.
\tag{5}
```

## 2. Comparing products

For a composition $`\mathbf m=(m_1,\ldots,m_j)`$ of $`n`$ into positive
parts use the probability $`\pi_j(\mathbf m)=\prod_i m_i/K_j(n)`$. Then
$`R_j`$ is the mean of $`\prod_i u_{m_i}`$. Write $`e_m=1-|u_m|`$ and
choose a unit phase $`\eta_m`$ such that $`u_m=|u_m|\eta_m`$, arbitrarily
at zero. For any specified slot $`i`$ one has

```math
 \mathbb E_{\pi_p} e_{m_i}\le F_p
\tag{6}
```

by bounding the modulus of the entire product by that of a single
factor.

We use repeatedly

```math
 d(v_1\cdots v_l)\le l\sum_i d(v_i),\qquad |v_i|\le1.
\tag{7}
```

For unit factors this follows from twice the loss being squared
distance to $`1`$. For disk factors, take independent random unit
variables with the given means and average. There is a corresponding
comparison rule. For $`|Z|,|X|,|Y|,|H|,|J|\le1`$,

```math
 d(ZHX)\le3\left(d(ZJY)+d(H\overline J)+d(X\overline Y)\right).
\tag{8}
```

Take independent unit representatives of the five factors and
cancel the repeated unit factors before averaging.

The terms at distance at least three in (4) cost little. First
$`d(R_j)\le3000j^2 n^2 L\delta`$ by (2) and (7). Applying (8) with
$`Z=\zeta`$, $`H=\xi_j`$, $`J=\xi_p`$, $`X=R_j`$, $`Y=R_p`$ gives

```math
 F_j\le3F_p+6p^3\delta+36000p^2 n^2 L\delta
 \le 1\,200\,000\,p^3 n^2 L F_p/h .
```

Each step in (3) costs at most $`q=3ph/n^2<1/2`$. Thus even counting
both parities, the contribution of $`j\le p-3`$ divided by $`W_p F_p`$
is bounded by

```math
 2q^3\cdot1\,200\,000\,p^3 n^2 L/h
 \le 65\,000\,000\, p^8 L /n^4 .
\tag{9}
```

For $`p=2,3`$ this tail is empty.

For the term at distance one a more precise comparison is needed.
Write $`c_i=[z^i]\sqrt{f(z)/z}`$. By Robertson's inequality,
$`E_m=m-\sum_{i=0}^{m-1}|c_i|^2\ge0`$. Expanding the square gives,
for every unit $`\alpha`$,

```math
 m\,d(\overline\alpha u_m)
 =E_m+\tfrac12\sum_{i=0}^{m-1}|c_i-\alpha\overline{c_{m-1-i}}|^2 .
\tag{10}
```

In particular the sum of squares for $`\alpha=\eta_m`$ is at most
$`2m e_m`$. This identity connects the phases at different indices.

## 3. Splitting one part when $`p\ge3`$

Sample from $`\pi_{p-1}`$. Select a part $`m`$ with probability
$`(m^2-1)/S`$, where $`S=\sum_i(m_i^2-1)`$. Given it, split $`m=a+b`$ with
ordered probabilities $`6ab/(m^3-m)`$. Their sum is one. Swap the
two parts if needed so that $`a\ge b`$. This produces a composition
into $`p`$ parts.

The probability of the output is bounded pointwise by $`3\pi_p`$.
For a specified splitting slot before swapping, the ratio to $`\pi_p`$
is

```math
 \frac{6K_p(n)}{S K_{p-1}(n)}
 \le \frac{3}{2p-1},
```

since $`S\ge(n^2-(p-1)^2)/(p-1)`$. Swapping costs at most a factor two
and there are $`p-1`$ possible slots. Also, on $`a\ge2`$, the output with
$`a,b`$ changed to $`a-1,b+1`$ has subprobability bounded by $`6\pi_p`$,
because $`ab/((a-1)(b+1))\le2`$ and the change is injective at a
specified slot. In particular, applying (6) separately for each slot
before summing the bounds gives

```math
 \mathbb E(e_a+e_b)\le6F_p,\qquad
 \mathbb E[{\bf1}_{a\ge2} e_{b+1}]\le6F_p.
\tag{11}
```

We next prove the phase comparison

```math
 \mathbb E d(u_m\overline{u_a u_b})
 \le25\,\mathbb E e_m+114 n F_p+2\delta .
\tag{12}
```

For $`m=2`$ the loss is $`\delta/2`$. Otherwise $`a\ge2`$. The loss is at most
$`e_m+e_a+e_b+\tfrac12|\eta_a-\eta_m\overline{\eta_b}|^2`$. Bound the
distance by proceeding along the following six segments.

```math
\begin{aligned}
\eta_a\ &\longrightarrow c_{a-1}
  \longrightarrow \eta_m\overline{c_b}
  \longrightarrow \eta_m\overline{\eta_{b+1}}
\\ &\longrightarrow \eta_m\overline{\eta_{b+1}}c_1
 \longrightarrow \eta_m\overline{c_{b-1}}
 \longrightarrow \eta_m\overline{\eta_b}.
\end{aligned}
```

Here $`c_1=a_2/2`$ is real. Half the squared distance is at most three
times the sum of squared segment lengths. By (10), the first, third,
fifth and sixth squares are at most $`2ae_a`$, $`2(b+1)e_{b+1}`$,
$`2(b+1)e_{b+1}`$ and $`2be_b`$, respectively. The fourth is at most
$`\delta/2`$. For the second square average over the split of $`m`$.
Each possible $`a`$ has conditional probability at most $`4/m`$, because
$`12ab/(m^3-m)\le4/m`$. Hence the mean of this square given $`m`$ is at
most $`8e_m`$ by (10). Combining with (11) proves (12), using
$`6(1+6n)+72n\le114n`$.

In (8) take $`Z`$ to be $`\zeta`$ times the product on the unchanged parts,
$`H=\xi_{p-1}`$, $`J=\xi_p`$, $`X=u_m`$, $`Y=u_a u_b`$. The first term on
the right averages to at most $`3F_p`$ by the output probability bound.
The second is at most $`2p^3\delta`$ by (2) and (7). Thus

```math
 F_{p-1}\le 360 n F_p+9p^3\delta+75\,\mathbb E e_m .
\tag{13}
```

### The selected part

For the selected part, discard its selection probability and sum
over the $`p-1`$ original slots. For a fixed slot the probability of
$`m`$ in the original composition is $`m K_{p-2}(n-m)/K_{p-1}(n)`$.
Put $`\ell=n-m`$.

If $`\ell\ge\sqrt n`$, the ratio of this probability to the corresponding
one for $`\pi_p`$ is

```math
 \frac{K_p(n)}{K_{p-1}(n)}
 \frac{K_{p-2}(\ell)}{K_{p-1}(\ell)}
 \le\frac{n^2}{\ell^2-(p-2)^2}\le2n .
```

For $`\ell<\sqrt n`$, use the product
$`K_j(x)=x\prod_{r=1}^{j-1}(x^2-r^2)/(2j-1)!`$ at integral $`x\ge j`$.
It gives
$`K_{p-2}(\ell)/K_{p-2}(n)\le(\ell/n)^{2p-5}`$, also valid when
$`\ell\lt p-2`$ by vanishing. Moreover
$`K_{p-2}(n)/K_{p-1}(n)\le5p^2/n^2`$. Summing over at most $`\sqrt n`$
values and using $`m\le n`$, this range has probability at most
$`5p^2 n^{-(p-2)}`$ per slot. With (2) and (6) this proves

```math
 \mathbb E e_m\le 2pn F_p+15000p^3 n^{4-p} L\delta .
\tag{14}
```

Combining (3), (5), (13) and (14) now gives

```math
 \frac{W_{p-1}F_{p-1}}{W_p F_p}
 \le\frac{810p^3}{n}+\frac{864p^5}{n^2}
            +\frac{108\,000\,000\, p^5 L}{n^{p-2}} .
\tag{15}
```

Here $`3(360+150p)ph\le810p^3`$ for $`p\ge3`$.

## 4. The endpoint $`p=2`$, $`k=1`$

Here $`R_1=u_n`$, $`\xi_1=1`$, $`\xi_2=a_2/2\in[0,1]`$. Put $`F=F_2`$ and
$`M=\lfloor\sqrt n\rfloor`$. We have $`\delta\le2F`$. By (2) and (7),
$`d(R_2)\le12000 n^2 L\delta`$. Since $`\xi_2`$ is real,
$`d(\xi_2 R_2)\le\delta/2+d(R_2)`$. Applying (7) to independent unit
representatives as in (8) gives

```math
 d(\zeta)\le2F+2d(\xi_2R_2)\le50000 n^2 L F .
```

The ordered pair $`a+b=n`$ has weight $`ab/K_2(n)`$. Therefore
$`\sum_{a+b=n}ab\,e_a\le K_2(n)F`$ over positive pairs, and
$`K_2(n)=n(n^2-1)/6`$. In particular
$`E_{n-M}/n\le e_{n-M}\le n^{3/2}F`$ by (10), since
$`M\ge\sqrt n/2`$ and $`n-M\ge n/2`$. Also $`1-|c_i|^2\le2(1-\Re c_i)`$.
Using (1) of the [square-root estimate](root-estimate.md) on the last
$`M`$ indices gives

```math
 E_n/n\le n^{3/2}F+2800 M n L\delta\le5601 n^{3/2} L F .
```

Use (10) for $`m=n`$, $`\alpha=\overline\zeta`$. In its sum write
$`i=a-1`$, $`b=n-a`$, now allowing $`b=0`$. For $`a\lt M`$ or $`b\lt M`$ use (1)
of the square-root estimate to obtain

```math
 |c_{a-1}-\overline\zeta\,\overline{c_b}|^2
 \le3(2n^2 L\delta+2d(\zeta))\le301000 n^2 L F .
```

There are at most $`2M`$ such terms. For $`a,b\ge M`$ use the six
segments connecting these successive points,

```math
\begin{aligned}
 c_{a-1},\quad \eta_a,\quad\overline\zeta\,\overline{\eta_b},\quad
 \overline\zeta\,\overline{c_{b-1}},\quad
 \overline\zeta\,\overline{\eta_{b+1}}c_1,\quad
 \overline\zeta\,\overline{\eta_{b+1}},\quad
 \overline\zeta\,\overline{c_b}.
\end{aligned}
```

The second segment has squared length at most
$`4d(\zeta\xi_2 u_a u_b)`$, since $`1-\Re v\le 2(1-t\Re v)`$ for
$`|v|=1`$, $`0\le t\le1`$. By (10) the other five squares sum to at most

```math
 2ae_a+2be_b+4(b+1)e_{b+1}+\delta/2.
```

On this range the sum of $`ae_a`$ or of $`be_b`$ is at most
$`K_2(n)F/M`$. For $`(b+1)e_{b+1}`$ the bound is $`2K_2(n)F/M`$, by the
change to $`a-1,b+1`$. The sum of $`d(\zeta\xi_2 u_a u_b)`$ is at most
$`K_2(n)F/M^2`$. The entire middle contribution to (10) after division
by $`n`$ is therefore at most

```math
 \frac3n\left(\frac{12K_2(n)F}M+\frac{4K_2(n)F}{M^2}
       +n\delta/2\right)\le20 n^{3/2}F .
```

Together these estimates yield $`F_1\le400000 n^{3/2}L F`$, so

```math
 \frac{W_1 F_1}{W_2 F_2}\le\frac{1\,600\,000\,L}{\sqrt n}.
\tag{16}
```

## 5. Checking the cutoffs

Each upper bound in (9), (15) and (16) decreases with $`n`$ on its
stated range. At the cutoffs for $`p=2,3,4`$ use $`L<80,61,38`$,
respectively. The totals are less than $`0.41,0.17,0.003`$, respectively,
with (9) needed only for $`p=4`$ in these three checks.

For $`p\ge5`$, substitute $`n=2000p^3`$ and use $`n^{p-2}\ge n^3`$.
The bounds (9) and (15) sum to at most

```math
 \frac{810}{2000}
 +\frac{864}{2000^2 p}
 +\left(\frac{108\,000\,000}{2000^3}
       +\frac{65\,000\,000}{2000^4}\right)
       \frac{1+2\log(2000p^3)}{p^4}.
```

This is decreasing in $`p`$ and below $`0.41`$ at $`p=5`$. Thus (4)
holds in every stated range. The [exact arithmetic checks](check_bounds.py)
cover the last comparisons and some finite identities used above.

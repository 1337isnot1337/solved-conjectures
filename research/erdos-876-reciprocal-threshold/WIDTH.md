# Varying the group size across a discrete continuation

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

For a finite set $`B\subseteq\{0,\ldots,S\}`$ containing $`0,S`$, write $`R_B(S+1)`$ for the supremum of the reciprocal sum of a set of integers above $`S`$ in which no term is a sum of distinct smaller terms plus an element of $`B`$. Write $`H_B`$ for the limit of the same supremum as the minimum allowed term goes to infinity. The [nonattainment test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md) requires equality of these quantities for the subset sums $`B`$ of an escaping finite prefix.

Suppose $`[D,S-D]\cap\mathbb Z\subseteq B`$ for an integer $`D`$ with $`1\le D\le S/3`$. As in the [central interval estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CENTRAL.md), take the largest size $`k`$ of a set in $`\{0,\ldots,D-1\}`$ avoiding all positive differences in $`B`$. This time use the smallest diameter $`w_j`$ at **each** size $`1\le j\le k`$. Define
```math
 \ell=\log S,\quad
 a_j=\log\frac{S}{\max(k,w_j)},\quad
 U=\sum_{j=1}^k a_j,\quad
 M=\max_{1\le m\le k}\left(2m a_m-\sum_{j=1}^m a_j\right).
```

**Theorem.** For $`S\ge8`$,
```math
 \begin{aligned}
 S H_B &\le \frac{S}{S-D}U+3k,
 \\ S R_B(S+1)&\ge U+M-k(\log k+2\log\ell+8),
 \\ M&\ge \max\left(a_1,\frac{k a_k^2}{a_1}\right).
 \end{aligned}
 \tag{1}
```
One consequence is $`R_B(S+1)>H_B`$ eventually in each of the following families as $`S\to\infty`$.

* If $`D=S^{\beta+o(1)}`$, $`k=S^{\eta+o(1)}`$, it suffices that $`\beta\lt1`$ and
```math
 (1-\beta)^2>\eta(1-\eta).
 \tag{2}
```
In particular the exponent of $`D`$ may be any fixed number below 1 if $`k=S^{o(1)}`$.
* For bounded $`k`$ it suffices that $`\limsup (k+1)D/S\lt1`$.

These conditions allow gaps well beyond the square root of $`S`$. They do not settle the question for all finite prefixes.

## 1. A volume bound from a single pair

Normalize a nonempty pattern in the [interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md) to start at 1. At time $`x`$ let $`Y_x`$ be the periodic set of active integers and $`f(x)`$ its density. An active difference between $`D`$ and $`S-D`$ is impossible within a row $`Y_x`$. Group consecutive sites at gaps less than $`D`$. A group has diameter less than $`D`$, since the first partial span reaching $`D`$ would be at most $`2D-2\le S-D`$. Different groups have gap greater than $`S-D`$. In particular the groups have size at most $`k`$.

Let $`u`$ be the supremum of the ratio of a group's diameter to its time and put $`u=0`$ if there are no nonsingleton groups. For $`u>0`$ we claim
```math
 \int f(x)\,dx\le\frac{3k}{u}.
 \tag{3}
```
Indeed fix a time $`t`$ with sites $`v-w,v`$ in a group at positive distance $`w`$. Put $`h=\lceil2D/w\rceil`$. At times $`x+iht`$, $`i\ge0`$, subtract $`ihv`$ from the active sites to get rows $`Z_i`$. For $`i\lt j`$, a difference from $`Z_j-Z_i`$ cannot belong to
```math
 \bigcup_{l=0}^{(j-i)h} (B-lw).
```
Otherwise a site in the later row would be obtained by taking one from the earlier row, adding $`(j-i)h`$ sites of time $`t`$ with $`l`$ of them equal to $`v-w`$, and adding a remainder. Repetitions in the pattern exclusion are essential here.

The union contains every integer in $`[-D,D]`$. In fact the translates of $`[D,S-D]\cap\mathbb Z`$ overlap or touch since $`w\lt D\le S-2D`$, and $`hw\ge2D`$. Mark the $`D`$ sites starting at the first site of each group of each translated row. The marked intervals are disjoint within and between rows. Each group held at most $`k`$ original sites. Counting per period gives
```math
 \sum_{i\ge0} f(x+iht)\le k/D.
```
Integrate over $`0\le x\lt ht`$ to get $`\int f\le kht/D\le3kt/w`$. Taking the supremum of $`w/t`$ proves (3).

Set $`X=S/\max(k,u)`$. By (3) and the [ordinary volume bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/WINDOW.md) $`\int f\le1`$, the weight above $`X`$ is at most $`3k/S`$. Up to $`X`$ use
```math
 f(x)\le\frac1{S-D}\sum_{j=1}^k 1_{\{w_j\le ux\}}.
```
Indeed each group of at least $`j`$ sites gives a subset of size $`j`$ of diameter at most $`ux`$, and group density is at most $`1/(S-D)`$. For $`u>0`$, the integral of the $`j`$th indicator against $`dx/x`$ on $`[1,X]`$ is at most $`a_j`$, since $`X\le S/k`$ and $`Xu\le S`$. For $`u=0`$ only $`j=1`$ contributes. This proves the first inequality of (1) by taking the supremum over patterns.

## 2. Large groups first

Choose $`1\le m\le k`$. For each $`i`$ take $`E_i\subseteq[0,w_i]\cap\mathbb Z`$ attaining $`w_i`$ and put
```math
 F_i=w_i+1+E_i,\qquad c_i=2w_i+1.
```
Let
```math
 Q=S+\lceil S/\ell\rceil,\qquad
 A=\frac S{16 k\ell^2},\qquad
 J=\left\lfloor\frac{S^2}{8m c_m^2\ell^2}\right\rfloor .
```
For $`1\le j\le J`$ take a group of terms
```math
 jQ+F_{n_j},\qquad
 n_j=\max\big(\{m\}\cup\{i:m\lt i\le k,\ j(w_i+1)\le A\}\big).
 \tag{4}
```
The sizes $`n_j`$ and widths $`w_{n_j}`$ are nonincreasing. The first groups can be larger because all their offsets together will be small. In later groups we use distinctness to bound how many offsets can contribute.

Suppose a target in group $`j_0`$ is a sum of distinct smaller terms and a remainder. The sum of the group indices of the inputs is at most $`j_0`$ since every offset is positive and below $`Q`$. Over all groups with $`n_j>m`$, the sum of **all** offsets is at most
```math
 \sum_{1\le j\le A}\frac{2k A}{j}\le 2kA(1+\ell)\le\frac S{4\ell}.
```
If there are $`t`$ summands from the groups of size $`m`$, their indices sum to at least $`\sum_{i=1}^t\lceil i/m\rceil\ge t^2/(2m)`$. Thus $`t c_m\le S/(2\ell)`$ since $`j_0\le J`$. All offsets together with the remainder therefore sum to less than $`Q`$. In particular the indices sum to $`j_0`$ exactly.

With one input, the same group must supply both terms, impossible by the differences in $`E_{n_{j_0}}`$. With two or more inputs, each input offset is at least $`w_{n_{j_0}}+1`$ by monotonicity. Two already exceed the largest target offset. The empty sum is too small. This proves legality.

## 3. The weight of the construction

The first $`m`$ sites per group occur $`J`$ times each, where the sites in each group are counted in increasing order. For $`m\lt i\le k`$, the $`i`$th site occurs $`\min(J,\lfloor A/(w_i+1)\rfloor)`$ times, starting with group 1. In fact
```math
 J+1>\frac{S^2}{8m c_m^2\ell^2}\ge\frac{A}{w_m+1}.
```
The last comparison follows from $`c_m\le2(w_m+1)`$, $`w_m+1\le D`$ and $`S\ge3D`$. Thus the number $`L_i`$ of occurrences satisfies
```math
 \begin{aligned}
 \log(L_i+1)&\ge 2a_m-\log m-2\log\ell-\log72 &&(i\le m),
 \\ \log(L_i+1)&\ge a_i-\log k-2\log\ell-\log32 &&(i>m).
 \end{aligned}
```
We used $`c_m\le3\max(k,w_m)`$ and $`w_i+1\le2\max(k,w_i)`$.

Each site contributes at least $`\sum_{j=1}^{L_i}1/(j+1)\ge\log(L_i+1)-1`$ to the weight multiplied by $`Q`$. Therefore
```math
 Q R_B(S+1)
 \ge 2m a_m+\sum_{i>m} a_i-k(\log k+2\log\ell+\log72+1).
```
Multiplying by $`S/Q`$ costs at most $`2k\ell(1/\ell+1/S)`$ on the positive terms, since each $`a_i\le\ell`$. For $`S\ge8`$ we have $`\log72+1+2+2\ell/S\lt8`$. Maximizing over $`m`$ gives (1).

## 4. Comparing the widths

Write $`F(x)`$ for the piecewise linear interpolation of the partial sums of the $`a_j`$ at $`0,\ldots,k`$, starting at zero. On $`m-1\lt x\lt m`$ we have
```math
 2x F'(x)-F(x)\le2m a_m-F(m)\le M .
```
Consequently $`(F(x)+M)/\sqrt x`$ is nonincreasing. Also $`M\ge a_1`$ by taking $`m=1`$, and $`M\le k a_1`$ because $`F(m)\ge m a_m`$. Take $`x=M/a_1`$. Since $`F(x)\le a_1 x`$, we obtain
```math
 2k a_k\le F(k)+M\le 2\sqrt{k a_1 M}.
```
This proves the remaining bound of (1).

For (2), $`D=o(S)`$, $`a_1=(1-\eta+o(1))\ell`$ and $`a_k\ge(1-\beta+o(1))\ell`$. Thus (1) gives
```math
 \frac S{k\ell}\big(R_B(S+1)-H_B\big)
 \ge\frac{(1-\beta)^2}{1-\eta}-\eta-o(1),
```
which is positive eventually. For bounded $`k`$ use $`M\ge a_1`$ and $`U\le k a_1`$ directly. The leading difference is at least $`a_1(1-kD/(S-D))`$, with only $`O_k(\log\ell)`$ left to pay. This proves the second consequence.

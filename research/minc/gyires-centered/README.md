# Gyires's inequality up to second singular value one half

**Theorem.** Let $A$ be a real nonnegative doubly stochastic matrix of order $n$, $J$ the matrix of entries $1/n$, and $`d_n=n!/n^n`$. If $`\|A-J\|_{\mathrm{op}}\le 1/2`$, then
```math
 d_n \max\{\mathop{\mathrm{per}}(AA^T),\mathop{\mathrm{per}}(A^TA)\}
     \le \mathop{\mathrm{per}}(A)^2,
 \tag{1}
```
with equality precisely at $A=J$. For $`n\ge2`$ the norm in the hypothesis is the second singular value of $A$. There is no condition on its rank or support.

This proves [Gyires's permanent ratio conjecture, Minc 20](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14) in this range. Indeed $`\mathop{\mathrm{per}}(A^2)`$ is at most the geometric mean of the two Gram permanents by Cauchy–Schwarz applied to the products of the row forms of $A$ and $A^T$ in the Fischer inner product. Equivalently, take expectations of those products on a vector of independent standard complex Gaussians, conjugating the second product. The pairing formula gives $`\mathop{\mathrm{per}}(A^2)`$ as their inner product and the two Gram permanents as the squared norms. Thus
```math
 4\mathop{\mathrm{per}}(A)^2
 \ge d_n\left(\mathop{\mathrm{per}}(AA^T)
           +\mathop{\mathrm{per}}(A^TA)+2\mathop{\mathrm{per}}(A^2)\right)
```
with the same equality case. The unrestricted conjecture remains open.

[Gaussian trace estimate](TRACE.md) · [Sources, verification and scope](AUDIT.md)

## Outline

The [trace estimate](TRACE.md) bounds the Gram permanent in terms of the total squared deviation from $J$ and the operator norm. To bound the original permanent from below, a multicolumn inequality first rules out large total deviation. A cut from the signs of a singular vector then suffices unless that vector is highly concentrated. In this last case we apply the same multicolumn inequality to the largest coordinates.

The flat case, including order one, is immediate. Assume $`A\ne J`$ and set
```math
 B=A-J,\quad q=\|B\|_{\mathrm{op}}^2,\quad Y=\|B\|_F^2,\quad
 D=2\log\frac{\mathop{\mathrm{per}} A}{d_n}.
```
Here $`0\lt q\le 1/4`$ and $Y\ge q$. Suppose (1) fails or is an equality. Transpose $A$ if necessary so that the larger Gram permanent is that of $AA^T$. Apply the trace estimate to $`T=BB^T=AA^T-J`$. We get
```math
 D\le\log\frac{\mathop{\mathrm{per}}(AA^T)}{d_n}
 \le\frac{n}{n-1}\frac{Y}{q}L(q)
 \lt c qY,\qquad c=\frac{731}{1000}\frac{n}{n-1}.
 \tag{2}
```
Indeed $`L(q)/q^2`$ is increasing by its power series and $`16L(1/4)\lt731/1000`$.

## Two lower bounds

For a set $K$ of $k$ columns, $`1\le k\lt n`$, we use the [multicolumn inequality, Lemma 1](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/minc/nov20-independent/inequalities/explicit_eventual_zero_diagonal.md). It follows from [Lelarge, Theorem 4](https://arxiv.org/pdf/1507.04739v2#page=6) at the maximum matching size and the [coefficient-capacity bound of Gurvits](https://arxiv.org/pdf/2609.29262v1#page=3). It states
```math
 \mathop{\mathrm{per}} A\ge d_{n-k}
       \prod_{j\in K}\prod_i (1-A_{ij})^{1-A_{ij}} ,
 \tag{3}
```
with the continuous convention at one. In particular for $k=1$ the function $`(1-x)\log(1-x)`$ has second derivative at least one. Subtract the tangent at $1/n$ and use the column sum to get $`D\ge \|B_{\cdot j}\|^2`$ for each column $j$. Thus $`D\ge Y/n`$. By (2) this excludes $`n\le4`$.

The second bound, [the cut estimate and its entropy proof](https://github.com/1337isnot1337/solved-conjectures/blob/d3b5a6f6f3058a288796c55f69872a8cebd8c1e4/research/minc/gyires-entropy/cut.md#entropy-derivation-of-4), holds for every such $K$:
```math
 D\ge \frac{n-1}{k(n-k)}\|B\mathbf1_K\|^2
 \ge \frac{(n-1)q}{k(n-k)}
       \left(\sum_{j\in K}u_j\right)^2 .
 \tag{4}
```
Here $u$ is a unit right singular vector of $B$ for $`\sqrt q`$. It has sum zero. The second inequality is projection on the corresponding left singular vector.

## The trace must be small

Write $`R(t)=-t-\log(1-t)`$ for $`0\le t\lt1`$. For $t=k/n$, (3) gives
```math
 D\ge \sum_{j\in K}\|B_{\cdot j}\|^2-R(t)
       +\frac13\sum_{j\in K}\sum_i A_{ij}^3 .
 \tag{5}
```
To see this, use $`2(1-x)\log(1-x)\ge-2x+x^2+x^3/3`$ on the unit interval. Also $`2\log(d_{n-k}/d_n)\ge2k+\log(1-t)`$, because $`m+\log d_m-(\log m)/2`$ decreases with $m$, by $`(m+1/2)\log(1+1/m)\gt1`$.

Average (5) over all sets of size $k$. Cauchy–Schwarz gives $`\sum_{ij}A_{ij}^3\ge(1+Y)^2/n`$. Hence
```math
 D\ge tY-R(t)+\frac{t}{3n}(1+Y)^2 .
 \tag{6}
```
For $t=1/3$ interpolate the bounds at the two adjacent grid points. Since $`n\ge5`$, $`R''(t)=(1-t)^{-2}\lt5`$ throughout that interval. Linear interpolation on an interval of length $1/n$ overestimates $R$ by at most $`5/(8n^2)`$ by the second derivative bound. We obtain
```math
 D\ge \frac{Y}{3}-R(1/3)+\frac{(1+Y)^2}{9n}-\frac{5}{8n^2}.
```
At $Y=1/2$ the right side is strictly above $c/8$. In fact $`1/2-\log(3/2)\gt731/8000`$ and $`1/4-5/(8n)\ge1/8\gt c/8`$. As a function of $Y$ this lower bound has slope greater than $1/3$, whereas (2) has slope at most $c/4\lt1/3$. It follows that
```math
 Y\lt1/2.
 \tag{7}
```

## Orders five through fifteen

Sort the coordinates of $u$ in decreasing order. Apply (4) to each prefix. Set $`b_i=\sqrt{i(1-i/n)}`$ for $`0\le i\le n`$. Since $u$ has sum zero, summation by parts followed by Cauchy–Schwarz gives
```math
 \begin{aligned}
 1&=\sum_{i=1}^{n-1}(u_i-u_{i+1})\sum_{j\le i}u_j
 \\ &\le \sqrt{\frac{nD}{(n-1)q}}\sum_{i=1}^n u_i(b_i-b_{i-1})
 \\ &\le \sqrt{\frac{nD}{(n-1)q}}\left(\sum_{i=1}^n(b_i-b_{i-1})^2\right)^{1/2}.
 \end{aligned}
```
For $`b(x)=\sqrt{x(1-x/n)}`$, bound each interior squared difference by the integral of $`b'(x)^2`$ on its unit interval. Including the two endpoint terms, this gives
```math
 \sum_{i=1}^n(b_i-b_{i-1})^2
 \le 2(1-1/n)+\int_1^{n-1}
      \left(\frac{1}{4x}+\frac{1}{4(n-x)}-\frac1n\right)\,dx
 =1+\frac12\log(n-1).
```
But for $`5\le n\le15`$,
```math
 (1-1/n)^2\gt\frac{731}{2000}\left(1+\frac12\log(n-1)\right).
```
Indeed the difference has its minimum at an endpoint, since $`(x-1)^2/x^3`$ is decreasing there and the sign of the derivative is the sign of $`2(x-1)^2/x^3-731/4000`$. Check the endpoints using $`\log4\lt1.4`$ and $`\log14\lt2.64`$. This contradicts $D\lt c q/2$ from (2) and (7).

## Orders at least sixteen

Here $c\lt0.78$. In (5), take the columns in decreasing order of $`|u_j|`$ and write $s(t)$ for the sum of $u_j^2$ over the first $tn$ columns, with linear interpolation for a fractional last column. We claim that for all $`0\le t\le1/3`$,
```math
 D\ge q s(t)-R(t),\qquad D\ge tY-R(t).
 \tag{8}
```
On the first grid interval these follow from $`D\ge\max_j\|B_{\cdot j}\|^2`$ and $`\|B_{\cdot j}\|^2\ge q u_j^2`$. On later intervals linearly interpolate (5) and (6), keeping at least $t/(3n)$ from the cubes since every column has cube sum at least $1/n^2$. For $`1/n\le t\le2/n`$ the interpolation error in $R$ is at most $`2/(8n^2)`$, and for $`2/n\le t\le1/3`$ it is at most $`3/(8n^2)`$, by the corresponding bounds on $R''$ on each grid interval. Both errors are at most $t/(3n)$. This proves (8).

Use $`t=Y/(1+Y)`$ in the second inequality, allowed by (7). Then
```math
 D\ge Y-\log(1+Y)\ge \frac38Y^2.
```
The last ratio to $Y^2$ is bounded below by $`\int_0^1 x/(1+x/2)\,dx\gt3/8`$. Consequently (2) gives
```math
 D\lt\frac83 c^2 q^2\lt1.63 q^2,\qquad D\lt0.39q .
 \tag{9}
```
Use $t=q$ in the first inequality in (8). The power series of $R$ gives $`R(q)/q^2\le16R(1/4)\lt0.61`$. Hence
```math
 s(q)\le\frac{D+R(q)}q\lt0.39+0.61q\lt0.55.
```

Take a threshold $a\gt0$ for the top fraction $q$ of the numbers $`\sqrt n\,|u_j|`$. Such a positive threshold exists since $s(q)\lt1$. In the top fraction these numbers are at least $a$. In the rest each is at least its square divided by $a$. This applies with a split of the threshold entry if necessary. Therefore
```math
 \frac{\|u\|_1}{\sqrt n}
 \ge q a+\frac{1-s(q)}a\ge2\sqrt{q(1-s(q))}.
```
Take in (4) the strictly positive coordinates of $u$, whose sum is half its one-norm. Since $`k(n-k)\le n^2/4`$,
```math
 D\ge\left(1-\frac1n\right)q\frac{\|u\|_1^2}{n}
 \gt\frac{15}{16}\cdot4\cdot0.45\,q^2\gt1.63 q^2.
```
This contradicts (9) and completes the proof.

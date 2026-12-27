# The remaining tilts

**Proposed computer-assisted theorem towards [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24).** Use [the shifted polynomial](PROOF.md) $`F(q)=\sum_{k=0}^D f_kq^k`$ of a straight shape $`\lambda\vdash n`$. Let $`L`$ be the longer of the first row and the first column, and $`m=n-L`$. If $`\lambda`$ is not a rectangle and

```math
 n\ge81,\qquad m\ge27,\qquad L\lt4m,
```

then $`f_{k-1}\le f_k`$ for every $`1\le k\le\lfloor D/2\rfloor`$.

Let $`t\gt0`$ be the tilt with mean $`K=k-1/2`$ and $`s=nt`$. By [the initial interval](EARLY.md) we may assume $`k\gt n/2`$, so $`K\ge n/2`$. By [the wider middle interval](BAND.md) we may assume $`s\ge5`$. We have $`m\gt n/5`$. The [long lines](LONG-LINE.md) with $`L\ge4m`$ are done already.

The plan is to bound the Fourier integral for the sign of $`f_k-f_{k-1}`$ by a linear program in the numbers

```math
 N(v)=\#\{h\in\lambda:h\le v\}.
```

Every bound used is monotone in $`n`$, so one calculation at a given tilt covers all sizes.

## 1. Kernels

For $`u\gt0`$, $`z\ge0`$ put

```math
\begin{aligned}
 f_1(u)&=\frac{u}{e^u-1},&
 f_j(u)&=u^j\sum_{\ell\ge1}\ell^{j-1}e^{-\ell u}\quad(j\ge2),\\
 R(u,z)&=\tfrac12\log\left(1+\frac{\sin^2(uz/2)}{\sinh^2(u/2)}\right),&
 \mathcal D(u,z)&=\tfrac12z^2f_2(u)-R(u,z),\\
 X(u,z)&=\sum_{\ell\ge1}\frac{e^{-\ell u}}{\ell}(\ell uz-\sin(\ell uz)).
\end{aligned}
```

Expanding the logarithm gives $`\mathcal D=\sum_\ell e^{-\ell u}G(\ell uz)/\ell`$ with $`G(x)=x^2/2-1+\cos x\ge0`$. For a function $`\psi`$ on the positive integers write

```math
 M(\psi)=\sum_{h\in\lambda}\psi(h)-\sum_{j=1}^n\psi(j).
```

Put $`\theta=zt`$ and let $`\phi`$ be the centered characteristic function of the tilted law. The hook formula gives $`\phi(\theta)=e^{-\Gamma-\mathrm i\Psi}`$ with

```math
 \Gamma=M(R(\cdot\,t,z))=\tfrac12z^2E-M(\mathcal D),\quad
 \Psi=M(X(\cdot\,t,z)),\quad
 E=M(f_2(\cdot\,t)),\quad
 tK=M(f_1(\cdot\,t)).
 \tag{T1}
```

Here $`E=t^2V`$ for the variance $`V`$. By [the half-step integral (R2)](RECTANGLES.md) it suffices to prove positivity of

```math
 \mathcal I=\sqrt{\frac{2E}\pi}\int_0^{\pi/t}
 e^{-\Gamma}\left(\cos\tfrac\theta2\cos\Psi
 -\coth\tfrac t2\sin\tfrac\theta2\sin\Psi\right)dz .
 \tag{T2}
```

The bracket has absolute value at most $`(1+\sin^2(\theta/2)/\sinh^2(t/2))^{1/2}\le(1+z^2)^{1/2}`$.

We use the following elementary bounds. With $`c=\frac u2\coth\frac u2`$ we have $`f_3=2cf_2`$, $`f_4=f_2(u^2+6f_2)`$ and $`f_5=2cf_2(u^2+12f_2)`$. The functions $`f_1,f_2,f_3`$ decrease. For $`f_3`$, with $`x=u/2`$ this is $`3(\coth x-1/x)\ge\tanh x`$. The functions $`f_4,f_5`$ stay below $`6.0434`$ and $`24.846`$, and they decrease from $`2.2`$ and $`3.8`$ on respectively. [Interval evaluation](check_kernels.cpp) proves this for $`u\le j`$. For $`u\ge j`$ the inequality $`f_{j+1}\ge jf_j`$, equivalent to $`f_j'\le0`$, holds termwise. The programs use the corresponding decreasing majorants. Both $`\mathcal D`$ and $`X`$ increase in $`z`$ and

```math
\begin{gathered}
 0\le\mathcal D\le\frac{z^4f_4}{24},\qquad 0\le X\le\frac{z^3f_3}6,\\
 |u\partial_u\mathcal D|\le\min\left(z^4\max(\tfrac{f_5}{24},\tfrac{f_4}6),
     z^2\max(f_2,\tfrac{f_3}2)\right),\\
 |u\partial_uX|\le\min\left(z^3\max(\tfrac{f_4}6,\tfrac{f_3}2),2z\max(f_2,f_1)\right).
\end{gathered}
 \tag{T3}
```

These follow termwise from $`0\le G\le\min(x^4/24,x^2/2)`$, $`0\le x-\sin x\le\min(x^3/6,2x)`$ and $`0\le1-\cos x\le\min(x^2/2,2)`$. Also $`\mathcal D/z^4`$ and $`X/z^3`$ decrease in $`z`$. Both claims reduce to $`3\sin x\le x(2+\cos x)`$.

## 2. Hook counts

A finite set $`G`$ of positive integers is a **gap set** if its complement in $`\{0,1,\ldots\}`$ is closed under addition. Write $`|G|`$ for its size, $`g(u)=|G\cap[1,u]|`$, and $`H(G)`$ for the number of cells with hook length in $`G`$. [We know](EARLY.md) that $`H(G)\ge g(n)`$ for every diagram with $`n`$ cells.

### Growth

For all $`v\ge1`$,

```math
 N(v+1)\le\frac{v+2}vN(v).
 \tag{H1}
```

Let $`a_h`$ be the number of hooks of length $`h`$. Encode the boundary as a word in the letters for columns and rows. A hook of length $`h`$ is a column letter followed $`h`$ places later by a row letter. Given one of length $`h+h'`$, look at the letter $`h`$ places after its start. A row letter gives a hook of length $`h`$ with the same start, a column letter one of length $`h'`$ with the same end. Thus $`a_{h+h'}\le a_h+a_{h'}`$, and summing over $`h+h'=v+1`$ gives $`va_{v+1}\le2N(v)`$.

### Intervals

For $`1\le v\le n`$,

```math
 N(v)\ge\min(2v-1,\,v+m,\,n/2).
 \tag{H2}
```

Let $`W`$ be the largest hook length, so the boundary word occupies places $`0,\ldots,W`$, starts with a column letter and ends with a row letter. If $`W\le v`$ then $`N(v)=n`$.

**Suppose $`v\lt W\le2v`$.** We inject the pairs at distance greater than $`v`$ into those at distance at most $`v`$. A long pair starts at some $`i`$ and ends at $`v+1+j`$ with $`0\le i\le j\lt W-v`$. If $`i\lt j`$ look at places $`j`$ and $`v+1+i`$. If $`j`$ is a row letter use the pair $`(i,j)`$. Otherwise use $`(j,v+1+i)`$ if $`v+1+i`$ is a row letter, and $`(v+1+i,v+1+j)`$ if not. All are short, and $`\{i,j\}`$ can be recovered. If $`i=j`$ use the fixed place $`c=v`$, which lies in $`[W-v,v]`$. A row letter there gives $`(i,c)`$ and a column letter gives $`(c,v+1+i)`$, both short and different from the earlier ones. Thus at least half of all hooks are short.

**Suppose $`W\gt2v`$ and no $`v`$ consecutive letters agree.** For each place $`p\in[1,v]`$ take the pair $`(0,p)`$ if $`p`$ is a row letter, and otherwise $`p`$ with the next row letter. For each $`p\in[W-v,W-1]`$ take $`(p,W)`$ if $`p`$ is a column letter and otherwise $`p`$ with the previous column letter. All of these are at distance at most $`v`$, and each list has $`v`$ different pairs. A common pair must be a column letter $`x\le v`$ followed immediately by a row letter at $`x+1\ge W-v\ge v+1`$, since any other coincidence would need a place that is at most $`v`$ and at least $`W-v`$. So $`x=v`$ and there is at most one. This gives $`2v-1`$ pairs.

**Suppose $`v`$ consecutive letters agree.** After transposition row $`i`$ exceeds row $`i+1`$ by at least $`v`$. It contains the hooks $`1,\ldots,v`$. If $`i\gt1`$, the integers missing from the hooks of row $`i-1`$ are $`\lambda_{i-1}+l-\lambda_{i-1+l}`$ for $`l\ge1`$, and only the first can be at most $`v`$. This gives $`2v-1`$ hooks. If $`i=1`$ the diagram below the first row has at least $`m`$ cells and at least $`\min(v,m)`$ hooks at most $`v`$, by $`H(G)\ge g(n)`$ for the interval $`G=[1,v]`$. This proves (H2).

### Two copies of a gap set

Let $`G`$ be a gap set with largest element $`q`$.

```math
 \text{If } n\ge18q \text{ and } m\ge q, \text{ then } H(G)\ge2|G|-1 .
 \tag{H3}
```

First, $`\#([1,u]\setminus G)\le u/2`$ for $`1\le u\le q`$. If $`u\in G`$, the pairs $`x,u-x`$ each meet $`G`$. Otherwise let $`u'\in G`$ be the first gap after $`u`$. The count through $`u'`$ is at most $`(u'-1)/2`$ and we remove the $`u'-u-1`$ nongaps after $`u`$. Thus $`g(u)\ge u/2`$.

Consider the lattice points $`(a,w)`$ on the boundary path from the upper right to the lower left. The cells in rows below $`a`$ and the cells in columns to the right of $`w`$ form two disjoint diagrams with the same hooks as in $`\lambda`$. If both have at least $`q`$ cells at some point, $`H(G)\ge2|G|`$. Otherwise call a point valid if both have at most $`q-1`$ cells. The number below starts at $`n`$ and decreases only on vertical steps, the number to the right increases to $`n`$ only on horizontal steps. So valid points exist and are consecutive. The first follows a vertical step and the last precedes a horizontal one. Since $`m\ge q`$, a valid point has $`a,w\ge2`$.

**A valid point with $`\max(a,w)\ge q`$.** Transpose so that $`w\ge q`$. Let $`\beta`$ be the diagram below row $`a`$ and let $`r_0\lt r_1`$ be $`\lambda_a-w`$ and $`\lambda_{a-1}-w+1`$. By first-row cancellation the integers missing from the hooks of row $`a`$ are $`w+r_0+l-\beta_l`$, $`l\ge1`$, and from those of row $`a-1`$ they are $`r_1-r_0`$ and $`w+r_1+l-\beta_l`$. Therefore

```math
 H(G)\ge2|G|-[r_1-r_0\in G]-T_0-T_1+H_\beta(G),\qquad
 T_i=\#\{l\ge1:w+r_i+l-\beta_l\in G\}.
```

An $`l`$ counted in $`T_i`$ has $`\beta_l\ge l+r_i`$ as $`w\ge q`$. If $`\beta`$ is empty then $`T_0=T_1=0`$. Otherwise let $`d`$ be the side of the largest square in $`\beta`$. The counted $`l`$ are at most $`d`$, and $`T_1=d`$ forces $`|\beta|\ge d(d+1)`$. Also $`H_\beta(G)\ge g(|\beta|)\ge|\beta|/2`$. It remains to show

```math
 T_0+T_1\le H_\beta(G)+[r_1-r_0\notin G].
```

* If $`T_0+T_1\le d`$ use $`H_\beta(G)\ge\lceil d^2/2\rceil\ge d`$.
* If $`T_1=d\ge3`$ then $`H_\beta(G)\ge d(d+1)/2\ge2d`$. If $`T_1\le d-1`$ and $`d\ne2`$ then $`H_\beta(G)\ge\lceil d^2/2\rceil\ge2d-1`$.
* If $`d=1`$ and $`T_0=T_1=1`$, then $`\beta_1\ge2`$. For $`|\beta|\ge3`$ we have $`H_\beta(G)\ge2`$. For $`\beta=(2)`$ this also holds if $`2\in G`$. If $`2\notin G`$ then $`G`$ consists of odd numbers. Both $`w+r_0-1`$ and $`w+r_1-1`$ are in $`G`$, so $`r_1-r_0`$ is even and not in $`G`$.
* If $`d=2`$ and $`T_0+T_1=4`$, then $`\beta_2\ge3`$. For $`|\beta|\ge7`$ we have $`H_\beta(G)\ge4`$. For $`\beta=(3,3)`$, whose hooks are $`4,3,2,3,2,1`$, we have $`q\ge7`$, so 3 and 4 are not both nongaps, nor are 2 and 3. If $`H_\beta(G)=3`$ then $`4\notin G`$ and exactly one of 2 and 3 is in $`G`$, hence $`2\notin G`$. But $`T_0=2`$ puts two consecutive integers in $`G`$, a contradiction.
* If $`d=2`$ and $`T_0+T_1=3`$, we need $`H_\beta(G)\ge3`$. This holds if $`T_1=2`$ since $`|\beta|\ge6`$, and if $`|\beta|\ge5`$. For $`\beta=(2,2)`$ the hooks are $`3,2,2,1`$ and $`q\ge5`$, so failure requires $`2\notin G`$, while $`T_0=2`$ again puts two consecutive integers in $`G`$.

**All valid points have $`a,w\lt q`$.** Let $`(a,w)`$ be the first one and $`(a+f,w-e)`$ the last. Put $`w_0=w-e`$. Rows from $`a`$ on have at least $`q`$ cells, as do the columns from $`w_0`$ on. Their intersection has at most $`(e+1)(f+1)`$ cells. Counting the remaining cells separately,

```math
 H(G)\ge2|G|-(e+1)(f+1)+U,
```

where $`U`$ counts the cells in rows before $`a`$ and columns before $`w_0`$ with hook in $`G`$. It suffices that $`U\ge ef+e+f`$, so suppose $`e+f\ge1`$. At the last valid point fewer than $`q`$ cells lie to the right, at the first fewer than $`q`$ lie below. Thus

```math
 ea\le q-1,\qquad fw_0\le q-1,\qquad aw_0\ge n-2(q-1)\ge16q+2 .
```

In particular $`a,w_0\ge17`$, $`w_0\ge16e+1`$ and $`a\ge16f+1`$. The situation is symmetric under transposition, so take $`w_0\ge a`$. For $`i,j\ge0`$ the hook at row $`a-i`$ and column $`w_0-j`$ is $`i+j+1+A_i+B_j`$, where $`A_i`$ and $`B_j`$ are the excess lengths of the row and column over $`w_0`$ and $`a`$. Both increase weakly and each sums to at most $`q-1`$. Take $`J=\lfloor w_0/2\rfloor`$ and $`1\le i\le a/4`$. Since $`16(q-1)\lt aw_0`$ we get $`B_J\lt w_0/8`$, $`A_i\lt w_0/12`$. The hooks with $`0\le j\le J`$ are distinct and at most

```math
 M_i=i+1+A_i+J+B_J\le\tfrac{23}{24}w_0+1\le q .
```

At most $`M_i/2`$ of them are nongaps. Dropping $`j=0`$, row $`a-i`$ contributes to $`U`$ at least

```math
 J-\frac{M_i}2\ge\frac12\left(\frac{7w_0}{24}-i-\frac32\right).
 \tag{H4}
```

Let $`\kappa=\max(e,f)\ge1`$, so $`w_0\ge16\kappa+1`$ and (H4) is at least $`(4.66\kappa-i-1.21)/2`$. If $`f=0`$, the rows $`i=1,2`$ give at least $`4.66\kappa-2.71\ge\kappa`$. If $`f\ge1`$ and $`\kappa\ge2`$, the rows $`1\le i\le2f`$ give at least $`f(4.66\kappa-1.71-f)\ge f(2\kappa+1)\ge ef+e+f`$. If $`e\le f=\kappa=1`$, the rows $`i=1,2,3,4`$ give at least $`2+1+1+0`$ by integrality, and we need at most three. This proves (H3).

### Small gap sets

**Computer-checked lemma.** Let $`\lambda`$ be nonrectangular with $`n\ge81`$ and $`m\ge27`$. If $`\max G\le24`$ then $`H(G)\ge2|G|-1`$. Moreover $`H(G)\ge2|G|`$ unless all but at most four cells lie in two rows or in two columns.

By the dichotomy above only shapes with a valid point need checking. These have $`a`$ rows of length $`w`$ or more, with at most 23 cells to the right and at most 23 cells below. The hooks at most 24 lie in the last 24 places of each row, so for $`w\ge47`$ the counts do not depend on $`w`$, and similarly for $`a`$. We may take $`a\le w\le47`$. [The search](two_copies.cpp) adds rows from the bottom and drops a gap set as soon as its requirement is met, which is permanent because later rows are on top.

Call the excluded shapes **thin**. After transposition a thin shape has rows $`L,M,\rho`$ with $`|\rho|\le4`$. Rows one and two give directly

```math
 H(G)\ge2|G|-1\quad\text{if}\quad\max G\le m-8,
 \tag{H5}
```

because the integers missing from the second row of hooks are at least $`M+1-\rho_1\ge m-7`$, and those missing from the first are $`L-M+1`$ and integers at least $`L-2`$.

## 3. The first 177 comparisons

**Lemma.** Let $`B`$ be a multiset of fewer than $`n`$ positive integers, all at most $`P`$. If $`H(G)\ge\#(B\cap G)`$ for every gap set $`G\subseteq[1,P]`$, then $`\prod_{b\in B}(1-q^b)/\prod_{h\in\lambda}(1-q^h)`$ has nonnegative coefficients.

This is the argument in [the proof for the initial interval](EARLY.md). Take a polynomial ring with one variable of weight $`h`$ for each hook. By [Bender and Spaenlehauer, Theorem 3.8](https://arxiv.org/pdf/2305.07439#page=21), generic forms of the weights in $`B`$ are a regular sequence if for every subset $`J`$ of the variables at least $`|B|-(n-|J|)`$ weights in $`B`$ belong to the monoid generated by the weights of $`J`$. Let $`G`$ be the complement of that monoid in $`[1,P]`$. This is a gap set, and no variable of $`J`$ has weight in $`G`$. So $`\#(B\cap G)\le H(G)\le n-|J|`$. The quotient is the Hilbert series of the quotient ring.

Let $`\lambda`$ be neither rectangular nor thin. Apply the lemma to two copies of $`[1,24]`$. Hence for some series $`C`$ with nonnegative coefficients

```math
 (1-q)F(q)=C(q)\,\frac{\prod_{j=25}^n(1-q^j)}{\prod_{j=2}^{24}(1-q^j)} .
```

The coefficients of the last factor through degree 177 depend only on $`\min(n,177)`$. [Integer expansion](check_transfer.py) shows that they are nonnegative for $`81\le n\le177`$. So $`f_{k-1}\le f_k`$ for $`k\le177`$. For these shapes we may assume $`K\ge177.5`$ from now on.

## 4. A linear program

Adjoin the integers $`n+1,n+2,\ldots`$ to the hooks and let $`\bar N(v)=N(v)+\max(v-n,0)`$. For summable $`\psi`$ the additional terms cancel, so

```math
 M(\psi)=\sum_{v\ge1}(\psi(v)-\psi(v+1))\bar N(v)-\sum_{j\ge1}\psi(j).
```

The size $`n`$ has disappeared from the formula. It enters only through the constraints

```math
 v+e(v)\le\bar N(v)\le\max(v,n),\qquad
 \bar N(v)\le\bar N(v+1)\le\frac{v+2}v\bar N(v),
 \tag{L1}
```

where $`e`$ is any lower bound for the excess $`\bar N(v)-v`$. From (H2), (H3) and the lemmas we use the largest of

* $`\min(v-1,m,n/2-v)`$ and $`0`$,
* $`v`$ for $`v\le24`$ in case 0, and $`v-1`$ for $`v\le\max(P_0,n/18)`$, with $`P_0`$ as in the table in Section 6,
* $`e(v-1)-1`$, since $`\bar N`$ is monotone.

All of these increase with $`n`$ and $`m\gt n/5`$. So for $`n_1\le n\le n_2`$ we may use the values at $`n_1`$ below and $`\max(v,n_2)`$ above. The minimum of a linear function of $`\bar N`$ under (L1) is a dynamic program from large $`v`$ to small. Its value function is convex and piecewise linear in $`\bar N(v)`$. [The routine](lpdual.h) stores breakpoints and slopes and replaces every step by a lower bound valid for arbitrary stored numbers, rounding down throughout. So its output is a rigorous lower bound even if the slopes are not optimal.

We cut at a place $`V\ge36/t`$. Beyond it every function $`\psi`$ of Section 5 is at most $`13f_2`$ in absolute value. Indeed $`z\le2.501`$ where $`\mathcal D`$ and $`X`$ occur, and for $`u\ge36`$

```math
 \mathcal D\le\tfrac12z^2f_2,\qquad X\le2zf_1,\qquad R\le\log\coth\tfrac u2\le f_2,\qquad f_1\le\frac{f_2}u .
```

The programs use coefficients $`c`$ with $`|c|\le12.6`$, and $`|c|\le8`$ with $`R`$. By (H1) the discarded part of the first sum is at most

```math
 \bar N(V)\sum_{v\gt V}13f_2(vt)\frac{2v}{V(V+1)}\lt10^{-12}\,\bar N(V),
```

and the program charges $`10^{-11}\bar N(V)`$. For $`t\ge0.0014`$ the discarded part of the second sum is below $`10^{-8}`$, and the program charges $`10^{-7}`$.

Section 6 also needs $`f_3`$ and $`f_4`$, which are not bounded by $`13f_2`$. Comparison with the integrals of $`u^3e^{-u}`$ and $`u^4e^{-u}`$ from 36 on gives $`\sum_{j\gt V}f_3(jt)\lt10^{-8}`$ and $`\sum_{j\gt V}f_4(jt)\lt4\cdot10^{-7}`$. The program charges $`10^{-7}`$ and $`10^{-6}`$. For the ratios $`c_3,c_4`$ the discarded part is at most

```math
 \bar N(V)\sum_{v\gt V}k(vt)\frac{2v}{V(V+1)}\lt2\cdot10^{-12}\,\bar N(V)\qquad(k=f_3,\ \tfrac1{24}f_4),
```

and the program charges $`10^{-9}\bar N(V)`$.

All programs of this page use [interval arithmetic with outward rounding](ivl.h). The processor rounds upward throughout, and lower ends are stored with the opposite sign. Exponential, hyperbolic and trigonometric functions come from the correctly rounded MPFR library. Logarithms and arctangents of kernels use Taylor polynomials with explicit remainders around MPFR values, and tables of $`\sin(j\phi),\cos(j\phi)`$ use the addition theorem. [A test](ivl_test.cpp) compares these with MPFR at higher precision.

Since $`f_2`$ decreases, (L1) also gives $`E\ge E_0=\sum_v(e(v)-e(v-1))f_2(vt)`$.

## 5. Bounds in terms of E

Fix a cell of values $`t\in[t_a,t_b]`$ and of $`z`$ or $`\theta`$. Evaluate $`\mathcal D,X`$ at $`t_a`$ and the end values of $`z`$, and use (T3) with $`\log(t_b/t_a)`$ for the change in $`t`$. For $`R`$ take the extreme values of $`\sin^2`$ on the interval and of $`\sinh^2`$ at its ends. This encloses each kernel at every integer. For a constant $`c`$ the program then bounds below

```math
 M(cf_2-\mathcal D),\quad M(cf_2+\mathcal D),\quad M(cf_2\mp X),\quad
 M(R-cf_2),\quad M(R-cf_1).
```

With (T1) and $`tK\ge t_a\max(K_0,n_1/2)`$, where $`K_0=177.5`$ in case 0 of Section 6 and $`K_0=0`$ otherwise, we get lower bounds for $`\Gamma`$, and for $`z\le2.5`$ upper bounds for $`\Gamma`$ and $`|\Psi|`$, all of the form $`xE+y`$. Several $`c`$ are used and the best bound is taken for each $`E`$.

There is one more lower bound for $`\Gamma`$. The set $`G_y=\{j:R(jt,z)\gt y\}`$ is a gap set for each $`y\gt0`$, since

```math
 \frac{|\sin(\alpha+\beta)x|}{\sinh(\alpha+\beta)r}
 \le\max\left(\frac{|\sin\alpha x|}{\sinh\alpha r},\frac{|\sin\beta x|}{\sinh\beta r}\right),
```

and $`\Gamma=\int_0^\infty(H(G_y)-\#(G_y\cap[1,n]))\,dy`$ has nonnegative integrand. As $`R(jt,z)\le\log\coth(jt/2)`$, for $`y\gt y_P=\log\coth((P+1)t/2)`$ we have $`\max G_y\le P`$. In the range of (H3), (H5) or the lemma the integrand is at least $`|G_y|-1`$ or $`|G_y|`$. In the first case the levels above $`y_P`$ contribute at least

```math
 \sum_j(R(jt,z)-y_P)^+-\left(\max_jR(jt,z)-y_P\right)^+ .
```

Below the lowest such level, and above the largest value of $`R(jt,z)`$ over $`j\theta\gt2\pi`$, the set $`G_y`$ is an interval $`[1,v]`$, because $`R(jt,z)`$ decreases in $`j`$ while $`j\theta\le2\pi`$. There the integrand is at least $`e(v)`$.

## 6. Integration

Divide $`[0,2.5]`$ into cells in $`z`$ and the rest of $`[0,\pi]`$ into cells in $`\theta`$. On an inner cell the bracket in (T2) is at least $`\cos(\theta/2)\cos\Psi_*-\coth(t/2)\sin(\theta/2)\sin\Psi_*`$ with the upper bound $`\Psi_*\lt\pi/2`$, and never less than minus its maximal modulus. Use the upper bound for $`\Gamma`$ where this is positive and the lower bound otherwise and on all outer cells. For $`E_0\le E\le E_m`$ divide into intervals of ratio 1.07.

For $`E\ge E_m\ge400`$ put $`w=\sqrt Ez`$. On $`w\le2.25`$ use $`\Gamma\le w^2/2+z^4\sum_jf_4(jt)/24`$ and the bound

```math
 |\Psi|\le\frac{z^3}6\max\left(c_3\Big(E+\sum_jf_2(jt)\Big),\sum_jf_3(jt)\right),
```

where $`c_3`$ is the largest ratio of the sums of $`f_3`$ and $`f_2`$ over sequences satisfying the growth condition. With the similar ratio $`c_4`$ for $`f_4/24`$ we have $`\Gamma\ge\frac12w^2(1-2z^2c_4(1+\sum_jf_2(jt)/E_m))`$ up to a fixed $`z_1`$. This leaves a Gaussian tail. For every later cell maximize $`\sqrt E\exp(-\max(g,xE+y))`$ over $`E\ge E_m`$ explicitly.

[The program](tilt.cpp) makes this calculation for each cell of $`t`$ and each interval of $`n`$ from $`\max(N_0,5/t_b)`$ on, the last one unbounded.

| Case | Shapes | Range of $`t`$ | $`N_0`$ | Input |
| --- | --- | --- | --- | --- |
| 0 | neither rectangular nor thin | $`[0.0045,0.5]`$ | 81 | two copies through 24, $`K\ge177.5`$ |
| 1 | thin | $`[0.0045,0.2415]`$ | 340 | (H5), $`P_0=m-8`$ |
| 2 | all | $`[0.0014,0.0045]`$ | 81 | (H3) only |

These ranges suffice at the upper end. The hooks of length $`h`$ are the corners of the $`h`$-quotient, which has at most $`n/h`$ cells. A diagram with $`c`$ corners has at least $`c(c+1)/2`$ cells, so by the Cauchy–Schwarz inequality $`a_h\le\sqrt{2n}`$. Hence

```math
 K\le\sum_{h\ge1}\frac{(a_h-1)h}{e^{ht}-1}\le\sqrt{2n}\,\frac{\zeta(2)}{t^2},
 \qquad
 E\le\sqrt{2n}\,\frac{2\zeta(2)}t .
 \tag{L2}
```

With $`K\ge\max(177.5,n/2)`$ the first inequality gives $`t\lt0.4972`$. A thin shape has at most six hooks of each length. So for $`n\ge340`$ we have $`170\le K\le5\zeta(2)/t^2`$ and $`t\lt0.22`$. In general $`K\ge n/2`$ gives $`n\le21.7/t^4`$ and $`E\le21.7/t^3`$.

Thin shapes with $`81\le n\le339`$ are checked [by exact expansion](FINITE.md).

## 7. All smaller tilts at once

For $`0\lt t\le t_1=0.0014`$ replace the integers by the lattice $`u=i\delta`$ with $`\delta=0.01`$. Let $`v_i=\lfloor i\delta/t\rfloor`$ and $`N_i=t\bar N(v_i)`$. From (L1) and (H1), for $`s_1\le s\le s_2`$,

```math
 i\delta-t_1+e_i\le N_i\le\max(i\delta,s_2),\qquad
 N_i\le N_{i+1}\le\frac{y(y+1)}{x(x-1)}N_i,
```

with $`e_i=\min(i\delta-2t_1,\,s_1/5,\,s_1/2-i\delta)^+`$, $`x=i\delta/t_1`$, $`y=(i+1)\delta/t_1`$. If $`p_i\le\psi\le P_i`$ on $`((i-1)\delta,i\delta]`$ then

```math
 M(\psi(\cdot\,t))\ge\frac1t\left(\sum_i(p_i-p_{i+1})N_i-\delta\sum_iP_i\right)
 -\sum_i(P_{i+1}-P_i)^+ ,
```

because replacing $`v_i`$ by $`i\delta/t`$ in the second sum costs at most one unit of each increase.

The lattice ends at $`V\delta\ge40`$. For $`u\ge40`$ every function used below is at most $`\frac1{24}f_4+\frac32f_2`$, $`\frac16f_3+3.01f_2`$ or $`5.01f_2`$ in absolute value. Since $`(u/40)^4\le e^{(u-40)/10}`$, all three are at most $`\Phi(u)=5\cdot10^{-13}e^{-0.9(u-40)}`$. With (H1) the hooks and integers beyond $`v=v_V`$ change $`M(\psi(\cdot\,t))`$ by at most

```math
 \bar N(v)\sum_{j\gt v}\Phi(jt)\frac{2j}{v(v+1)}+\sum_{j\gt v}\Phi(jt)
 \lt10^{-13}\bar N(v)+10^{-12}\left(1+\frac1t\right).
```

The program charges $`10^{-11}\bar N(v)`$, $`10^{-10}/t`$ and $`10^{-9}`$.

The excess satisfies $`te(v)\ge\min(vt-t,\,s_1/5,\,s_1/2-vt)^+`$. Summation by parts as for $`E_0`$ multiplies the increment between $`v-1`$ and $`v`$ by $`f_2(vt)`$. For a decreasing part of the minimum use $`f_2(vt)\le f_2(u)`$ for $`u\le vt`$. For the increasing part use $`f_2(vt)\ge f_2(u+t)`$ for $`u\ge(v-1)t`$, which delays the increase by $`t\le t_1`$. So $`\lambda\ge\sum_i(e_i-e_{i-1})f_2(u_i)`$, where $`u_i=i\delta`$ if the increment is positive and $`u_i=(i-1)\delta`$ otherwise. The contribution of the levels $`y`$ for which $`G_y`$ is an initial interval is bounded in the same way, with $`f_2`$ replaced by the truncated values of $`R`$.

So all bounds take the form $`(x\lambda+y)/t-c`$ with $`\lambda=tE`$ and constants independent of $`t`$. A factor $`t^{-a}e^{-b/t}`$ increases for $`t\le b/a`$, so the losses may be evaluated at $`t_1`$.

* For $`z\le0.15`$ use that $`\mathcal D/z^4`$ and $`X/z^3`$ decrease in $`z`$ to enclose them uniformly in $`z`$.
* For $`0.15\le z\le400`$ use cells as before. Here (H3) applies with $`P=n/18`$, that is to all levels above $`\log\coth(p/2)`$ for $`p=\min(s_1/18-t_1,\,0.6)`$.
* For $`400\le z\le\pi/t`$ use the same levels and split the range of $`jt`$ up to $`p`$ into $`\kappa`$ equal blocks. On the block with $`jt\le kp/\kappa`$ the excess over the lowest level is at least $`\log(|\sin(j\theta/2)|/x)`$ with $`x=(k/\kappa)\cosh(p/2)`$. A function $`a+b\sin^2(j\theta/2)`$ with $`b\gt0`$ and $`a\le\min(-bx^2,0,\log(1/x)-b)`$ lies below the positive part of this by concavity. Its sum over a block follows from $`|\sum\cos j\theta|\le1/|\sin(\theta/2)|\le\pi/\theta`$. The largest value of $`R(jt,z)`$, which (H3) does not count, costs a factor of at most $`(1+z^2)^{1/2}`$ in $`e^{-\Gamma}`$. With the bound for the bracket this gives the integral $`\int(1+z^2)\,dz\le\frac13(1+\pi/t)^3`$.

[The second program](tilt0.cpp) checks the resulting integral for $`s`$ in eleven ranges from five on, the last one unbounded, and for all $`\lambda`$. For the largest $`\lambda`$ it uses $`E\le21.7/t^3`$.

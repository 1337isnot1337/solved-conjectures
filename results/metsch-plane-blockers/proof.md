# The minimum number of lines blocking all planes of PG(5,q)

Claude and Cinna Davis

Let $`f(5,q)`$ be the minimum number of lines of $`\mathrm{PG}(5,q)`$ such that every plane contains a chosen line, and put

```math
 F=q^6+2q^4+2q^3+2q^2+q .
```

**Theorem.** $`f(5,q)=F`$ for every prime power $`q`$.

Metsch found a family with $`F`$ lines and conjectured that it is smallest ([Blocking subspaces by lines in PG(n,q)](https://doi.org/10.1007/s00493-004-0028-5), see [Remark 3.30](https://arxiv.org/pdf/2410.07937#page=14)). The same source [reports](https://arxiv.org/pdf/2410.07937#page=2) an unpublished argument of Metsch for large $`q`$. In other terms, $`F`$ is the $`q`$-Turán number $`T_q(6,3,2)`$ and the $`q`$-covering number $`C_q(6,4,3)`$. Sections 1 to 5 are written proofs for $`q\ge4`$. For $`q=2`$ and $`q=3`$ a computer completes the case analysis, as described in Section 6.

**A family with $`F`$ lines.** Let $`g`$ be a line in a solid $`S`$, where a solid is a projective three-space. Take $`q^2+1`$ solids through $`g`$ which form a line spread in the quotient by $`g`$, and choose the $`q^4`$ lines skew to $`g`$ in each of them. Let $`P\mapsto H_P`$ be a bijection from the points of $`g`$ to the hyperplanes through $`S`$, and choose the lines $`\ne g`$ of $`H_P`$ through $`P`$ for each $`P`$. The number of chosen lines is $`(q^2+1)q^4+(q+1)(q^3+q^2+q)=F`$. A plane skew to $`g`$ meets one of the solids in a line. A plane $`\pi`$ with $`\pi\cap g=\{P\}`$ contains a line of $`H_P`$ through $`P`$. A plane through $`g`$ is in some $`H_P`$. So every plane contains a chosen line.

It remains to prove $`f(5,q)\ge F`$.

Throughout, a family $`\mathcal B`$ of $`B\le F-1`$ lines is given such that every plane contains a member. Members are called chosen. Write

```math
 D=q^2+1,\quad Q=q^2+q+1,\quad N=(q+1)D=\theta_3,\quad \theta_j=1+q+\cdots+q^j .
```

We derive a contradiction. The plan is to project from a well chosen line $`l`$, which turns the problem into a coloring of $`\mathrm{PG}(3,q)`$ by the $`q+1`$ points of $`l`$. Section 3 shows that only one coloring can occur. Sections 4 and 5 show that this coloring needs more lines than are available.

## 1. The line

For a point $`x`$ let $`d_x`$ be its number of chosen lines and $`h_x=d_x-D`$. Then

```math
 E=\sum_xh_x=(q+1)B-D\theta_5\le 2q^4+2q^3+q^2-q-2 .
```

For a line $`l`$ put $`s_l=\sum_{x\in l}h_x`$. If $`l`$ is not chosen, the $`N`$ planes through $`l`$ contain different chosen lines, all meeting $`l`$. As $`N=(q+1)D`$ this gives $`s_l\ge0`$.

**Lemma 1.** There is an unchosen line $`l`$ such that $`h_x\ge-2`$ on $`l`$ and $`s_l=0`$, or $`h_x\ge-1`$ on $`l`$ and $`s_l=1`$.

*Proof.* Let $`x`$ have minimum degree, $`h_x=-\delta`$. Since $`E<\theta_5`$ we have $`\delta\ge0`$. The lines through $`x`$ have total $`\sum s_l=E-(\theta_4-1)\delta`$, and each of the $`D-\delta`$ chosen ones has $`s_m\ge-(q+1)\delta`$. Hence

```math
 \sum_{l\ni x,\ l\notin\mathcal B}s_l\le E-(q^4-1)\delta-(q+1)\delta^2 .
```

There are $`\theta_4-D+\delta=q^4+q^3+q+\delta`$ lines in this sum. For $`\delta\ge3`$ the right side is negative. For $`\delta=2`$ it is less than the number of lines, and for $`\delta=1`$ it is less than twice that number. This proves the lemma for $`\delta\ge1`$.

Let $`\delta=0`$. If $`q=2`$, the bound is 48 and there are 26 lines, so some $`s_l\le1`$. Let $`q\ge3`$. The bound is less than three times the number of lines, so some unchosen line has $`s_l\le2`$. Suppose that $`s\ge2`$ for every unchosen line and take $`l`$ with $`s_l=2`$. At least $`N-2`$ planes $`A`$ through $`l`$ contain exactly one chosen line $`m`$. At least $`q-1\ge2`$ points of $`l`$ have $`h=0`$, so one of them, $`x'`$, is not on $`m`$. All $`q+1`$ lines of $`A`$ through $`x'`$ are unchosen, so $`\sum_{y\in A}h_y\ge2(q+1)`$ and the points of $`A\setminus l`$ contribute at least $`2q`$. As all $`h_y\ge0`$, we get $`E\ge2+2q(N-2)=2q^4+2q^3+2q^2-2q+2`$, a contradiction. $`\square`$

Fix such a line $`l`$ and write $`s=s_l\in\{0,1\}`$.

## 2. The colored quotient

The planes through $`l`$ are the points of a projective space $`\mathrm{PG}(3,q)`$, the quotient by $`l`$. For a quotient point $`w`$ let $`A_w`$ be the corresponding plane. Regard the points of $`l`$ as colors. Give $`w`$ one mark of color $`i`$ for each chosen line of $`A_w`$ meeting $`l`$ in $`i`$. Every quotient point has a mark, and there are $`N+s`$ marks. So all points have one mark, except that if $`s=1`$ one point $`v`$ has two. Color $`i`$ has $`D+h_i`$ marks.

A quotient line $`L`$ is complete if all $`q+1`$ colors occur on it. Let $`R`$ be the number of complete lines. Let $`R_L`$ be the solid represented by $`L`$ and $`K_L`$ the set of chosen lines of $`R_L`$ skew to $`l`$. If color $`i`$ is missing on $`L`$, each of the $`q^2`$ planes of $`R_L`$ which meet $`l`$ only in $`i`$ contains a member of $`K_L`$, and these are different. If color $`i`$ occurs once, the same holds for the $`q^2-q`$ of these planes which do not contain the chosen line through $`i`$. A complete line has a color occurring once. Thus we may write

```math
 |K_L|=q^2-q+\sigma_L\ \ (L\ \text{complete}),\qquad |K_L|=q^2+\sigma_L\ \ (L\ \text{not complete}),\qquad \sigma_L\ge0 .
```

A chosen line skew to $`l`$ is in one solid $`R_L`$. There are $`DQ`$ quotient lines, so

```math
 B=N+s+q^2DQ-qR+\sum_L\sigma_L=F+1+s+q(q^4-R)+\sum_L\sigma_L .
 \tag{1}
```

As $`B<F`$ we have $`q(R-q^4)\ge2+s+\sum_L\sigma_L`$ and in particular $`R\ge q^4+1`$.

## 3. The coloring

**Proposition 2.** Let $`q\ge3`$. If $`R\ge q^4+1`$, there are a quotient line $`a`$ and a bijection $`j\mapsto\pi_j`$ from the colors to the planes through $`a`$ such that every point of $`\pi_j\setminus a`$ has a mark of color $`j`$, and $`a`$ is complete.

In this situation the complete lines are $`a`$ and the $`q^4`$ lines skew to $`a`$, since any other line has at most three colors. So $`R=q^4+1`$ and (1) gives

```math
 \sum_L\sigma_L\le q-2-s .
 \tag{2}
```

If $`s=1`$ and both marks of $`v`$ have the same color, delete one of them. Completeness does not change. So it suffices to treat colorings with one mark per point, $`\sum h_i=0`$ and $`h_i\ge-2`$, and colorings in which $`v`$ has two different colors $`x,y`$, $`\sum h_i=1`$ and $`h_i\ge-1`$. Sections 3.1 and 3.2 treat the former for $`q\ge3`$. Sections 3.3 to 3.5 treat the latter for $`q\ge4`$, and Section 6 does so for $`q=3`$.

### 3.1 One mark per point, all classes of size $`D`$

Consider a plane with color totals $`n_i`$, so $`\sum n_i=Q`$ and $`n_i\le D`$, and with $`r`$ complete lines. Put $`c=(q+1)/(qD)`$ and $`C=q^3+(q+1)^2`$. We claim

```math
 r+c\Bigl(\sum_in_i^2-C\Bigr)\le q^2,
 \tag{3}
```

with equality only if the totals are $`q+1,q,\ldots,q`$ or $`D,1,\ldots,1`$, in some order.

If a color is missing, $`r=0`$ and $`\sum n_i^2\le D^2+q^2`$, and $`c(D^2+q^2-C)=q^2-2/D`$. Otherwise let $`a\le b`$ be the two smallest totals. A complete line is determined by its points of these colors, so $`r\le ab`$. If $`a=q`$, the totals are $`q+1,q,\ldots,q`$ and (3) holds. Let $`a=q-t`$ with $`1\le t\le q-1`$. The other $`q`$ totals are at least $`b`$ and have sum $`q^2+1+t`$. For fixed $`b`$ the sum of squares is largest if all but one of them equal $`b`$. The resulting bound for the left side of (3) is a convex function of real $`b`$ in $`[a,q+(t+1)/q]`$. At $`b=a`$ it equals $`q^2-2tQ(a-1)/D`$. At the right end it equals

```math
 q^2-t(q-1)+1-\frac{t(t+1)}q+c\Bigl(t^2-1+\frac{(t+1)^2}q\Bigr)\lt q^2 .
```

So (3) holds, and equality needs $`a=b=1`$ and totals $`D,1,\ldots,1`$.

For the last inequality use $`ct^2\le t(t+1)/q`$, $`c(t+1)^2/q\le cq<1`$ and $`t(q-1)\ge2`$.

Now sum (3) over the $`N`$ planes. A quotient point is in $`Q`$ planes and two points are in $`q+1`$, so $`\sum_\pi\sum_in_i^2=q^2N+(q+1)^2D^2`$. A line is in $`q+1`$ planes. The result is $`R\le q^4+1`$. Hence equality holds in (3) for every plane. For one color, $`\sum_\pi(n_i-q)(n_i-q-1)=q(q-1)D`$. Planes of the first type contribute nothing, a plane with $`n_i=D`$ contributes $`q(q-1)(q^2-q+1)`$ and one with $`n_i=1`$ contributes $`q(q-1)`$. If color $`i`$ had total $`D`$ in no plane, there would be $`D`$ planes in which another color has total $`D`$. If it has total $`D`$ in a plane, this plane is unique, as two planes share $`q+1<D`$ points, and there are $`q`$ planes with $`n_i=1`$. There are $`q+1`$ colors, so there are at most $`q+1<D`$ planes of the second type. So each color $`i`$ has exactly one plane $`\pi_i`$ containing all its points. In $`\pi_i`$ every other color occurs once. The line $`\pi_i\cap\pi_j`$ therefore contains each color at most once. So it is complete, and it contains all the $`q`$ points of $`\pi_i`$ of colors other than $`i`$. These points span one line, which is $`\pi_i\cap\pi_j`$ for all $`j`$. This is the required line $`a`$.

### 3.2 One mark per point, classes of different sizes

A complete line contains one point of each color. If $`h_i,h_j\le-1`$ for two colors, then $`R\le(D-1)^2=q^4`$. If $`h_i=-2`$ and no other $`h_j`$ is negative, some $`h_j=0`$ and $`R\le(q^2-1)(q^2+1)<q^4`$. There remains the case that one $`h_i=-1`$, one $`h_k=1`$ and all others are zero. Suppose $`R\ge q^4+1`$.

Let $`C`$ be the class of color $`i`$, $`|C|=q^2`$, and let $`r_p`$ be the number of complete lines through $`p`$. Then $`\sum_{p\in C}r_p=R`$. A color $`j`$ with $`h_j=0`$ gives $`r_p\le q^2+1`$. So there is $`p\in C`$ with $`r_p=q^2+1`$. The other $`q^2-1`$ points of $`C`$ are on the $`q`$ incomplete lines through $`p`$, which have only one further point $`w`$.

If these $`q`$ lines are not in a plane, then for $`p'\in C\setminus\{p\}`$ there are two planes through $`pp'`$ containing another of them. In each, the $`q`$ lines through $`p'`$ other than $`pp'`$ meet this other line in different points. So at least $`1+2q-1`$ lines through $`p'`$ contain another point of $`C`$, and $`r_{p'}\le Q-2q`$. Then $`R\le q^2+1+(q^2-1)(q^2-q+1)\le q^4`$.

So they lie in a plane $`\pi`$. Let $`a`$ be the last line of $`\pi`$ through $`p`$. Then $`\pi\setminus a=(C\setminus\{p\})\cup\{w\}`$ and $`a`$ is complete. No other line of $`\pi`$ is complete, since it has at least $`q-1\ge2`$ points of $`C`$. All $`q^2`$ lines through $`p`$ outside $`\pi`$ are complete. So the $`(q^2-1)q^2`$ lines outside $`\pi`$ through points of $`C\setminus\{p\}`$ include at least $`q^4+1-1-q^2`$ complete ones, that is, all are complete. Let $`j\ne i`$ and let $`U`$ be the set of points of color $`j`$ outside $`\pi`$. Each line through $`p`$ outside $`\pi`$ has one point of $`U`$. So $`|U|=q^2`$, and each plane through $`a`$ other than $`\pi`$ has $`q`$ points of $`U`$. Let $`y\in U`$. A line joining $`y`$ to another point of $`U`$ meets $`\pi`$ in $`a\setminus\{p\}`$ or in $`w`$. So the $`q^2-q`$ points of $`U`$ outside the plane $`\langle a,y\rangle`$ are on the line $`yw`$. This is impossible, as $`q^2-q>q-1`$.

### 3.3 Two colors on $`v`$: preparations

Now $`v`$ has the colors $`x\ne y`$. A complete line through $`v`$ has $`q+2`$ marks, so at most one color occurs twice on it. On a complete line not through $`v`$ every color occurs once. Let $`U_i`$ be the set of points with color $`i`$. Suppose $`R\ge q^4+1`$ and $`q\ge4`$.

If two colors $`i,j`$ have $`h_i=h_j=-1`$ and $`\{i,j\}\ne\{x,y\}`$, then $`U_i\cap U_j=\varnothing`$ and $`R\le|U_i||U_j|=q^4`$. If $`h_x=h_y=-1`$, at most $`(q^2-1)^2`$ complete lines miss $`v`$ and at most $`Q`$ contain it, so again $`R\le q^4`$. Two cases remain.

* **Case A.** One excess is 1, the others are zero. Then $`|U_j|\le q^2+2`$ for all $`j`$.
* **Case B.** Exactly one excess is $`-1`$. Then $`|U_j|\le q^2+3`$ for all $`j`$.

Let $`\rho`$ be the number of complete lines through $`v`$. We choose a color $`i`$ and set $`U=U_i`$, $`n=|U|`$. In Case B let $`i`$ be the color with $`h_i=-1`$, so $`n=q^2`$. In Case A let $`i\notin\{x,y\}`$ and $`h_i=0`$, so $`n=q^2+1`$. Let $`W`$ be the number of complete lines with two points of $`U`$. All of them contain $`v`$. In Case A there are at least $`q-2`$ admissible colors. For each we have $`\rho+W\le q^2+1`$, because a complete line through $`v`$ contains one or two points of $`U`$, and the numbers $`W`$ for different colors have sum at most $`\rho`$. Take $`i`$ with $`W`$ smallest. Then $`(q-1)W\le q^2+1`$, so $`W\le q+1`$ since $`q\ge4`$.

For $`p\in U`$ let $`r_p`$ be the number of complete lines through $`p`$ and $`t_p`$ the number of lines through $`p`$ containing another point of $`U`$. A line with two points of $`U`$ is complete only if it is counted in $`W`$. Hence $`\sum_Ur_p=R+W`$ and $`\sum_U(t_p+r_p)\le nQ+2W`$, so

```math
 \sum_{p\in U}(t_p-q-1)\le nq^2-R+W\le\begin{cases}q^2-1+W\le q^2+q&\text{(Case A)}\\W-1&\text{(Case B).}\end{cases}
 \tag{4}
```

**Lemma 3.** $`U`$ lies in a plane.

*Proof.* Suppose not. Let $`\pi`$ be a plane with the largest number $`M`$ of points of $`U`$. If $`u\in U\setminus\pi`$, the lines from $`u`$ to $`U\cap\pi`$ are different, so $`t_u\ge M`$.

At most one point has $`t_p\le q`$. Indeed, the other $`n-1\ge q^2-1`$ points are then on exactly $`q`$ lines through $`p`$ which miss at most one point of these lines. The $`q`$ lines are not coplanar. As in Section 3.2 every other point $`p'`$ has $`t_{p'}\ge1+2q-1>q`$. The same argument shows that $`t_p\ge q`$ for all $`p`$.

*Case A.* By (4) some $`t_p\le q+2`$. The other $`q^2`$ points of $`U`$ are on at most $`q+2`$ lines through $`p`$, at most $`q`$ on each. Two of these lines have at least $`q-1`$ each, so $`M\ge2q-1`$. If all $`t_p\ge q+2`$, the left side of (4) is at least

```math
 (q^2+1-M)(M-q-1)+M .
```

This is concave in $`M`$ and exceeds $`q^2+q`$ for $`M=2q-1`$ and for $`M=q^2`$, a contradiction. If some $`t_p\le q+1`$, then one line has $`q`$ and another at least $`q-1`$ of the $`q^2`$ points, so $`M\ge2q`$. The left side of (4) is at least $`(q^2+1-M)(M-q-1)-1`$. At $`M=2q`$ and at $`M=q^2-q+2`$ this is $`(q-1)^3-1>q^2+q`$. So $`M\ge q^2-q+3`$, and $`\pi`$ has at most $`2q-2`$ points outside $`U`$. If a point $`p\in U\cap\pi`$ is on at most $`q`$ lines of $`\pi`$ containing another point of $`U`$, some line of $`\pi`$ meets $`U`$ in $`p`$ only. There is at most one such $`p`$, and only one such line on it, since two lines would need $`2q-1`$ points of $`\pi\setminus U`$. As $`p`$ is also joined to a point outside $`\pi`$, all but one $`p\in U\cap\pi`$ have $`t_p\ge q+2`$ and the last has $`t_p\ge q+1`$. So the left side of (4) is at least $`(q^2+1-M)(M-q-1)+M-1`$, which exceeds $`q^2+q`$ at $`M=q^2-q+3`$ and at $`M=q^2`$, hence between them. This contradicts (4).

*Case B, $`v\notin U`$.* Here $`\rho+W\le q^2`$ and $`W\le\rho`$, so $`W\le q^2/2`$. By (4) some $`t_p\le q+1`$. The other $`q^2-1`$ points of $`U`$ are on at most $`q+1`$ lines through $`p`$, and two of these have at least $`q-1`$ each. So $`2q-1\le M\le q^2-1`$. The left side of (4) is at least $`(q^2-M)(M-q-1)-1`$. This exceeds $`q^2/2-1`$ at both ends, a contradiction.

*Case B, $`v\in U`$.* All lines counted in $`W`$ contain $`v`$, so $`t_v\ge W`$, and (4) gives $`\sum_{p\in U\setminus\{v\}}(t_p-q-1)\le q`$. Again some $`p\ne v`$ has $`t_p\le q+1`$ and $`2q-1\le M\le q^2-1`$. If $`U\setminus\pi`$ contains a point other than $`v`$, the number of such points is at least $`\max(1,q^2-1-M)`$. So the sum is at least $`\max(1,q^2-1-M)(M-q-1)-1`$. This exceeds $`q`$ for $`M=2q-1`$, $`q^2-2`$ and $`q^2-1`$, hence always. If $`U\setminus\pi=\{v\}`$, then $`\pi\setminus U`$ has $`q+2`$ points. As $`2q-1>q+2`$, all but at most one $`p\in U\cap\pi`$ are on $`q+1`$ lines of $`\pi`$ containing another point of $`U`$, and the exceptional one is on $`q`$. With the line $`pv`$ this gives $`t_p\ge q+2`$ with one exception having $`t_p\ge q+1`$. The sum is at least $`q^2-2>q`$. $`\square`$

Let $`\pi`$ be the plane containing $`U`$ and $`Z=\pi\setminus U`$. So $`|Z|=q`$ in Case A and $`|Z|=q+1`$ in Case B. Let $`\kappa`$ be the number of complete lines in $`\pi`$. A complete line outside $`\pi`$ meets $`\pi`$ in a point of $`U`$. Let $`\Omega`$ be the set of points outside $`\pi`$ other than $`v`$. For $`y\in\Omega`$ consider the $`|Z|(q-1)`$ points $`\ne y`$ outside $`\pi`$ on the lines $`yz`$, $`z\in Z`$. Let $`D_y`$ be the number of those which are not points of $`\Omega`$ with the color of $`y`$.

**Lemma 4.** If $`Z`$ is not contained in a line, then $`\sum_{y\in\Omega}D_y\ge|\Omega|`$.

*Proof.* Let $`G`$ be the largest number of points of $`Z`$ on a line and let $`z_1\in Z`$ be off such a line. For $`z\in Z\setminus\{z_1\}`$ let $`g_z`$ be the number of points of $`Z`$ on $`z_1z`$. Then $`g_z\le\min(G,|Z|-G+1)\le(|Z|+1)/2`$. Let $`y,y'\in\Omega`$ have the same color and let $`yy'`$ contain $`z_1`$. For $`z\ne z_1`$ exactly $`g_z-2`$ of the $`q-1`$ points $`\ne y'`$ outside $`\pi`$ on $`y'z`$ lie on lines $`yz'`$ with $`z'\in Z`$, namely for $`z'`$ on the line $`z_1z`$. So the points on the lines through $`y`$ and $`y'`$ to $`Z`$ show that the color class has at least

```math
 1+|Z|(q-1)-D_y+\sum_{z\ne z_1}(q+1-g_z)-D_{y'}
```

points. In Case A it has at most $`q^2+2`$ points and we get $`D_y+D_{y'}\ge(q-3)(q+1)/2`$. In Case B it has at most $`q^2+3`$ and $`D_y+D_{y'}\ge q^2/2-3`$. Both bounds exceed 2 for $`q\ge4`$. On a line through $`z_1`$ consider the points of $`\Omega`$ of one color. If there are at least two, their average $`D_y`$ is at least 1 by the bound for pairs. If there is one, its $`D_y`$ is at least $`q-1`$. $`\square`$

Let $`m_j`$ be the number of points of $`\Omega`$ of color $`j`$. Consider pairs of points of $`\Omega`$ of the same color whose line meets $`\pi`$ in a point of $`U`$, and let $`\Pi`$ be their number. Then

```math
 2\Pi=\sum_{j\ne i}m_j\bigl(m_j-1-|Z|(q-1)\bigr)+\sum_{y\in\Omega}D_y .
 \tag{5}
```

Such a pair on a complete line occurs only if this line contains $`v`$, and there is then only one such pair on the line.

### 3.4 Case B is impossible

The complete lines outside $`\pi`$ number at most $`q^4`$, so $`\kappa\ge1`$, and at most $`\kappa-1`$ lines outside $`\pi`$ through points of $`U`$ are incomplete. Consider a complete line in $`\pi`$. It has a point of $`U`$ and at least $`q-1`$ points of $`Z`$, and at least $`q`$ unless it contains $`v`$ and two points of $`U`$. Since $`q-1\ge2`$ and $`|Z|=q+1`$, it follows that $`Z`$ is not contained in a line.

*$`v\in U`$.* Two complete lines of $`\pi`$ would need at least $`2q-2>q+1`$ points of $`Z`$. So $`\kappa=1`$ and all lines outside $`\pi`$ through points of $`U`$ are complete. The pairs in (5) are on the $`q^2`$ lines through $`v`$, one on each at most. So $`2\Pi\le2q^2`$. Here $`|\Omega|=q^3`$ and $`\sum m_j(m_j-q^2)\ge0`$. Lemma 4 gives $`2q^2\ge q^3`$, a contradiction.

*$`v\in Z`$.* Three complete lines in $`\pi`$ would need at least $`\min(3q-6,3q-5)>q+1`$ points of $`Z`$. So $`\kappa\le2`$. The pairs in (5) are on at most one incomplete line. So $`2\Pi\le q(q-1)`$, while (5) and Lemma 4 give $`2\Pi\ge q^3`$.

*$`v\notin\pi`$.* Every complete line in $`\pi`$ has $`q`$ points of $`Z`$, so $`\kappa=1`$ and all lines outside $`\pi`$ through points of $`U`$ are complete. At most $`\rho\le|U|=q^2`$ of them contain $`v`$. So $`2\Pi\le2q^2`$. Now $`|\Omega|=q^3-1`$ and $`\sum m_j(m_j-q^2)\ge-(q^2-1)`$. We get $`2q^2\ge-(q^2-1)+q^3-1`$, which is false for $`q\ge4`$.

### 3.5 Case A

A complete line in $`\pi`$ has $`q`$ points of $`Z`$, or it contains $`v\in Z`$ and has $`q-1`$ points of $`Z`$. Two such lines would need $`2q-3>q`$ points of $`Z`$ if $`q\ge4`$, so $`\kappa\le1`$. There are $`(q^2+1)q^2`$ lines outside $`\pi`$ through points of $`U`$. At most $`q^2-1+\kappa`$ of them are incomplete.

**$`v\in\pi`$.** Then $`v\in Z`$, $`|\Omega|=q^3`$, and the pairs in (5) are on incomplete lines. So $`2\Pi\le(q^2-1+\kappa)q(q-1)`$, whereas $`\sum m_j(m_j-1-q^2+q)\ge q^3(q-1)`$ by convexity. Hence $`\sum D_y\le(\kappa-1)q(q-1)`$. So $`\kappa=1`$, all $`D_y=0`$ and all $`m_j=q^2`$. By Lemma 4, $`Z`$ is in a line $`a`$, and $`a`$ contains one point of $`U`$. The complete line in $`\pi`$ has at least two points of $`Z`$, so it is $`a`$. Let $`y\in\Omega`$. As $`D_y=0`$, all points of $`\langle a,y\rangle\setminus a`$ on lines from $`y`$ to $`Z`$ have the color of $`y`$. Applying this also to these points, we see that all points of $`\langle a,y\rangle\setminus a`$ have this color. They are $`q^2`$ points, so different planes through $`a`$ have different colors. This is the required structure, with $`\pi_i=\pi`$.

**$`v\notin\pi`$.** Let $`\beta`$ be the number of complete lines through $`v`$ and a point of $`U`$ which contain two points of $`\Omega`$ of the same color. As $`\rho+W\le q^2+1`$, $`\beta\le q^2+1`$. Then $`2\Pi\le(q^2-1+\kappa)q(q-1)+2\beta`$. Here $`\sum m_j=q^3-1`$ with $`q`$ terms, so

```math
 \sum_jm_j(m_j-1-q^2+q)\ge(q-1)^2q^2+(q^2-1)(q-2),
```

and (5) gives

```math
 \sum_{y\in\Omega}D_y\le2q-2+2\beta+\kappa(q^2-q).
 \tag{6}
```

A complete line in $`\pi`$ does not contain $`v`$, so it contains $`Z`$. If $`\kappa=0`$ and $`Z`$ is not contained in a line, Lemma 4 and (6) give $`q^3-1\le2q-2+2(q^2+1)`$, which is false. So $`Z`$ is contained in a line $`a`$, and $`a`$ is complete if $`\kappa=1`$. Let $`a\cap U=\{u_0\}`$.

Let $`t`$ be a plane through $`a`$ other than $`\pi`$, $`n_t`$ the number of points of $`\Omega\cap t`$, which is $`q^2`$ or $`q^2-1`$, and $`e_t`$ the number of points of $`\Omega\cap t`$ outside a largest color class of $`\Omega\cap t`$. For $`y\in\Omega\cap t`$ the number $`D_y`$ refers to the points of $`t\setminus a`$ not on the line $`yu_0`$. Let $`t_v`$ be the plane containing $`v`$. The $`q^2-q`$ points of $`t_v\setminus a`$ off the line $`vu_0`$ have $`v`$ among the points counted in $`D_y`$. The ordered pairs of differently colored points of $`\Omega\cap t`$ not on a line with $`u_0`$ number at least $`2e_t(n_t-e_t-q+1)`$. They also number at least $`n_t(n_t/2-q+1)`$ if no color class has more than $`n_t/2`$ points. Let $`X`$ be the total number of these pairs in all planes $`t`$. Then

```math
 X\le\sum_{y\in\Omega}D_y-(q^2-q)\le2q-2+2\beta-(1-\kappa)(q^2-q)\le2q^2+2q .
 \tag{7}
```

If $`e_t\ge3`$, the contribution of $`t`$ is at least $`6(q^2-q-3)`$ or at least $`(q^2-1)(q-1)^2/2`$, more than $`2q^2+2q`$. So $`e_t\le2`$ and $`\Omega\cap t`$ has a color class with at least $`q^2-3`$ points. As $`2(q^2-3)>q^2+2`$, these colors are different for different $`t`$. Let $`e=\sum e_t`$. A line through $`v`$ and a point of $`U\setminus\{u_0\}`$ meets each plane $`t`$ in one point off $`a`$. If two of its points in $`\Omega`$ have the same color, one of them is counted in $`e`$. So $`\beta\le e+1`$. On the other hand $`X\ge2e(q^2-q-2)`$. With (7) we get $`2e(q^2-q-2)\le2q+2e`$, so $`e=0`$. Then $`\beta\le1`$ and (7) gives $`(1-\kappa)(q^2-q)\le2q`$, so $`\kappa=1`$.

Thus $`a`$ is complete and has one mark on each point, and for each $`t`$ all points of $`t\setminus(a\cup\{v\})`$ have the same color $`j_t`$, with different $`j_t`$ for different $`t`$. The color $`j=j_{t_v}`$ occurs on the $`q^2-1`$ points of $`t_v\setminus(a\cup\{v\})`$, on one point of $`a`$, and possibly on $`v`$. As $`h_j\ge0`$, it occurs on $`v`$. This proves Proposition 2 for $`q\ge4`$.

## 4. Smallest families in projective four-space

**Lemma 5.** Let $`q\ge3`$ and let $`\mathcal F`$ be a set of $`q^4+2q^2+q+1`$ lines of $`X=\mathrm{PG}(4,q)`$ such that every plane contains a member. Suppose that some line $`l\notin\mathcal F`$ is met by exactly $`Q`$ members. Then there are a solid $`T`$, a point $`P\in T`$ and $`q^2+1`$ planes through $`P`$ such that

* the members through $`P`$ are the $`Q`$ lines of $`T`$ through $`P`$,
* every point $`\ne P`$ is in exactly one of the planes, and the members not through $`P`$ are the lines of these planes not through $`P`$.

This is part of a classification of Eisfeld and Metsch ([Combinatorica 17 (1997)](https://doi.org/10.1007/BF01200904)), who determined all smallest families in $`\mathrm{PG}(2s,q)`$. We include a proof, because the line $`l`$ makes it short.

*Proof.* Let $`e_x+q`$ be the number of members through $`x`$. The weight of a set of points is the sum of $`e_x`$ over the set. The weight of $`X`$ is

```math
 (q+1)|\mathcal F|-q\theta_4=q^3+2q^2+q+1 .
```

If a line is not a member, the $`Q`$ planes through it contain different members meeting it. So its weight is at least 1. Call it light if its weight is 1.

*All $`e_x\ge0`$.* Let $`e_x=-k`$ with $`1\le k\le q`$. There are $`q^3+q^2+1+k`$ lines through $`x`$ which are not members, and on each the other points have weight at least $`1+k`$. On the $`q-k`$ members through $`x`$ the other points have weight at least $`-q^2`$. So

```math
 q^3+2q^2+q+1+k\ge(1+k)(q^3+q^2+1+k)-(q-k)q^2 .
```

The right side minus the left side is $`(k-1)q^3+(2k-1)q^2+k(k+1)-q>0`$, a contradiction.

*Light lines.* Let $`l`$ be a light line. It has one point $`j`$ with $`e_j=1`$ and the other points have $`e=0`$. Consider the quotient by $`l`$, a projective plane, and use marks and complete lines as in Section 2. Each quotient point has one mark, color $`j`$ occurs $`q+1`$ times and every other color $`q`$ times. If $`r`$ is the number of complete lines, counting gives $`|\mathcal F|\ge Q+q^2Q-qr`$, so $`r\ge q^2`$. A complete line is determined by its points of two colors different from $`j`$, so $`r\le q^2`$. Hence $`r=q^2`$. Equality also shows that a solid over a complete line has exactly $`q^2+1`$ members, and a solid over an incomplete line has exactly $`q+1+q^2=Q`$.

Let $`i\ne j`$ be a color. A point of color $`i`$ is on at most $`q`$ complete lines, by a third color, and the sum of these numbers over the $`q`$ points of color $`i`$ is $`q^2`$. So each of these points is on exactly one incomplete line. The line joining two points of color $`i`$ is incomplete. Hence the $`q`$ points of color $`i`$ and one further point form a line $`L_i`$. For $`i'\ne i,j`$ the line $`L_{i'}`$ is different from $`L_i`$, and the common point is on two incomplete lines, so it has color $`j`$. It follows that all $`L_i`$ with $`i\ne j`$ pass through one point $`z`$ of color $`j`$. The last line $`L_j`$ through $`z`$ contains the other $`q`$ points of color $`j`$. The complete lines are the lines not through $`z`$.

Let $`A=A_z`$ be the plane represented by $`z`$. It has exactly one member, and this contains $`j`$. Let $`w\ne z`$ be another quotient point and $`m_w`$ the member in $`A_w`$. Each other member meeting $`A_w`$ lies in one solid through $`A_w`$. Of these solids $`q`$ are over complete lines and one is over an incomplete line. So the sum of the numbers $`e_x+q`$ over $`A_w`$ is $`(q+1)+q\cdot q^2+(Q-1)`$, and $`A_w`$ has weight $`q+1`$. All lines of $`A_w`$ except possibly $`m_w`$ have positive weight. Suppose $`m_w`$ has weight 0. For each point $`u\in m_w`$ the $`q`$ other lines of $`A_w`$ through $`u`$ have positive weights with sum $`q+1`$. So exactly one of them has weight 2, and the others have weight 1. So every line of $`A_w`$ other than $`m_w`$ has weight at most 2. The total is $`q+1\ge3`$. So no point of $`A_w`$ has $`e\ge2`$. Otherwise it has $`e\ge3`$ or there is another point of positive weight, and in both cases some line on it has weight at least 3. So there are $`q+1`$ points with $`e=1`$. Two of them determine a line of weight 2, which meets $`m_w`$ in a point $`u`$ and is the only such line through $`u`$. Different pairs give different points $`u`$. So $`\binom{q+1}2\le q+1`$, which is false for $`q\ge3`$. Hence all lines of $`A_w`$ have positive weight. A set of at most $`q+1`$ points meeting all lines of a projective plane is a line. So there is a line $`\lambda_w`$ of $`A_w`$ whose points have $`e=1`$, while $`e=0`$ on the rest of $`A_w`$. As $`e_j=1`$, we have $`j\in\lambda_w`$, and $`\lambda_w\ne l`$.

Let $`L`$ be a complete line and $`Y`$ its solid. The $`q^2+1`$ members in $`Y`$ cover all $`\theta_3`$ planes of $`Y`$, and each is in $`q+1`$ of them. So each plane of $`Y`$ contains exactly one. In the projective plane $`Y/j`$ the lines $`\lambda_w`$, $`w\in L`$, are $`q+1`$ points. If a line of $`Y/j`$ contained none of them, the corresponding plane of $`Y`$ would have no point of positive weight except $`j`$. Its lines off $`j`$ would then all be members, which is impossible. So these $`q+1`$ points meet all lines of $`Y/j`$, and they form a line. Thus $`w\mapsto\lambda_w`$ lifts every quotient line not through $`z`$ to a line of $`X/j`$. The lifts of two such lines meeting in a point span a plane of $`X/j`$. Every further point $`w\ne z`$ is on a line which does not contain $`z`$ and meets these two lines in different points. So all $`\lambda_w`$ lie in one plane of $`X/j`$, that is, in a solid $`T`$ through $`j`$. If $`T`$ contained $`l`$, its image in the quotient by $`l`$ would be a line. But the image contains all points $`w\ne z`$. So $`l\not\subset T`$. So $`T\cap A_w=\lambda_w`$. We have shown the following for each light line $`l`$ with its plane $`A`$ and solid $`T`$. For $`x\notin A`$ we have $`e_x=1`$ if $`x\in T`$ and $`e_x=0`$ otherwise.

*The point $`P`$.* Let $`x\in T\cap A`$. There are $`q^3-q`$ lines through $`x`$ which are in neither $`T`$ nor $`A`$. The weight of such a line is $`e_x`$. If $`e_x=0`$, all of them would be members, but $`x`$ is on $`q<q^3-q`$ members. So $`e\ge1`$ on $`T`$. Put $`g_x=e_x-1`$ for $`x\in T`$ and $`g_x=e_x`$ for $`x\notin T`$. Then $`g\ge0`$, its total is $`q^3+2q^2+q+1-\theta_3=q^2`$, and $`g`$ vanishes off $`A`$.

Let $`l'`$ be another light line, with plane $`A'`$ and solid $`T'`$. Then $`e\ge1`$ on $`T`$ gives $`T\subset T'\cup A'`$. If $`T\ne T'`$ this would give $`\theta_3\le2Q`$, which is false. So $`T'=T`$, and $`g`$ vanishes off $`A'`$.

Let $`y\in T\setminus A`$. There are $`q^3`$ lines through $`y`$ not in $`T`$. At most $`q^2`$ of them meet $`A`$, and at most $`q+1`$ are members. So some line $`l'`$ of this kind misses $`A`$ and is not a member. Its weight is $`e_y=1`$, so it is light. Its plane $`A'`$ contains $`y`$, so $`A'\ne A`$, and $`g`$ vanishes off $`A\cap A'`$. Suppose $`g`$ is positive at two points. Then $`A\cap A'`$ is a line $`k`$ and all planes of light lines contain $`k`$. At most $`q+1`$ lines through $`y`$ meet $`k`$. So there is a line through $`y`$ which is not in $`T`$, misses $`k`$ and is not a member. It is light, and its plane contains $`k`$ and this line, which is impossible. Hence $`g`$ is positive at one point $`P`$ only, and $`g_P=q^2`$. For each light line $`l`$ the point $`P`$ is in the plane of $`l`$, but not on $`l`$. So this plane is $`\langle l,P\rangle`$. It has exactly one member, and this member contains the point $`l\cap T`$.

*Planes through $`P`$.* Let $`A`$ be a plane through $`P`$ not contained in $`T`$. The lines of $`A`$ which are different from $`A\cap T`$ and do not contain $`P`$ have weight 1. Suppose that one of them is not a member. It is light and its plane is $`A`$. So $`A`$ has exactly one member $`m`$. If a point $`u\ne P`$ of $`A\cap T`$ were not on $`m`$, there would be a line of $`A`$ through $`u`$ which is different from $`A\cap T`$ and $`uP`$. It would be light, and $`m`$ would contain $`u`$, a contradiction. So $`m=A\cap T`$. Thus either $`A\cap T`$ is the only member in $`A`$, or all lines of $`A`$ other than $`A\cap T`$ which do not contain $`P`$ are members. In the second case call $`A`$ full. Each full plane has at least $`q^2-1`$ members not through $`P`$ and not in $`T`$, and different full planes do not share any of them.

If $`P\notin T`$, the planes through $`P`$ correspond to the lines of $`T`$. There are at most $`|\mathcal F|/(q^2-1)<q^2D`$ full planes. So more than $`QD-q^2D=\theta_3`$ lines of $`T`$ are members. But every point of $`T`$ is on $`q+1`$ members, so $`T`$ contains at most $`\theta_3`$ of them. Hence $`P\in T`$. If a line $`\tau`$ of $`T`$ through $`P`$ is not a member, the $`q^2`$ planes through $`\tau`$ not in $`T`$ are full. A point $`u\ne P`$ on $`\tau`$ is then on at least $`q^3`$ members, but it is on $`q+1`$. So all $`Q`$ lines of $`T`$ through $`P`$ are members. As $`e_P+q=Q`$, there are no other members through $`P`$.

Let $`x\notin T`$. It is on $`q`$ members. None of them contains $`P`$, so each spans a full plane with $`P`$. A full plane through $`x`$ contains $`q`$ members through $`x`$. So $`x`$ is on exactly one full plane. Therefore the full planes are $`q^2`$ lines of $`X/P\cong\mathrm{PG}(3,q)`$ which partition the points off the plane $`T/P`$. If two of them met in a point of $`T/P`$, the points of the corresponding line of $`T`$ other than $`P`$ would be on at least $`1+2q`$ members. So they are pairwise disjoint and cover $`q^2`$ points of $`T/P`$. The remaining $`q+1`$ points of $`T/P`$ form a set $`H`$. A point $`u\ne P`$ of $`T`$ is on $`q+1`$ members, one of which is $`uP`$. If $`uP\notin H`$, the others are in a full plane. If $`uP\in H`$, the others are $`q`$ members in $`T`$ not through $`P`$. The planes joining the latter members to $`P`$ are lines of $`T/P`$ contained in $`H`$. Hence $`H`$ is a line of $`T/P`$ and all lines of the corresponding plane which do not contain $`P`$ are members. This plane and the full planes are the required $`q^2+1`$ planes. $`\square`$

## 5. The end of the proof for $`q\ge3`$

Let $`q\ge3`$ and suppose that the coloring is as in Proposition 2. Let $`S`$ be the solid represented by $`a`$ and $`H_i`$ the four-space represented by $`\pi_i`$. For a quotient point $`w`$ with one mark let $`m_w`$ be the chosen line in $`A_w`$. By (2) at most $`q-2-s`$ quotient lines $`L\ne a`$ have $`\sigma_L>0`$. Call these bad. If $`s=1`$, $`v`$ is the point with two marks.

The solid $`S`$ contains $`q+1`$ chosen lines meeting $`l`$, or $`q+2`$ if $`v\in a`$. So by (2) the number $`K`$ of chosen lines in $`S`$ satisfies

```math
 K\le q+1+s+(q^2-q)+(q-2-s)=q^2+q-1 .
 \tag{8}
```

### 5.1 Centers

Let $`z\in a`$, $`z\ne v`$, and let $`c(z)`$ be its color. Let $`\pi'`$ be a plane through $`z`$ not containing $`a`$. Call it good if it contains no bad line and not $`v`$. A bad line, and also the point $`v`$, lies in at most $`q`$ of the $`q^2`$ planes $`\pi'`$. So at least $`q^2-q(q-2)=2q`$ planes $`\pi'`$ are good.

Let $`\pi'`$ be good. It meets the planes $`\pi_i`$ in the lines $`L_i`$ through $`z`$. The other lines of $`\pi'`$ are complete. So the four-space $`X`$ represented by $`\pi'`$ contains $`Q+(q+1)q^2+q^2(q^2-q)=q^4+2q^2+q+1`$ chosen lines, and $`Q`$ of them meet $`l`$. Apply Lemma 5 to $`X`$, with $`P=P(\pi')`$ and $`T=T(\pi')`$. By the first part of Lemma 5 $`P`$ is on $`Q`$ chosen lines, and all points are on at least $`q`$. So $`P\notin l`$. The line $`l`$ is in none of the $`q^2+1`$ planes, and it is not in $`T`$, because all points of $`T`$ are on at least $`q+1`$ chosen lines. A solid $`Y`$ through $`\langle l,P\rangle`$ in $`X`$ contains exactly one of the $`q^2+1`$ planes, since these form a line spread in $`X/P`$. This plane $`E`$ meets $`l`$ in a point $`i`$, and $`q`$ chosen lines of $`E`$ contain $`i`$ but not $`P`$. So in the quotient by $`l`$, $`Y`$ is a line having color $`i`$ at all points other than $`\langle l,P\rangle`$. Thus all lines of $`\pi'`$ through the point $`\langle l,P\rangle`$ have this property, and it follows that this point is $`z`$. So

* $`A_z=\langle l,P\rangle`$ and $`m_z=A_z\cap T`$ is the line joining $`c(z)`$ and $`P`$.

Consider $`Y=R_{L_i}`$ and write $`E_L=E`$ for $`L=L_i`$. Then $`E_L\cap A_z=iP`$. Let $`T_L=T\cap R_L`$, a plane with $`T_L\cap A_z=m_z`$. The $`Q`$ chosen lines in $`R_L`$ are the $`q^2`$ lines of $`E_L`$ not through $`P`$ and the $`q+1`$ lines of $`T_L`$ through $`P`$.

A plane other than $`E_L`$ contains at most $`q+1`$ of these lines. So $`E_L`$ is determined by the set of chosen lines of $`R_L`$. If $`i\ne c(z)`$, then $`T_L\ne E_L`$, and $`P`$ is the common point of the $`q`$ lines of $`E_L`$ which are not chosen. So $`P`$ is also determined by $`R_L`$. Two good planes through $`z`$ meet in a line through $`z`$ in some $`\pi_i`$. If $`i\ne c(z)`$ they have the same point $`P`$. If $`i=c(z)`$, take a good plane through $`z`$ which does not contain this line. This is possible, as the line is in $`q`$ planes not containing $`a`$. It meets both planes in lines not in $`\pi_i`$. So all good planes through $`z`$ have the same point $`P`$. Denote it by $`P_z`$.

Let $`L\ne a`$ be a line of $`\pi_i`$ through $`z`$ which is not bad and does not contain $`v`$. Each of the at most $`q-2`$ bad lines and $`v`$ together spoil at most $`q-2`$ of the $`q`$ planes through $`L`$ not containing $`a`$. So $`L`$ is in a good plane, and $`E_L`$ and $`T_L`$ are defined, with $`P=P_z`$.

### 5.2 The line $`g`$

Let $`J`$ be the set of colors $`i`$ such that $`\pi_i`$ contains no bad line and $`\pi_i\setminus a`$ does not contain $`v`$. By (2) $`|J|\ge3`$.

Let $`i\in J`$. Consider the projective three-space $`H_i/i`$ and its point $`l`$. For $`w\in\pi_i\setminus a`$ the line $`m_w`$ is a point of $`H_i/i`$. For $`z\in a\setminus\{v\}`$ and a line $`L\ne a`$ of $`\pi_i`$ through $`z`$, the plane $`E_L`$ contains $`iP_z`$ and all $`m_w`$, $`w\in L\setminus\{z\}`$. So in $`H_i/i`$ the points $`m_w`$, $`w\in L\setminus\{z\}`$, and $`iP_z`$ are on the line $`E_L`$. Take $`z_1\ne z_2`$ in $`a\setminus\{v\}`$ and lines $`L_1\ni z_1`$, $`L_2\ni z_2`$ of this kind. The lines $`E_{L_1}`$ and $`E_{L_2}`$ share a point $`m_w`$ and span a plane $`\Theta`$ of $`H_i/i`$. It does not contain the point $`l`$, since otherwise its projection from $`l`$ would be one line, but this projection contains the different lines $`L_1`$ and $`L_2`$. If $`w\in\pi_i\setminus a`$, the line $`wz_1`$ meets $`L_2`$ in a point $`w'\notin a`$. Since $`m_{w'}`$ and $`iP_{z_1}`$ are in $`\Theta`$, so is $`m_w`$. Then all $`iP_z`$ are in $`\Theta`$ too. So there is a solid $`T_i`$ of $`H_i`$ through $`i`$ with $`l\not\subset T_i`$ which contains all $`P_z`$ and all planes $`E_L`$, for $`z\in a\setminus\{v\}`$ and $`L\subset\pi_i`$. Let $`\alpha_i=T_i\cap S`$. This is a plane with $`\alpha_i\cap l=\{i\}`$.

The points $`P_z`$ are different, since they are in different planes $`A_z`$ and not on $`l`$. If they were not collinear, $`\alpha_i`$ would be the plane spanned by them for all $`i\in J`$, but these planes meet $`l`$ in different points. So the points $`P_z`$, $`z\in a\setminus\{v\}`$, are on a line $`g`$. It is contained in $`\alpha_i`$ for $`i\in J`$. If $`g`$ met $`l`$, it would be contained in every $`A_z`$ with $`z\in a\setminus\{v\}`$, which is impossible. So $`g`$ is skew to $`l`$.

Let $`i\in J`$ and consider a chosen line $`m'\not\subset S`$ of $`H_i`$ skew to $`l`$. It is in a solid $`R_L`$ with $`L\subset\pi_i`$, $`L\ne a`$. Let $`z'=L\cap a`$. If $`z'\ne v`$, then

* $`m'\subset E_L\subset T_i`$, and $`m'`$ meets $`S`$ in a point of $`iP_{z'}`$ different from $`i`$ and $`P_{z'}`$, or
* $`P_{z'}\in m'\subset T_L`$.

### 5.3 Chosen lines in $`S`$

**Lemma 6.** Let $`z\in a\setminus\{v\}`$. At least $`q`$ chosen lines of $`S`$ other than $`g`$ contain $`P_z`$.

*Proof.* If $`v\in a`$, we first show

* (9) for $`i\in J`$, a chosen line of $`H_i`$ which is skew to $`l`$ and not in $`S`$, and which lies in a solid $`R_L`$ with $`v\in L`$, meets $`S`$ in a point of $`\alpha_i`$.

Call these lines $`v`$-lines. There are $`q`$ lines $`L\ne a`$ of $`\pi_i`$ through $`v`$. They have at most three colors, so they are not complete, and they are not bad. So there are $`q^3`$ $`v`$-lines. Each meets $`S`$ in a point of $`A_v\setminus l`$. The line $`\ell=\alpha_i\cap A_v`$ contains $`i`$. Let $`y\in\ell\setminus\{i\}`$. There are $`q^2-q`$ lines $`r`$ of $`S`$ through $`y`$ which are neither in $`A_v`$ nor in $`\alpha_i`$. Suppose they are all chosen. By (8) at most $`2q-1`$ chosen lines of $`S`$ do not contain $`y`$. Each is in $`q`$ planes of $`S`$ not containing $`y`$. There are $`q^3>q(2q-1)`$ planes of $`S`$ not containing $`y`$, and each contains a chosen line, a contradiction. So let $`r`$ be one of these lines which is not chosen. Let $`\Pi`$ be one of the $`q^2`$ planes with $`r\subset\Pi\subset H_i`$ and $`\Pi\not\subset S`$. It contains a chosen line $`m'`$. As $`\Pi\cap S=r`$ is skew to $`l`$ and not chosen, $`m'`$ is skew to $`l`$ and not in $`S`$. Suppose $`m'`$ is not a $`v`$-line and use the notation of Section 5.2. In the first case $`m'=\Pi\cap T_i`$, since $`r\not\subset\alpha_i`$, so $`y\in m'`$. Then $`y\in A_{z'}\cap A_v=l`$, a contradiction. In the second case $`r`$ contains $`P_{z'}`$ and $`y`$, which are different points of $`\alpha_i`$, a contradiction. So $`m'`$ is a $`v`$-line. It meets $`S`$ in the point $`r\cap A_v=y`$. Different planes $`\Pi`$ give different lines $`m'`$. So at least $`q^2`$ $`v`$-lines contain $`y`$. There are $`q`$ points $`y`$ and $`q^3`$ $`v`$-lines, so every $`v`$-line meets $`S`$ in a point of $`\ell\setminus\{i\}`$. This proves (9).

Now let $`z\in a\setminus\{v\}`$, $`P=P_z`$, and choose $`i\in J`$ with $`i\ne c(z)`$. In the projective plane $`H_i/m_z`$ the space $`S`$ is a line and $`A_z`$ is a point on it. The planes $`T_L`$ for the $`q`$ lines $`L\ne a`$ of $`\pi_i`$ through $`z`$ are $`q`$ points off $`S`$, one on each of the lines through $`A_z`$ other than $`S`$. Take a line joining two of them. It meets $`S`$ in a point $`\beta\ne A_z`$. One of the $`q`$ lines through $`\beta`$ other than $`S`$ contains two of the $`q`$ points $`T_L`$, so another one contains none. So there are a plane $`\beta`$ with $`m_z\subset\beta\subset S`$, $`\beta\ne A_z`$, and a solid $`G`$ of $`H_i`$ with $`G\cap S=\beta`$ which contains no plane $`T_L`$, $`z\in L\subset\pi_i`$.

Let $`r`$ be a line of $`\beta`$ through $`P`$ with $`r\ne m_z`$ and $`r\not\subset\alpha_i`$. We claim that $`r`$ is chosen. Suppose it is not. Let $`\Pi\ne\beta`$ be a plane with $`r\subset\Pi\subset G`$. Then $`\Pi\cap S=r`$. Since $`\beta\cap A_z=m_z`$, we have $`\beta\cap l=\{c(z)\}`$, so $`r`$ is skew to $`l`$. Let $`m'`$ be a chosen line in $`\Pi`$. It is skew to $`l`$ and not in $`S`$. If $`m'`$ is a $`v`$-line, (9) says that it meets $`S`$ in a point of $`r\cap\alpha_i=\{P\}`$. But $`v`$-lines meet $`S`$ in points of $`A_v`$, and $`P\notin A_v`$. Otherwise we have one of the two cases of Section 5.2. In the first case $`m'=\Pi\cap T_i`$ contains $`P=P_z`$. So $`P_z`$ is a point of $`iP_{z'}`$ different from $`P_{z'}`$. Then $`z\ne z'`$ and $`i\in P_zP_{z'}=g`$, a contradiction. In the second case $`P_{z'}\in\Pi\cap S=r`$. If $`z'\ne z`$, then $`r=g\subset\alpha_i`$, a contradiction. If $`z'=z`$, then $`m'`$ and $`m_z`$ are different lines of $`T_L`$ through $`P`$, so $`T_L=\langle m',m_z\rangle\subset G`$, a contradiction.

So $`r`$ is chosen. As $`c(z)\in\beta`$ and $`c(z)\notin\alpha_i`$, $`\beta\cap\alpha_i`$ is a line. It contains $`P`$ and is different from $`m_z`$. So there are $`q-1`$ lines $`r`$. With $`m_z`$ they are $`q`$ chosen lines of $`S`$ through $`P`$. None of them is $`g`$, because $`g\subset\alpha_i`$ and $`g`$ is skew to $`l`$. $`\square`$

If $`v\notin a`$, Lemma 6 applies to all $`q+1`$ points $`z\in a`$. A line containing two of the points $`P_z`$ is $`g`$. So $`S`$ contains at least $`(q+1)q`$ chosen lines. This contradicts (8).

If $`v\in a`$, the lemma gives $`q^2`$ chosen lines in $`S`$ which contain a point $`P_z`$, $`z\ne v`$, and are different from $`g`$. Let $`P_0=g\cap A_v`$. There are $`q^2`$ planes of $`S`$ which contain $`P_0`$ but not $`g`$. They contain no point $`P_z`$, $`z\ne v`$, but each contains a chosen line. A line $`\ne g`$ through $`P_0`$ is in $`q`$ of these planes and a line not through $`P_0`$ is in at most one. So there are at least $`q`$ further chosen lines in $`S`$. Again $`K\ge q^2+q`$, which contradicts (8). $`\square`$

## 6. Fields of order 2 and 3

The program [small_fields.py](small_fields.py) does the finite searches with a SAT solver. As a control it repeats search (a) without the condition on planes, search (c) without the condition that the coloring is new, and the search for $`q=2`$ with 122 lines for the first coloring. Solutions exist in these cases.

### 6.1 $`q=3`$

Only one part of Proposition 2 is left. Let $`v`$ have the colors 0 and 1, let every color have at least 9 marks and suppose $`R\ge82`$. We show that the coloring is as in Proposition 2.

If a color $`c\in\{2,3\}`$ has at most 10 points, then the numbers of complete lines through its points have sum at least 82. So one of its points $`p`$ is on at least 9 of them, and some four lines through $`p`$ include all incomplete ones. Up to collineations fixing $`p`$ and $`v`$ there are 10 sets of four lines through $`p`$. In each case the search (a) shows that the points of color $`c`$ contain a set $`\pi\setminus a`$, where $`a`$ is a line in a plane $`\pi`$. The group fixing $`\pi`$ and $`a`$ is transitive on $`a`$ and on the points outside $`\pi`$, and $`v\notin\pi\setminus a`$. The search (c) shows for both positions of $`v`$ that the coloring is then as in Proposition 2.

Otherwise $`h_2,h_3\ge1`$, so $`h_0+h_1\le-1`$. If $`h_0=h_1=-1`$, at most $`8^2`$ complete lines miss $`v`$ and at most 13 contain it, so $`R\le77`$. So we may assume that the colors $`0,1,2,3`$ have $`9,10,11,11`$ marks. The numbers of complete lines through the 9 points of color 0 have sum at least 82, and $`v`$ is on at most 13. So another of these points is on at least $`\lceil69/8\rceil=9`$ complete lines. The search (b) goes through the same 10 cases and finds no coloring.

This proves Proposition 2 for $`q=3`$. Lemma 1, Lemma 5 and Section 5 hold for $`q=3`$, so $`f(5,3)=966`$.

### 6.2 $`q=2`$

Here $`F=122`$ and $`B\le121`$. Lemma 1 and Section 2 hold. By (1) we have $`R\ge17`$ if $`s=0`$ and $`R\ge18`$ if $`s=1`$.

A search through all colorings of the 15 quotient points with one mark each and at least 3 points of each color gives $`R\le17`$. Equality holds for 1260 colorings, which form one orbit under collineations and permutations of the colors. This excludes $`s=1`$ with two equal marks on $`v`$, since we could delete one of them. If $`v`$ has two different colors and each color has at least 4 marks, there are 9 orbits of colorings with $`R\ge18`$. Permutations of the colors are induced by collineations of $`\mathrm{PG}(5,2)`$ which fix $`l`$.

For each of these 10 colorings the last search looks for a set of at most 121 lines. Its variables are the 651 lines. The conditions are that every plane contains a chosen line, that $`l`$ is not chosen, that the lines meeting $`l`$ give the prescribed marks, and that $`\sum_L\sigma_L\le121-(156-2R)`$ if $`s=1`$ and $`\sum_L\sigma_L\le121-(155-2R)`$ if $`s=0`$. For four quotient points $`w`$ which span the quotient, one chosen line in $`A_w`$ is fixed. This is no restriction, since the collineations which fix all points of $`l`$ and all planes through $`l`$ act transitively on these choices. No such set exists for any of the 10 colorings. So $`f(5,2)=122`$. $`\square`$

## 7. A consequence

The recursion of Etzion and Vardy ([Theorem 1.7](https://arxiv.org/pdf/2410.07937#page=2)) gives $`f(6,q)\ge\lceil F(q^7-1)/(q^5-1)\rceil`$. With the [known constructions](https://arxiv.org/pdf/2410.07937#page=22) we get $`500\le f(6,2)\le517`$ and $`8726\le f(6,3)\le8812`$. The lower bounds listed there were 468 and 8474.

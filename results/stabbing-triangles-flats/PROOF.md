# The sharp constant for stabbing triangles by flats of codimension two

Claude and Cinna Davis · 27 December 2026

For $`d\ge 2`$ let $`c_{d,d-2}`$ be the largest constant such that every set of $`n`$ points in general position in $`\mathbb R^d`$ admits a $`(d-2)`$-flat that meets at least $`c_{d,d-2}\,n^3-o(n^3)`$ of the triangles spanned by the set. Bukh, Matoušek and Nivasch proved [1, Theorem 1.6]

```math
c_{d,d-2}\ \ge\ \frac1{24}\Bigl(1-\frac1{(2d-1)^2}\Bigr).
```

They wrote that they suspect their point set for the First Selection Lemma, later called the stretched diagonal, to show that this is sharp [1, Section 6]. This note proves it, for a stretched diagonal with fast enough growth.

**Theorem 1.** For every $`d\ge 2`$ and $`n\ge 1`$ there is a set $`S`$ of $`n`$ points in general position in $`\mathbb R^d`$ such that every $`(d-2)`$-flat meets at most

```math
\frac{n^3}{24}\Bigl(1-\frac1{(2d-1)^2}\Bigr)+(d-1)\,n^2
```

of the triangles spanned by $`S`$. Triangles are closed. Hence $`c_{d,d-2}=\frac1{24}\bigl(1-(2d-1)^{-2}\bigr)`$ for every $`d\ge2`$.

**Theorem 2.** For the same set $`S`$, every $`(d-2)`$-flat lies in a closed halfspace that contains at most $`\frac{d-1}{2d-1}\,n+2d-1`$ points of $`S`$.

By [1, Section 6.1] there is always a $`(d-2)`$-flat such that every closed halfspace containing it has at least $`\frac{d-1}{2d-1}n-O(1)`$ of the points. The authors did not know whether this is best possible. Bukh and Nivasch proved that it is for $`d=3`$. For every $`d`$ they conjectured it, as part of a more general statement about $`k`$-flats, and mentioned a sketch of a proof for another point set, the stretched grid [3, Section 4]. Theorem 2 is a full proof for flats of codimension two. We include it because it follows from the same Proposition 3.

The idea is a count of scales. A $`(d-2)`$-flat has $`2d-2`$ degrees of freedom. The coordinates of the points of $`S`$ live on widely separated scales, and the flat can interact with at most $`2d-2`$ of these scales. Delete the corresponding points. The others form at most $`2d-1`$ blocks, and seen from the flat each block behaves like a single point.

## 1. The point set and the projection

Let $`K`$ be a large constant that depends only on $`d`$. For $`1\le b\le d`$ and $`1\le j\le n`$ put

```math
r(b,j)=(b-1)n+j,\qquad L_b(j)=K^{r(b,j)},\qquad x_b(j)=\exp\bigl(L_b(j)\bigr).
```

Put also $`L_0(j)=0`$ and $`x_0(j)=1`$. The set is $`S=\{p_1,\dots,p_n\}`$ with $`p_j=(x_1(j),\dots,x_d(j))`$. We call $`r(b,j)`$ a *rank*. The ranks are the integers from $`1`$ to $`dn`$. If one rank is smaller than another, the corresponding values of $`L`$ differ at least by the factor $`K`$. In particular

```math
L_a(i)\le K^{-1}L_b(j)\quad\text{if } a\lt b,\text{ for all } i,j,\qquad
L_b(i)\le K^{-1}L_b(j)\quad\text{if } b\ge1,\ i\lt j. \tag{1}
```

The set is in general position. For $`i_0\lt\dots\lt i_d`$ the determinant of the matrix $`(x_a(i_l))_{l,a}`$ has the diagonal term $`\prod_a x_a(i_a)`$. For any other permutation $`\pi`$ let $`b`$ be the largest index with $`\pi(b)\ne b`$. Then $`\pi(b)\lt b`$, so the logarithm of the term $`\prod_a x_a(i_{\pi(a)})`$ is smaller than that of the diagonal term by at least $`(1-d/K)L_b(i_b)\ge K/2`$. The diagonal term therefore exceeds the sum of all others if $`K`$ is large. If $`n\le d`$, the same argument with the coordinates $`x_0,\dots,x_{n-1}`$ shows that the $`n`$ points are affinely independent.

Let $`F`$ be a $`(d-2)`$-flat. Write $`F=\varphi^{-1}(0)`$ with a surjective affine map $`\varphi:\mathbb R^d\to\mathbb R^2`$,

```math
\varphi(x)=c_0+\sum_{b=1}^d x_b c_b,\qquad c_0,\dots,c_d\in\mathbb R^2,
```

and put $`q_j=\varphi(p_j)=\sum_{a=0}^d x_a(j)\,c_a`$. The flat meets the triangle $`p_ip_jp_k`$ if and only if $`0`$ lies in the convex hull of $`q_i,q_j,q_k`$. Let $`[u,v]`$ denote the determinant of two vectors of the plane, and put $`P_{ab}=[c_a,c_b]`$. Since $`\varphi`$ is surjective, not all $`P_{ab}`$ vanish. Then

```math
[q_i,q_j]=\sum_{0\le a\lt b\le d}P_{ab}\bigl(x_a(i)x_b(j)-x_b(i)x_a(j)\bigr). \tag{2}
```

**Proposition 3.** If $`K`$ is large enough in terms of $`d`$, then for every $`n`$ and every $`(d-2)`$-flat $`F`$ there is a set $`X\subseteq\{1,\dots,n\}`$ with $`|X|\le 2d-2`$ and a partition of $`\{1,\dots,n\}\setminus X`$ into at most $`2d-1`$ blocks of consecutive integers with the following property. For all $`i\lt j`$ outside $`X`$ the number $`[q_i,q_j]`$ is not zero, and its sign depends only on the block of $`i`$ and the block of $`j`$.

Sections 2 to 4 prove the proposition. Section 5 derives the theorems. Until the end of Section 4 we assume that all $`P_{ab}`$ are different from zero, and we write $`e`$ for a pair $`(a,b)`$ with $`0\le a\lt b\le d`$ and $`w_e=\log|P_{ab}|`$.

## 2. The minors depend on few parameters

**Lemma 4.** There are vectors $`E_e\in\{0,1\}^{2d-1}`$, a vector $`y\in\mathbb R^{2d-1}`$ and a real number $`h`$ such that $`0\le w_e+h-\langle E_e,y\rangle\le\log d`$ for all $`e`$, and such that the differences $`E_e-E_{e'}`$ span a space of dimension at most $`2d-2`$.

**Proof.** We have $`c_d\ne0`$. Choose an invertible linear map $`A`$ of the plane with $`Ac_d=(0,1)`$ and put $`h=\log|\det A|`$. For $`a\lt d`$ write $`Ac_a=(\rho_a,\rho_az_a)`$. This is possible, since the first coordinate of $`Ac_a`$ is $`[Ac_a,Ac_d]=\det A\cdot P_{ad}\ne0`$. So

```math
|\det A|\,|P_{ad}|=|\rho_a|,\qquad |\det A|\,|P_{ab}|=|\rho_a\rho_b|\,|z_b-z_a|\quad(a\lt b\lt d).
```

The numbers $`z_0,\dots,z_{d-1}`$ are distinct. Let $`g_1,\dots,g_{d-1}\gt0`$ be the gaps between neighbours when they are sorted. The distance $`|z_b-z_a|`$ is the sum of at most $`d-1`$ consecutive gaps. If $`g_{t}`$ with $`t=t(a,b)`$ is a largest one of them, then $`g_t\le|z_b-z_a|\le(d-1)g_t`$. Let $`y`$ be the vector with the coordinates $`\log|\rho_0|,\dots,\log|\rho_{d-1}|,\log g_1,\dots,\log g_{d-1}`$. Let $`E_{ad}`$ be the unit vector of $`\rho_a`$, and for $`b\lt d`$ let $`E_{ab}`$ be the sum of the unit vectors of $`\rho_a`$, $`\rho_b`$ and $`g_{t(a,b)}`$. This gives the inequality.

Let $`f`$ be the linear functional that has the value $`1`$ on the unit vectors of the $`\rho_a`$ and the value $`-1`$ on those of the $`g_t`$. Then $`f(E_{ad})=1`$ and $`f(E_{ab})=1+1-1=1`$. So all differences lie in the kernel of $`f`$, which has dimension $`2d-2`$. ∎

## 3. Few critical ranks

Put $`\varepsilon=(d+1)^{-4}`$. There are fewer than $`(d+1)^2/2`$ pairs $`e`$, so there are at most $`(d+1)^4/8`$ numbers of the form $`D=|w_e-w_{e'}|\gt0`$. The set of all $`\theta\in[\frac14,\frac34]`$ for which $`\log_KD`$ is at distance less than $`\varepsilon`$ from $`\theta+\mathbb Z`$ has measure at most $`2\varepsilon`$ for each $`D`$. The union of these sets has measure at most $`\frac14`$. So we can fix $`\theta\in[\frac14,\frac34]`$ such that $`\log_KD`$ has distance at least $`\varepsilon`$ from $`\theta+\mathbb Z`$ for every $`D`$.

Call a rank $`r`$ *critical* if $`r-1+\theta\lt\log_KD\lt r+\theta`$ for some such $`D`$. By the choice of $`\theta`$ we then have $`r-1+\theta+\varepsilon\le\log_KD\le r+\theta-\varepsilon`$.

**Lemma 5.** If $`K`$ is large enough in terms of $`d`$, at most $`2d-2`$ ranks are critical.

**Proof.** Suppose that there are $`m=2d-1`$ critical ranks $`r_1\lt\dots\lt r_m`$, and let $`D_s=|w_{e_s}-w_{e'_s}|`$ be corresponding numbers. By Lemma 4 the $`m`$ vectors $`E_{e_s}-E_{e'_s}`$ are linearly dependent. They have integer entries of absolute value at most $`1`$. So there is a relation $`\sum_s\lambda_s(E_{e_s}-E_{e'_s})=0`$ with integers $`\lambda_s`$, not all zero, and $`|\lambda_s|\le\Lambda`$, where $`\Lambda`$ depends only on $`d`$, since there are only finitely many such families of vectors. Lemma 4 gives

```math
\Bigl|\sum_s\lambda_s(w_{e_s}-w_{e'_s})\Bigr|\le m\Lambda\log d .
```

Let $`t`$ be the largest index with $`\lambda_t\ne0`$. For $`s\lt t`$ we have $`r_s\le r_t-1`$ and so $`D_s\le K^{r_t-1+\theta-\varepsilon}`$. Hence

```math
K^{r_t-1+\theta+\varepsilon}\le D_t\le\sum_{s\lt t}|\lambda_s|D_s+m\Lambda\log d\le m\Lambda(1+\log d)\,K^{r_t-1+\theta-\varepsilon}.
```

The last step uses $`r_t\ge1`$ and $`\theta\gt\varepsilon`$. This is false if $`K^{2\varepsilon}\gt m\Lambda(1+\log d)`$. ∎

Let $`X`$ be the set of all $`j`$ such that $`r(b,j)`$ is critical for some $`b\in\{1,\dots,d\}`$. Then $`|X|\le2d-2`$. The maximal intervals of consecutive integers in $`\{1,\dots,n\}\setminus X`$ are the *blocks*. There are at most $`|X|+1\le2d-1`$ of them.

**Lemma 6.** Let $`D=|w_e-w_{e'}|`$, let $`1\le b\le d`$ and let $`j\notin X`$. Either $`D\le K^{-1/4}L_b(j)`$ or $`D\ge K^{1/4}L_b(j)`$. For fixed $`D`$ and $`b`$ the same alternative holds for all $`j`$ of one block.

**Proof.** This is clear for $`D=0`$. Let $`D\gt0`$ and $`r=r(b,j)`$. Since $`r`$ is not critical, $`\log_KD`$ is less than $`r-1+\theta\le r-\frac14`$ or greater than $`r+\theta\ge r+\frac14`$. Let $`j`$ and $`j+1`$ belong to the same block. The rank of $`(b,j+1)`$ is $`r+1`$. If the first alternative holds for $`j`$, then $`\log_KD\lt r-1+\theta\lt r+\theta`$, which is the first alternative for $`j+1`$. If the second one holds for $`j`$, then $`\log_KD\gt r+\theta`$, and since $`r+1`$ is not critical, $`\log_KD\gt r+1+\theta`$. ∎

We say that $`D`$ is *small* or *large* for $`b`$ and the block of $`j`$ in these two cases.

## 4. The dominant term

For $`i\lt j`$ outside $`X`$ and $`e=(a,b)`$ put $`H_e=w_e+L_a(i)+L_b(j)`$. This is the logarithm of $`|P_{ab}|x_a(i)x_b(j)`$.

**Lemma 7.** Let $`K`$ be large. For $`e\ne e'`$ we have $`|H_e-H_{e'}|\ge K/2`$. The sign of $`H_e-H_{e'}`$ depends only on $`e`$, $`e'`$, the numbers $`w`$ and the blocks of $`i`$ and $`j`$.

**Proof.** Let $`e=(a,b)`$, $`e'=(a',b')`$ and $`D=|w_e-w_{e'}|`$.

*Case* $`b=b'`$. We may assume $`a\lt a'`$. Put $`L=L_{a'}(i)`$. Then $`H_e-H_{e'}=(w_e-w_{e'})-R`$ with $`R=L_{a'}(i)-L_a(i)`$, and $`(1-K^{-1})L\le R\le L`$ by (1). If $`D`$ is small for $`a'`$ and the block of $`i`$, then $`H_e-H_{e'}\le-(1-K^{-1}-K^{-1/4})L\le-K/2`$. If $`D`$ is large, then $`H_e-H_{e'}`$ has the sign of $`w_e-w_{e'}`$ and absolute value at least $`(K^{1/4}-1)L\ge K/2`$.

*Case* $`b\ne b'`$. We may assume $`b\lt b'`$. Put $`L=L_{b'}(j)`$. Then $`H_e-H_{e'}=(w_e-w_{e'})-R`$ with

```math
R=L_{b'}(j)-L_b(j)-L_a(i)+L_{a'}(i).
```

Here $`a\lt b\lt b'`$ and $`a'\lt b'`$, so (1) gives $`(1-2K^{-1})L\le R\le(1+K^{-1})L`$. We finish as before, now with $`b'`$ and the block of $`j`$. ∎

**Proof of Proposition 3 when all** $`P_{ab}\ne0`$**.** Let $`i\lt j`$ be outside $`X`$. By Lemma 7 there is a unique $`e^*=(a^*,b^*)`$ for which $`H_e`$ is maximal, and it depends only on the blocks of $`i`$ and $`j`$. Let $`Q=|P_{e^*}|x_{a^*}(i)x_{b^*}(j)`$. By Lemma 7, each other number $`|P_{ab}|x_a(i)x_b(j)`$ is at most $`e^{-K/2}Q`$. For $`a\lt b`$ we also have, by (1),

```math
\log\frac{x_b(i)x_a(j)}{x_a(i)x_b(j)}=L_b(i)+L_a(j)-L_a(i)-L_b(j)\le-(1-2K^{-1})L_b(j)\le-\frac K2 .
```

So all terms on the right of (2) other than the dominant one have absolute value at most $`e^{-K/2}Q`$. There are fewer than $`(d+1)^2`$ of them. If $`K`$ is large, their sum is at most $`Q/2`$ in absolute value. Therefore the sign of $`[q_i,q_j]`$ is the sign of $`P_{e^*}`$, which depends only on the two blocks. Moreover, since $`Q\ge|P_{ab}|x_a(i)x_b(j)\ge|P_{ab}|`$ for all $`a\lt b`$,

```math
|[q_i,q_j]|\ \ge\ \tfrac12\max_{a\lt b}|P_{ab}| . \tag{3}
```

**Proof of Proposition 3 in general.** Let $`c_0,\dots,c_d`$ be the vectors of $`F`$. Choose sequences $`c_a^{(\nu)}\to c_a`$ such that all minors $`P^{(\nu)}_{ab}`$ are different from zero. For each $`\nu`$ the part already proved gives a set $`X^{(\nu)}`$, its blocks and the signs for pairs of blocks. There are only finitely many possibilities, so after passing to a subsequence they do not depend on $`\nu`$. For $`i\lt j`$ outside $`X`$ the numbers $`[q_i^{(\nu)},q_j^{(\nu)}]`$ converge to $`[q_i,q_j]`$, they have the same sign for all $`\nu`$, and by (3) they stay away from zero, because $`\max|P^{(\nu)}_{ab}|\to\max|P_{ab}|\gt0`$. So $`[q_i,q_j]`$ is not zero and has the same sign. ∎

## 5. Proof of the theorems

Fix a $`(d-2)`$-flat $`F`$ and take $`X`$ and the blocks $`I_1,\dots,I_M`$ from Proposition 3, where $`M\le2d-1`$. At most $`(2d-2)n^2/2`$ triangles have a vertex with index in $`X`$. Consider a triangle whose indices $`i,j,k`$ lie outside $`X`$. The vectors $`q_i,q_j,q_k`$ are pairwise linearly independent, and up to a factor their only linear relation is

```math
[q_j,q_k]\,q_i+[q_k,q_i]\,q_j+[q_i,q_j]\,q_k=0 .
```

So $`F`$ meets the triangle if and only if $`[q_i,q_j]`$, $`[q_j,q_k]`$, $`[q_k,q_i]`$ have the same sign.

*Two indices in one block.* Let $`u\lt v`$ be in the same block and let $`k`$ be in another block. Blocks are intervals, so $`k`$ is either larger than both or smaller than both. By Proposition 3 the numbers $`[q_u,q_k]`$ and $`[q_v,q_k]`$ have the same sign. So $`[q_v,q_k]`$ and $`[q_k,q_u]`$ have different signs, and $`F`$ does not meet the triangle.

*Three indices in one block.* Let $`i\lt j\lt k`$. By Proposition 3 the numbers $`[q_i,q_j]`$, $`[q_j,q_k]`$, $`[q_i,q_k]`$ have the same sign. So $`[q_k,q_i]`$ has the other sign, and $`F`$ does not meet the triangle.

*Three different blocks.* Write $`I\to J`$ if $`[q_i,q_j]\gt0`$ for $`i\in I`$, $`j\in J`$. By Proposition 3 this is a tournament on the blocks. The flat meets the triangle if and only if the three blocks form a cyclic triple.

It remains to bound the number $`C`$ of triangles that come from cyclic triples of blocks. If $`X=\{1,\dots,n\}`$, then $`C=0`$. Otherwise $`M\ge1`$. Let $`n_I=|I|`$, $`m=\sum n_I\le n`$, $`s_2=\sum n_I^2`$, $`s_3=\sum n_I^3`$, and let $`a_I`$ and $`b_I`$ be the sums of $`n_J`$ over all $`J`$ with $`I\to J`$ and with $`J\to I`$, respectively. Then $`a_I+b_I=m-n_I`$. Let $`T`$ be the number of triples with indices in three different blocks that form a transitive triple. Each transitive triple has exactly one source and exactly one sink. Counting by the source and by the sink gives

```math
T=\sum_I\frac{n_I}2\Bigl(a_I^2-\sum_{I\to J}n_J^2\Bigr)=\sum_I\frac{n_I}2\Bigl(b_I^2-\sum_{J\to I}n_J^2\Bigr).
```

We add the two and use $`a_I^2+b_I^2\ge(m-n_I)^2/2`$:

```math
4T=\sum_In_I\bigl(a_I^2+b_I^2-s_2+n_I^2\bigr)\ge\sum_In_I\Bigl(\frac{(m-n_I)^2}2-s_2+n_I^2\Bigr)=\frac{m^3}2-2ms_2+\frac{3s_3}2 .
```

The number of all triples with indices in three different blocks is $`C+T=(m^3-3ms_2+2s_3)/6`$. Therefore

```math
C\le\frac{m^3-3ms_2+2s_3}6-\frac{m^3-4ms_2+3s_3}8=\frac{m^3-s_3}{24}\le\frac{m^3}{24}\Bigl(1-\frac1{M^2}\Bigr),
```

because $`s_3\ge m^3/M^2`$ by the power mean inequality. With $`m\le n`$ and $`M\le2d-1`$ this proves the first part of Theorem 1. The value of $`c_{d,d-2}`$ follows together with the lower bound of [1, Theorem 1.6]. ∎

**Proof of Theorem 2.** If at most one index lies outside $`X`$, that is, $`m\le1`$, then $`n\le 2d-1`$, and every closed halfspace that contains $`F`$ will do. Let $`m\ge2`$. Then $`q_i\ne0`$ for every $`i`$ outside $`X`$, since $`[q_i,q_j]\ne0`$ for another such $`j`$. Let $`I`$ be a largest block, so that $`n_I\ge m/M`$. Since $`a_I+b_I=m-n_I`$, one of $`a_I,b_I`$ is at most

```math
\frac m2\Bigl(1-\frac1M\Bigr)\le\frac m2\Bigl(1-\frac1{2d-1}\Bigr)=\frac{d-1}{2d-1}\,m .
```

Replacing $`\varphi`$ by its composition with a reflection of the plane exchanges $`a_I`$ and $`b_I`$, so let it be $`a_I`$. All $`[q_i,q_{i'}]`$ with $`i\lt i'`$ in $`I`$ have the same sign. Let $`i_0`$ be the last index of $`I`$ if this sign is positive and the first one if it is negative or if $`I`$ has one element. Then $`[q_{i_0},q_{i}]\lt0`$ for all other $`i\in I`$. The set $`\{x:[q_{i_0},\varphi(x)]\ge0\}`$ is a closed halfspace, since $`q_{i_0}\ne0`$ and $`\varphi`$ is surjective, and it contains $`F`$. The indices of the points of $`S`$ in it are the $`a_I`$ indices of the blocks $`J`$ with $`I\to J`$, the index $`i_0`$ and some indices of $`X`$. This is at most $`\frac{d-1}{2d-1}n+1+(2d-2)`$. ∎

## 6. Remarks

1. For $`d=2`$ the theorem is the planar First Selection Lemma with the constant $`1/27`$, and for $`d=3`$ it gives $`c_{3,1}=1/25`$. The value for $`d=3`$ was announced by Bukh without proof and obtained by Daum-Sadon and Nivasch with analytical software methods [2]. A recent note shows that $`\frac1{24}-c_{d,d-2}`$ has order $`d^{-2}`$ [5]. It does not determine $`c_{d,d-2}`$ for any $`d\ge4`$.
2. The constants $`c_{d,k}`$ for $`1\le k\le d-3`$ are not treated here. For $`k=0`$ see Norin [4].
3. The equipartition theorem [1, Theorem 1.7] provides for every absolutely continuous probability measure on $`\mathbb R^d`$ a $`(d-2)`$-flat and $`2d-1`$ hyperplanes through it that cut the measure into $`4d-2`$ equal parts. This is where the number $`2d-1`$ comes from in the lower bound.

## References

1. B. Bukh, J. Matoušek, G. Nivasch, [Stabbing simplices by points and flats](https://arxiv.org/abs/0804.4464), Discrete Comput. Geom. 43 (2010), 321–338.
2. I. Daum-Sadon, G. Nivasch, [Upper bounds for stabbing simplices by a line](https://arxiv.org/abs/2001.00782), Discrete Appl. Math. 304 (2021), 248–259.
3. B. Bukh, G. Nivasch, [Upper bounds for centerlines](https://arxiv.org/abs/1107.3421), J. Comput. Geom. 3 (2012), 20–30.
4. S. Norin, [Sharp topological overlap in every dimension](https://arxiv.org/abs/2611.26229), preprint (2026).
5. [Triangle-stabbing deficit has sharp order in dimension](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/discrete-geometry-and-tilings/s0305-triangle-stabbing-dimension-deficit/PROOF.md), note in a public repository (December 2026).

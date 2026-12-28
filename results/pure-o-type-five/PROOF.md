# Pure O-sequences of type five in three variables

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3505](https://github.com/1337isnot1337/solved-conjectures/issues/3505)

[Boij, Migliore, Miró-Roig, Nagel and Zanello, Question 9.1(b)](https://arxiv.org/pdf/1003.3825#page=74), ask whether the largest type forcing unimodality for pure O-sequences of codimension three coincides with the largest type forcing it for arbitrary Artinian level algebras of codimension three. They conjecture that it does not. We prove this.

## 1. Statements

An order ideal of monomials is a finite set closed under taking divisors. It is pure of type $`t`$ and socle degree $`e`$ if it has exactly $`t`$ maximal monomials, all of degree $`e`$. The numbers $`h_l`$ of its members of degree $`l`$ form a pure O-sequence. This is the Hilbert function of a level algebra of type $`t`$, the quotient of the polynomial ring by the monomials outside the order ideal.

**Theorem 1.** Every pure O-sequence of type five in at most three variables is unimodal.

**Corollary 2.** The answer to Question 9.1(b) is no.

*Proof of the corollary.* [Weiss](https://arxiv.org/pdf/0708.3354#page=152) constructed level algebras of codimension three with non-unimodal Hilbert functions for every type $`t\ge5`$. So no type larger than four forces unimodality for level algebras of codimension three. Type five does so for pure O-sequences by Theorem 1. ∎

[Types up to four force unimodality for all level algebras of codimension three](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/PROOF.md), so there the largest type is exactly four. For pure O-sequences it is at least five by Theorem 1, and at most twelve by [examples of type thirteen](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s0527-random-pure-o-sequence-nonunimodality/boij-migliore-miro-roig-nagel-zanello-positive-density-nonunimodal-pure-o-sequences.md).

We write $`P(n)=\binom{n+2}2`$ and $`\Phi_d(n)=d(n+1)-\binom d2`$.

## 2. A fall followed by a rise

Let $`h`$ be a pure O-sequence of type five and socle degree $`e`$ in the variables $`x,y,z`$, and suppose that it is not unimodal. Then $`h_{a-1}\gt h_a`$ and $`h_{b-1}\lt h_b`$ for some $`a\lt b\le e`$. Put
```math
i=b-1,\qquad m=e-i\ge1 .
```
[Section 2 of the proof for level algebras](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/PROOF.md#2-a-fall-followed-by-a-rise) shows for every level algebra of codimension at most three with such a fall and rise that there is an integer $`d`$ with
```math
h_i\ge\Phi_d(i)+P(m),\qquad d\ge m+2,\qquad i\ge m+d .
```
The type plays no role in these three inequalities. Since $`\Phi_d(n)`$ increases with $`n`$,
```math
\Phi_d(i)\ge\Phi_d(m+d)=\frac{d(2m+d+3)}2\ge\frac{(m+2)(3m+5)}2 .
```
It follows that
```math
i\ge2m+2,\qquad 5P(m)-h_i\le4P(m)-\frac{(m+2)(3m+5)}2=\frac{(m+2)(m-1)}2 .
\tag{1}
```

## 3. Five triangles

Let $`x^{a_j}y^{b_j}z^{c_j}`$ for $`1\le j\le5`$ be the maximal monomials, numbered so that $`c_1\ge c_2\ge\cdots\ge c_5`$. Let
```math
\Delta_j=\{(p,q,r)\in\mathbb Z^3:\ p+q+r=i,\ p\le a_j,\ q\le b_j,\ r\le c_j\}.
```
Negative coordinates are allowed. As $`a_j+b_j+c_j-i=m`$, the set $`\Delta_j`$ has $`P(m)`$ points. For $`0\le\rho\le m`$ its *row* $`r=c_j-\rho`$ has $`m+1-\rho`$ points, and there are no other rows. The row $`r=c_j`$ is the top row.

We identify a monomial with its exponent. The monomials of degree $`i`$ in the order ideal are the points of $`\Delta_1\cup\cdots\cup\Delta_5`$ with nonnegative coordinates. Let
```math
E_j=\{u\in\Delta_j:\ u\text{ has a negative coordinate, or }u\in\Delta_k\text{ for some }k\lt j\}.
```
Counting each monomial in the first triangle that contains it, we get
```math
\sum_{j=1}^5|E_j|=5P(m)-h_i .
\tag{2}
```
Let $`\sigma_j`$ be the number of points of $`E_j`$ in the top row of $`\Delta_j`$. Let $`w_j`$ be the number of points $`(p,q,-1)`$ in $`\Delta_j`$ with $`p,q\ge0`$.

**Lemma 3.** We have $`\sum_j(\sigma_j+w_j)\ge5(m+1)+1`$.

*Proof.* Let $`Z`$ be the number of monomials of degree $`i+1`$ in the order ideal that are not divisible by $`z`$. Let $`T`$ be the number of monomials $`u`$ of degree $`i`$ in the order ideal such that $`zu`$ is not in it. Division by $`z`$ shows that $`h_{i+1}-h_i=Z-T`$, so $`Z-T\ge1`$.

If $`x^py^q`$ is counted in $`Z`$, then it divides some maximal monomial, and $`(p,q,-1)\in\Delta_j`$ for the corresponding $`j`$. Hence $`Z\le\sum_jw_j`$.

Let $`u`$ be a point of the top row of $`\Delta_j`$ that is not in $`E_j`$. It is a monomial of the order ideal. If $`zu`$ were in the order ideal, then $`u\in\Delta_k`$ for some $`k`$ with $`c_k\ge c_j+1`$. Then $`k\lt j`$ and $`u\in E_j`$, a contradiction. So $`u`$ is counted in $`T`$. The same $`u`$ does not arise from two indices $`j\lt j'`$, because $`u\in\Delta_j`$ would give $`u\in E_{j'}`$. Hence $`T\ge\sum_j(m+1-\sigma_j)`$. ∎

## 4. One triangle

**Lemma 4.** For $`1\le j\le5`$ we have
```math
2|E_j|\ \ge\ \frac{(\sigma_j+w_j)^2}{j+2} .
```

*Proof.* We omit the index $`j`$ from $`a,b,c,\sigma,w`$.

*Triangles on intervals.* Let $`I`$ be a set of $`s\ge1`$ consecutive points in a row $`r=r_0`$ of $`\Delta_j`$. Let $`p_1`$ and $`q_1`$ be the largest values of $`p`$ and $`q`$ on $`I`$. Then $`p_1+q_1=i-r_0+s-1`$. Let $`T(I)`$ be the set of points of $`\Delta_j`$ with $`p\le p_1`$, $`q\le q_1`$ and $`r\le r_0`$. It has $`s-\rho`$ points in the row $`r=r_0-\rho`$ for $`0\le\rho\lt s`$, hence $`s(s+1)/2`$ points. On $`T(I)`$ we have $`p\ge i-r_0-q_1`$, which is the least value of $`p`$ on $`I`$. So the values of $`p`$ on $`T(I)`$ are those on $`I`$. In particular $`T(I)`$ and $`T(I')`$ are disjoint if $`I`$ and $`I'`$ are disjoint intervals of the same row. We put $`T(\varnothing)=\varnothing`$.

*The top row.* The points of $`\Delta_j`$ with $`p\le-1`$, those with $`q\le-1`$, and those in $`\Delta_k`$ for a fixed $`k\lt j`$ form $`k_0=j+1`$ subsets of $`E_j`$. Each is given in $`\Delta_j`$ by upper bounds on $`p`$ and $`q`$, because $`c_k\ge c_j`$. So each meets the top row in an interval, possibly empty, and contains the triangle $`T`$ on this interval. Every point of $`E_j`$ in the top row lies in one of these intervals, since $`c\ge0`$. Order the intervals by their left endpoints and let each of them keep only the points to the right of all earlier ones. We obtain disjoint intervals $`I_1,\ldots,I_{k_0}`$ with the same union. Let $`s_\nu\ge0`$ be the size of $`I_\nu`$. Then
```math
\sum_{\nu=1}^{k_0}s_\nu=\sigma\le m+1,
```
and the disjoint sets $`T(I_\nu)`$ are contained in $`E_j`$.

*The points with* $`r\lt0`$. Put $`\rho_0=c+1\ge1`$ and $`\gamma=\max(0,m+1-\rho_0)`$. The rows $`\rho\ge\rho_0`$ of $`\Delta_j`$ are those with $`r\lt0`$. They belong to $`E_j`$ and have $`\gamma(\gamma+1)/2`$ points. The row $`r=-1`$ has $`\gamma`$ points, and so $`w\le\gamma`$.

In the rows $`\rho\lt\rho_0`$ the set $`T(I_\nu)`$ has
```math
\sum_{0\le\rho\lt\min(s_\nu,\rho_0)}(s_\nu-\rho)\ \ge\ F(s_\nu),\qquad
F(s)=\begin{cases}s^2/2&(0\le s\le\rho_0),\\ \rho_0s-\rho_0^2/2&(s\ge\rho_0)\end{cases}
```
points. The function $`F`$ is convex on $`[0,\infty)`$, since its derivative is $`\min(s,\rho_0)`$. We conclude
```math
2|E_j|\ \ge\ 2\sum_{\nu=1}^{k_0}F(s_\nu)+\gamma^2\ \ge\ 2k_0F(\sigma/k_0)+\gamma^2 .
\tag{3}
```

*Case* $`\sigma\le k_0\rho_0`$. Then (3) and the Cauchy–Schwarz inequality give
```math
2|E_j|\ge\frac{\sigma^2}{k_0}+\gamma^2\ge\frac{(\sigma+\gamma)^2}{k_0+1}\ge\frac{(\sigma+w)^2}{j+2} .
```

*Case* $`\sigma\gt k_0\rho_0`$ *and* $`j\ge2`$. Put $`X=m+1`$. We have $`\rho_0\lt\sigma/k_0\lt X`$, so $`\gamma=X-\rho_0`$. For real $`\rho`$ let
```math
G(\rho)=2\sigma\rho-k_0\rho^2+(X-\rho)^2-\frac{(\sigma+X-\rho)^2}{k_0+1} .
```
By (3) it suffices to show that $`G(\rho_0)\ge0`$. The coefficient of $`\rho^2`$ in $`G`$ is $`1-k_0-\frac1{k_0+1}\lt0`$, so $`G`$ is concave. We have $`G(0)=X^2-\frac{(\sigma+X)^2}{k_0+1}\ge0`$, since $`\sigma\le X`$ and $`k_0+1=j+2\ge4`$. With $`v=\sigma/k_0`$ we have
```math
G(v)=\frac{\sigma^2}{k_0}+(X-v)^2-\frac{(\sigma+X-v)^2}{k_0+1}\ge0
```
by the Cauchy–Schwarz inequality. As $`0\lt\rho_0\lt v`$, the claim follows.

*Case* $`j=1`$. Now $`E_1`$ consists of the points of $`\Delta_1`$ with a negative coordinate, and $`k_0=2`$. If $`w=0`$, then the two disjoint triangles $`T(I_1),T(I_2)`$ give $`2|E_1|\ge s_1^2+s_2^2\ge\sigma^2/2`$. Let $`w\gt0`$. Then $`c\lt m`$. By (1),
```math
a+b+c=i+m\ge3m+2,
```
so $`a`$ and $`b`$ are not both less than $`m`$. By symmetry let $`b\ge m`$. On $`\Delta_1`$ we have $`q\ge i-a-c=b-m\ge0`$. So the $`\sigma`$ points of $`E_1`$ in the top row are those with $`p\le-1`$. They form an interval $`I`$, and $`p\le-1`$ on $`T(I)`$. The points $`(p,q,-1)`$ in $`\Delta_1`$ with $`p\ge0`$ form an interval $`J`$ of size $`w`$, and $`T(J)`$ is contained in $`E_1`$ with $`p\ge0`$. Therefore $`T(I)`$ and $`T(J)`$ are disjoint and
```math
2|E_1|\ge\sigma^2+w^2\ge\frac{(\sigma+w)^2}2 .
```
∎

## 5. Conclusion

We have $`\sum_{j=1}^5(j+2)=25`$. By (2), Lemma 4, the Cauchy–Schwarz inequality and Lemma 3,
```math
2\bigl(5P(m)-h_i\bigr)=2\sum_{j=1}^5|E_j|\ \ge\ \sum_{j=1}^5\frac{(\sigma_j+w_j)^2}{j+2}
\ \ge\ \frac1{25}\Bigl(\sum_{j=1}^5(\sigma_j+w_j)\Bigr)^2\ \gt\ (m+1)^2 .
```
But (1) says that the left side is at most $`(m+2)(m-1)`$, which is less than $`(m+1)^2`$. This contradiction proves Theorem 1. ∎

For type six the same comparison gives no contradiction. The exact largest type for pure O-sequences in three variables, Question 9.1(a), stays open between five and twelve.

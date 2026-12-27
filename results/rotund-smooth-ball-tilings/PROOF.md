# A strictly convex and smooth normed space tiled by disjoint balls: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

All spaces are real. A normed space is **rotund** (strictly convex) if $`\|x\|=\|y\|=\|(x+y)/2\|=1`$ implies $`x=y`$. It is **smooth** if its norm is Gâteaux differentiable at every nonzero point. A **tiling by balls** is a cover of the space by at least two closed balls of positive radius whose interiors are pairwise disjoint.

**Theorem 1.** Let $`Y`$ be a normed space. There are a normed space $`X`$ that contains $`Y`$ isometrically and a set $`D\subset X`$ such that

1. $`\|d-d'\|\gt2`$ for all distinct $`d,d'\in D`$, and
2. every $`x\in X`$ satisfies $`\|x-d\|\le1`$ for some $`d\in D`$.

So the closed unit balls centred at $`D`$ are pairwise disjoint and tile $`X`$. If $`Y`$ is rotund, then $`X`$ can be taken rotund. If $`Y`$ is smooth, then $`X`$ can be taken smooth. If $`Y`$ is both, then $`X`$ can be taken to be both.

**Corollary 2.** There is a rotund and smooth normed space of density $`\mathfrak c`$ that has a tiling by pairwise disjoint closed balls of radius 1.

The space $`X`$ constructed here is never complete (Section 5).

## 1. The construction

For a set $`J`$ let $`Y\oplus\mathbb R^{(J)}`$ be the vector space of all $`z=z_Y+\sum_{i\in J}z(i)e_i`$ with $`z_Y\in Y`$ and only finitely many $`z(i)\ne0`$.

We construct sets $`\emptyset=J_0\subset J_1\subset J_2\subset\cdots`$, norms $`\|\cdot\|_n`$ on $`X_n=Y\oplus\mathbb R^{(J_n)}`$, and points $`x_i`$ for $`i\in\bigcup_nJ_n`$. If $`i\in J_{n+1}\setminus J_n`$, then $`x_i\in X_n`$. In particular $`x_i(i)=0`$. Put $`d_i=x_i+e_i`$. The norm $`\|\cdot\|_0`$ is the norm of $`Y`$. For every $`n`$ the following hold.

- **(a)** $`\|\cdot\|_{n+1}`$ extends $`\|\cdot\|_n`$.
- **(b)** $`\|z\|_n^2\ge\|z_Y\|^2+\sum_{i\in J_n}z(i)^2`$ for all $`z\in X_n`$.
- **(c)** $`\|e_i\|_n=1`$ for all $`i\in J_n`$.
- **(d)** $`\|d_i-d_k\|_n\gt2`$ for all distinct $`i,k\in J_n`$.
- **(e)** If $`Y`$ is rotund, so is $`X_n`$. If $`Y`$ is smooth, so is $`X_n`$.

For $`n=0`$ there is nothing to prove. Suppose that step $`n`$ is done, and let

```math
U=\{x\in X_n:\ \|x-d_i\|_n\gt1\ \text{ for all } i\in J_n\}
```

be the set of points not yet covered. Take a set $`I`$ disjoint from $`J_n`$ and a bijection $`j\mapsto x_j`$ from $`I`$ onto $`U`$, and put $`J_{n+1}=J_n\cup I`$. The new norm is defined in Section 3.

**The theorem follows from (a)–(e).** Let $`X=\bigcup_nX_n`$ with the common norm $`\|\cdot\|`$, and let $`D=\{d_i\}`$. Condition 1 is (d). For condition 2 let $`x\in X_n`$. Either $`\|x-d_i\|\le1`$ for some $`i\in J_n`$, or $`x\in U`$. In the second case $`x=x_j`$ for some $`j\in J_{n+1}`$, and $`\|x-d_j\|=\|e_j\|=1`$. Rotundity and smoothness are statements about two vectors at a time, so they pass from the spaces $`X_n`$ to $`X`$. Two closed unit balls with a common point have centres at distance at most 2, so the balls centred at $`D`$ are pairwise disjoint. There are at least two of them, because $`X`$ is unbounded.

## 2. Functionals for the new pairs

Write $`z\in X_{n+1}`$ as $`z=u+\sum_{j\in I}z(j)e_j`$ with $`u\in X_n`$, and put

```math
q(z)=\|u\|_n^2+\sum_{j\in I}z(j)^2 .
```

Then $`\sqrt q`$ is a norm on $`X_{n+1}`$, and by (b)

```math
q(z)\ \ge\ \|z_Y\|^2+\sum_{i\in J_{n+1}}z(i)^2 . \qquad (1)
```

Let $`\mathcal P`$ contain all pairs $`(i,j)`$ with $`i\in J_n`$ and $`j\in I`$, and exactly one of $`(i,j)`$, $`(j,i)`$ for any two distinct $`i,j\in I`$. A pair $`(i,j)\in\mathcal P`$ has **type A** if $`i\in J_n`$ and $`x_j(i)\ne0`$. All other pairs have **type B**.

**Lemma 3.** For every $`p=(i,j)\in\mathcal P`$ there is a linear functional $`\lambda_p`$ on $`X_{n+1}`$ such that

- **(i)** $`\lambda_p(d_i-d_j)\gt2`$;
- **(ii)** $`|\lambda_p(z)|\le1`$ whenever $`q(z)\le1`$ and $`z(j)=0`$;
- **(iii)** if $`p`$ has type B, then also $`|\lambda_p(z)|\le1`$ whenever $`q(z)\le1`$ and $`z(i)=0`$;
- **(iv)** $`|\lambda_p(z)|\le3\sqrt{q(z)}`$ for all $`z`$.

*Proof for type A.* Since $`x_j\in U`$, the number $`s=\min(1,\|d_i-x_j\|_n-1)`$ is positive. By the Hahn–Banach theorem there is a functional $`f`$ of norm 1 on $`X_n`$ with $`f(d_i-x_j)=\|d_i-x_j\|_n`$. Let

```math
\lambda_p(z)=\left(1-\frac s4\right)\left(f(u)-z(j)\right).
```

Since $`d_i-d_j=(d_i-x_j)-e_j`$ and $`0\lt s\le1`$,

```math
\lambda_p(d_i-d_j)\ \ge\ \left(1-\frac s4\right)(2+s)=2+\frac s2-\frac{s^2}4\ \gt\ 2 .
```

If $`z(j)=0`$ and $`q(z)\le1`$, then $`|\lambda_p(z)|\le|f(u)|\le\|u\|_n\le1`$. Always $`|\lambda_p(z)|\le\|u\|_n+|z(j)|\le2\sqrt{q(z)}`$.

*Proof for type B.* First, $`x_i\ne x_j`$. This is clear if $`i,j\in I`$. If $`i\in J_n`$ and $`x_i=x_j`$, then $`\|x_j-d_i\|_n=\|e_i\|_n=1`$, which contradicts $`x_j\in U`$. Next, $`x_i-x_j`$ is an element of $`X_n`$, and if $`i\in J_n`$ then its coordinate at $`i`$ is $`x_i(i)-x_j(i)=0`$. So at least one of the following holds: $`(x_i-x_j)(k)\ne0`$ for some $`k\in J_n\setminus\{i\}`$, or $`(x_i-x_j)_Y\ne0`$. In the first case let $`g(z)=\pm z(k)`$, with the sign that makes $`g(x_i-x_j)\gt0`$. In the second case let $`g(z)=y^*(z_Y)`$, where $`y^*`$ is a functional of norm 1 on $`Y`$ with $`y^*((x_i-x_j)_Y)=\|(x_i-x_j)_Y\|`$. In both cases

```math
m=g(x_i-x_j)\gt0,\qquad g(e_i)=g(e_j)=0,\qquad g(z)^2+z(i)^2+z(j)^2\le q(z),
```

where the last inequality is (1). Put $`\mu=\frac12\min(1,m)`$ and $`\delta=\frac23\mu^2`$, and let

```math
\lambda_p(z)=\mu\,g(z)+(1-\delta)\left(z(i)-z(j)\right).
```

The vectors $`x_i,x_j`$ have zero coordinates at $`i`$ and at $`j`$, so $`d_i-d_j=(x_i-x_j)+e_i-e_j`$ has coordinates $`1`$ at $`i`$ and $`-1`$ at $`j`$. Since $`m\ge2\mu`$,

```math
\lambda_p(d_i-d_j)=\mu m+2-\frac43\mu^2\ \ge\ 2+\frac23\mu^2\ \gt\ 2 .
```

If $`q(z)\le1`$ and one of $`z(i),z(j)`$ is zero, then the Cauchy–Schwarz inequality and $`\mu\le\frac12`$ give

```math
|\lambda_p(z)|^2\ \le\ \mu^2+(1-\delta)^2=1-\frac{\mu^2}3+\frac{4\mu^4}9\ \le\ 1 .
```

Finally $`|\lambda_p(z)|\le|g(z)|+|z(i)|+|z(j)|\le3\sqrt{q(z)}`$. $`\square`$

## 3. The new norm

For $`p=(i,j)\in\mathcal P`$ let $`c_p=\left(\frac12\lambda_p(d_i-d_j)-1\right)^{-2}`$, which is positive by (i). With $`t_+=\max(t,0)`$ define

```math
\Psi(z)=q(z)+\sum_{p\in\mathcal P}c_p\left(|\lambda_p(z)|-1\right)_+^2\in[0,\infty],\qquad C=\{z\in X_{n+1}:\Psi(z)\le1\}.
```

The sum is infinite, but near any given point of $`C`$ it reduces to finitely many terms in the following sense. For finite sets $`A\subset J_n`$ and $`B\subset I`$ let

```math
X(A,B)=\{z\in X_{n+1}:\ z(i)=0\ \text{ for all } i\in J_{n+1}\setminus(A\cup B)\}.
```

Any finite set of vectors lies in one of these subspaces. Let $`\mathcal P(A,B)`$ consist of the type A pairs $`(i,j)`$ with $`j\in B`$ and the type B pairs $`(i,j)`$ with $`i,j\in A\cup B`$. This set is finite, because each $`x_j`$ has finitely many nonzero coordinates. On $`X(A,B)`$ let

```math
\Psi_{A,B}(z)=q(z)+\sum_{p\in\mathcal P(A,B)}c_p\left(|\lambda_p(z)|-1\right)_+^2 .
```

**Lemma 4.** $`C\cap X(A,B)=\{z\in X(A,B):\Psi_{A,B}(z)\le1\}`$.

*Proof.* Both sets are contained in $`\{q\le1\}`$. Let $`z\in X(A,B)`$ with $`q(z)\le1`$, and let $`p=(i,j)\in\mathcal P\setminus\mathcal P(A,B)`$. If $`p`$ has type A, then $`j\notin B`$, so $`z(j)=0`$. If $`p`$ has type B, then $`z(i)=0`$ or $`z(j)=0`$. By Lemma 3 (ii) and (iii), $`|\lambda_p(z)|\le1`$, so the term of $`p`$ vanishes. Hence $`\Psi(z)=\Psi_{A,B}(z)`$. $`\square`$

The function $`t\mapsto(|t|-1)_+^2`$ is even, convex and continuously differentiable. So $`\Psi_{A,B}`$ is even, convex, continuous for the norm $`\sqrt q`$, and zero at $`0`$. By Lemma 4, $`C`$ is symmetric and convex, since any two of its points lie in a common $`X(A,B)`$. By Lemma 3 (iv),

```math
\{q\le1/9\}\subset C\subset\{q\le1\}.
```

Therefore the gauge $`N`$ of $`C`$ is a norm on $`X_{n+1}`$ with $`\sqrt q\le N\le3\sqrt q`$. Moreover,

```math
N(z)=1\ \text{ and }\ z\in X(A,B)\quad\Longrightarrow\quad\Psi_{A,B}(z)=1, \qquad (2)
```

because $`\Psi_{A,B}(tz)\le1`$ for $`0\le t\lt1`$, $`\Psi_{A,B}(tz)\gt1`$ for $`t\gt1`$, and $`\Psi_{A,B}`$ is continuous. In particular $`C`$ is the closed unit ball of $`N`$. Let $`\|\cdot\|_{n+1}=N`$.

## 4. Verification

**(a)** Let $`u\in X_n`$. All coordinates of $`u`$ in $`I`$ are zero. If $`q(u)\le1`$, then all penalty terms vanish by Lemma 3 (ii), and $`\Psi(u)=q(u)=\|u\|_n^2`$. So $`C\cap X_n`$ is the closed unit ball of $`\|\cdot\|_n`$.

**(b)** This follows from $`N\ge\sqrt q`$ and (1).

**(c)** For $`i\in J_n`$ use (a). Let $`j\in I`$. Then $`q(e_j)=1`$, so $`N(e_j)\ge1`$. We check that $`|\lambda_p(e_j)|\le1`$ for every $`p=(i',j')\in\mathcal P`$. If $`j'\ne j`$, this is Lemma 3 (ii). If $`j'=j`$ and $`p`$ has type B, it is Lemma 3 (iii), because $`i'\ne j`$. If $`j'=j`$ and $`p`$ has type A, then $`|\lambda_p(e_j)|=1-s/4\lt1`$. So $`\Psi(e_j)=1`$ and $`N(e_j)=1`$.

**(d)** For $`i,k\in J_n`$ use (a). Otherwise, after exchanging the two indices if necessary, the pair is some $`p=(i,j)\in\mathcal P`$. Let $`w=\frac12(d_i-d_j)`$, which is nonzero. By the choice of $`c_p`$ the term of $`p`$ in $`\Psi(w)`$ is exactly 1. So $`\Psi(w)\ge q(w)+1\gt1`$, hence $`w\notin C`$ and $`N(d_i-d_j)=2N(w)\gt2`$.

**(e), rotundity.** In a rotund space, $`\|(x+y)/2\|^2\lt\frac12(\|x\|^2+\|y\|^2)`$ for $`x\ne y`$. Indeed, equality forces $`\|x\|=\|y\|=\|(x+y)/2\|`$, because $`\|(x+y)/2\|\le\frac12(\|x\|+\|y\|)`$ and $`t\mapsto t^2`$ is strictly convex. Then $`x=y`$. So if $`X_n`$ is rotund, then $`q`$ is strictly convex on $`X_{n+1}`$, and so is every $`\Psi_{A,B}`$. Let $`N(z)=N(z')=1`$ with $`z\ne z'`$, and choose $`X(A,B)`$ containing both. By (2), $`\Psi_{A,B}(z)=\Psi_{A,B}(z')=1`$, so $`\Psi_{A,B}((z+z')/2)\lt1`$. By (2) again, $`N((z+z')/2)\ne1`$.

**(e), smoothness.** Suppose that $`X_n`$ is smooth. Then $`\|\cdot\|_n^2`$ is Gâteaux differentiable everywhere, and so are $`q`$ and every $`\Psi_{A,B}`$. Let $`z\ne0`$ and $`w`$ be vectors in $`X_{n+1}`$. We show that $`t\mapsto N(z+tw)`$ is differentiable at $`0`$. We may assume that $`N(z)=1`$ and that $`z,w`$ are linearly independent. Choose $`X(A,B)`$ containing both. On the plane spanned by $`z`$ and $`w`$ the function $`\Psi_{A,B}`$ is convex and differentiable, hence continuously differentiable. Let

```math
H(r,t)=\Psi_{A,B}\left(\frac{z+tw}r\right)
```

for $`(r,t)`$ near $`(1,0)`$. Then $`H(1,0)=1`$ by (2). By convexity, the derivative of $`\Psi_{A,B}`$ at $`z`$ in the direction $`z`$ is at least $`\Psi_{A,B}(z)-\Psi_{A,B}(0)=1`$, so $`\partial_rH(1,0)\le-1`$. By the implicit function theorem, near $`(1,0)`$ the equation $`H(r,t)=1`$ has exactly one solution $`r=r(t)`$, and $`r`$ is continuously differentiable. By (2), $`r=N(z+tw)`$ is a solution, and it is close to 1 for small $`t`$ since $`N`$ is continuous. So $`N(z+tw)=r(t)`$ for small $`t`$. $`\square`$

This completes the induction and the proof of Theorem 1.

## 5. Density and completeness

**Proof of Corollary 2.** Apply Theorem 1 to $`Y=\{0\}`$. Then $`J_1=\{i_0\}`$ with $`x_{i_0}=0`$, the space $`X_1=\mathbb Re_{i_0}`$ is the line, and $`d_{i_0}=e_{i_0}`$. The uncovered set is the complement of a bounded interval, so $`J_2`$ has cardinality $`\mathfrak c`$. By induction every $`X_n`$ and every $`J_n`$ with $`n\ge2`$ has cardinality $`\mathfrak c`$. Hence $`X`$ has density at most $`\mathfrak c`$. By (b), the vectors $`e_i`$ have mutual distances at least $`\sqrt2`$, so the density is $`\mathfrak c`$. $`\square`$

**The space $`X`$ is not complete.** The set $`\bigcup_nJ_n`$ is infinite: for $`Y=\{0\}`$ this was just shown, and for $`Y\ne\{0\}`$ already $`J_1`$ has the cardinality of $`Y`$. Take distinct $`i_1,i_2,\dots`$ in it. The partial sums of $`\sum_k2^{-k}e_{i_k}`$ form a Cauchy sequence by (c). By (b) every coordinate functional is continuous on $`X`$. A limit would have the coordinate $`2^{-k}`$ at $`i_k`$ for every $`k`$, but vectors in $`X`$ have only finitely many nonzero coordinates.

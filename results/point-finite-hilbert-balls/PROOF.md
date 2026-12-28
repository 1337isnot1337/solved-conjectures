# Hilbert spaces have no point-finite covering by closed balls: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

All spaces are real. A complex Hilbert space is also a real one with the same balls. A covering is **point-finite** if every point lies in only finitely many of its members.

**Theorem 1.** No infinite-dimensional Hilbert space has a point-finite covering by closed balls of positive radius.

For $`\ell_2(\mathfrak c)`$ this answers Problem 6.3 of De Bernardi, Russo and Somaglia. For $`\ell_2(\Gamma)`$ with any infinite $`\Gamma`$ it answers the part of Klee's Question 2.6 about closed balls and $`p=2`$.

**Notation.** $`H`$ is an infinite-dimensional Hilbert space and $`\mathcal B`$ is a point-finite covering of $`H`$ by closed balls of positive radius. We derive a contradiction. The covering is a set of balls, so balls with the same centre and radius count once. The ball $`B\in\mathcal B`$ has centre $`c_B`$, radius $`\rho_B\gt0`$ and interior $`B^\circ`$. For $`x\in H`$ let $`\mathcal D(x)`$ be the finite nonempty set of all $`B\in\mathcal B`$ with $`x\in B`$. The open ball with centre $`x`$ and radius $`\delta`$ is $`U(x,\delta)`$. The **uncovered set** is

```math
S=H\setminus\bigcup_{B\in\mathcal B}B^\circ .
```

It is closed. If $`x\in S`$ and $`B\in\mathcal D(x)`$, then $`|x-c_B|=\rho_B`$.

**Plan.** Section 1 shows that countably many point-finite caps, each missing the centre, cannot cover part of an infinite-dimensional sphere in such a way that every covered point is interior to some cap. Section 2 restates this for balls. Section 3 uses Baire's theorem to find an open set $`V`$ that meets $`S`$ and in which most points of $`S`$ lie only in balls of radius at least some $`\varepsilon`$. Sections 4 and 5 find an infinite-dimensional sphere $`E`$ that is the intersection of the boundaries of finitely many balls, such that near some point of $`E`$ all other balls just touch $`E`$. Section 6 shows that only small balls come close to a suitable point of $`E`$. But points of $`S`$ next to $`E`$ then lie only in small balls, which contradicts the choice of $`V`$.

## 1. Slices of a sphere

The next lemma refines a theorem of De Bernardi (Theorem 2.5 of *A note on point-finite coverings by balls*). His proof, like the one here, varies an argument of Lindenstrauss and Phelps.

**Lemma 2.** Let $`K`$ be an infinite-dimensional Hilbert space, $`r\gt0`$ and $`S_r=\{x\in K:|x|=r\}`$. Let $`F`$ be a countable set of nonzero continuous linear functionals on $`K`$ such that for every $`x\in S_r`$

- **(i)** $`f(x)\ge1`$ for only finitely many $`f\in F`$, and
- **(ii)** if $`f(x)\ge1`$ for some $`f\in F`$, then $`g(x)\gt1`$ for some $`g\in F`$.

Then $`f(x)\lt1`$ for all $`f\in F`$ and $`x\in S_r`$.

*Proof.* **Boundedness.** For $`x\in S_r`$, (i) for $`x`$ and $`-x`$ shows that $`\sup_{f\in F}|f(x)|\lt\infty`$. By the uniform boundedness principle there is $`M`$ with $`\|f\|\le M`$ for all $`f\in F`$.

**The set $`U`$.** Let $`U=\{x\in K:|x|\lt r,\ f(x)\lt1\text{ for all }f\in F\}`$. It is convex and contains $`0`$. We show:

- (1) If $`|x|\lt r`$, then there are a neighbourhood $`O`$ of $`x`$ and a finite set $`F_x\subset F`$ such that $`f\lt1`$ on $`O`$ for all $`f\in F\setminus F_x`$.

For $`x=0`$ take $`F_x=\emptyset`$ and $`O=U(0,1/M)`$. For $`x\ne0`$, $`f(x)\ge|x|/r`$ means $`f(rx/|x|)\ge1`$, so by (i) the set $`F_x`$ of these $`f`$ is finite. All other $`f\in F`$ satisfy $`f(x)\lt|x|/r\lt1`$, so $`f\lt1`$ on the ball around $`x`$ with radius $`(1-|x|/r)/M`$. (If $`F=\emptyset`$ there is nothing to prove.)

By (1), $`U`$ is open. Its closure is $`\overline U=\{|x|\le r,\ f(x)\le1\text{ for all }f\in F\}`$, because $`tx\in U`$ for such $`x`$ and $`0\le t\lt1`$. Moreover:

- (2) If $`x\in\overline U`$ and $`|x|=r`$, then $`f(x)\lt1`$ for all $`f\in F`$. This follows from (ii).
- (3) If $`x\in\overline U\setminus U`$ and $`|x|\lt r`$, then $`f(x)=1`$ for at least one and only finitely many $`f\in F`$. This follows from (1).

**A facet.** Suppose that the lemma fails. By (ii) there are $`x\in S_r`$ and $`g\in F`$ with $`g(x)\gt1`$. Then $`g(tx)\gt1`$ for some $`t\lt1`$, so $`U`$ is not the whole open ball of radius $`r`$. On the segment from $`0`$ to $`tx`$ there is a point $`y\in\overline U\setminus U`$ with $`|y|\lt r`$. Let $`J`$ be the finite nonempty set of all $`f\in F`$ with $`f(y)=1`$. By (1) all $`f\in F\setminus J`$ are less than $`1`$ on a neighbourhood of $`y`$. Choose $`v\in K`$ at which the finitely many functionals in $`J`$ take different values, and let $`f_1\in J`$ have the largest value at $`v`$. For small $`\sigma\gt0`$ the point $`y'=y+\sigma(v-f_1(v)y)`$ satisfies $`|y'|\lt r`$, $`f_1(y')=1`$ and $`f(y')\lt1`$ for all $`f\in F\setminus\{f_1\}`$.

Let $`K_1=\ker f_1`$, an infinite-dimensional Hilbert space, and

```math
\Phi=\{v\in K_1:\ y'+v\in\overline U\},\qquad \Psi=\{v\in K_1:\ |y'+v|\lt r,\ f(y'+v)\lt1\text{ for all }f\in F\setminus\{f_1\}\}.
```

The set $`\Phi`$ is closed, convex and bounded. If $`v\in\Phi`$, then $`|y'+v|\lt r`$ by (2), since $`f_1(y'+v)=1`$. So $`\Psi\subset\Phi`$, and every $`v\in\Phi\setminus\Psi`$ satisfies $`f(y'+v)=1`$ for some $`f\in F\setminus\{f_1\}`$. By (1), $`\Psi`$ is open in $`K_1`$. It contains $`0`$. If $`v\in\Phi`$ and $`0\le t\lt1`$, then $`tv\in\Psi`$, so $`\Psi`$ is dense in $`\Phi`$.

**Baire's theorem in the weak topology.** Let $`p`$ be the gauge of $`\Phi`$ in $`K_1`$. It is continuous, $`\Phi=\{p\le1\}`$, and $`p(v)\gt0`$ for $`v\ne0`$. We have $`p\lt1`$ on $`\Psi`$, because $`\Psi`$ is open. For $`f\in F\setminus\{f_1\}`$ let $`g_f(v)=f(v)/(1-f(y'))`$, a linear functional on $`K_1`$. For $`v\in\Phi`$ we have $`f(y')+f(v)\le1`$, that is $`g_f(v)\le1`$. So $`g_f\le p`$ on $`K_1`$. If $`v\ne0`$, then $`w=v/p(v)`$ lies in $`\Phi`$ but not in $`\Psi`$, so $`f(y'+w)=1`$ for some $`f\in F\setminus\{f_1\}`$, which means $`g_f(v)=p(v)`$. Hence

```math
\Phi=\bigcup_{f\in F\setminus\{f_1\}}\Phi_f,\qquad \Phi_f=\{v\in\Phi:\ p(v)-g_f(v)\le0\}.
```

(The union is not empty, because $`K_1\ne\{0\}`$.) Each $`\Phi_f`$ is convex and closed, hence weakly closed. The set $`\Phi`$ is weakly compact, and $`F`$ is countable. By Baire's theorem there are $`f\in F\setminus\{f_1\}`$ and a weakly open set $`O\subset K_1`$ with $`\emptyset\ne O\cap\Phi\subset\Phi_f`$. As $`\Psi`$ is norm dense in $`\Phi`$, there is $`v_0\in O\cap\Psi`$. The weakly open set $`O`$ contains $`v_0+N`$ for a closed subspace $`N\subset K_1`$ of finite codimension. Choose $`w\in N\cap\ker f`$ with $`w\ne0`$. Since $`\Phi`$ is bounded and $`p(v_0)\lt1`$, there is $`t\gt0`$ with $`p(v_0+tw)=1`$. Then $`v_0+tw\in O\cap\Phi\subset\Phi_f`$, and

```math
1=p(v_0+tw)\le g_f(v_0+tw)=g_f(v_0)\le p(v_0)\lt1,
```

a contradiction. ∎

## 2. Balls that meet a sphere

**Lemma 3.** Let $`A\subset H`$ be a closed infinite-dimensional affine subspace, $`q\in A`$, $`r\gt0`$ and $`\Sigma=\{x\in A:|x-q|=r\}`$. Let $`\mathcal C\subset\mathcal B`$ be such that

- **(i)** $`r^2+|q-c_B|^2-\rho_B^2\gt0`$ for every $`B\in\mathcal C`$ that meets $`\Sigma`$, and
- **(ii)** every point of $`\Sigma`$ that lies in a ball of $`\mathcal C`$ lies in the interior of a ball of $`\mathcal C`$.

Then no ball of $`\mathcal C`$ meets $`\Sigma`$.

Condition (i) holds for $`B`$ whenever $`q\notin B`$.

*Proof.* Suppose that $`x_0\in\Sigma`$ lies in a ball of $`\mathcal C`$. Let $`Y\subset A`$ be a closed separable infinite-dimensional affine subspace with $`q,x_0\in Y`$, and let $`K=Y-q`$, a Hilbert space. Let $`\mathcal C_Y`$ be the set of all $`B\in\mathcal C`$ such that $`B^\circ`$ meets $`\Sigma\cap Y`$. The space $`\Sigma\cap Y`$ has a countable dense subset. Each $`B^\circ`$ with $`B\in\mathcal C_Y`$ contains a point of it, and each point is used only finitely often. So $`\mathcal C_Y`$ is countable.

For $`B\in\mathcal C_Y`$ and $`v\in K`$ with $`|v|=r`$,

```math
|q+v-c_B|^2-\rho_B^2=\kappa_B-2\langle v,c_B-q\rangle,\qquad \kappa_B=r^2+|q-c_B|^2-\rho_B^2\gt0 .
```

Put $`f_B(v)=2\langle v,c_B-q\rangle/\kappa_B`$ for $`v\in K`$. Then $`q+v\in B`$ if and only if $`f_B(v)\ge1`$, and $`q+v\in B^\circ`$ if and only if $`f_B(v)\gt1`$. In particular $`f_B\ne0`$. The countable set $`F=\{f_B:B\in\mathcal C_Y\}`$ satisfies condition (i) of Lemma 2, because $`\mathcal B`$ is point-finite. It satisfies condition (ii) of Lemma 2: if $`f_B(v)\ge1`$, then by (ii) above $`q+v\in B'^\circ`$ for some $`B'\in\mathcal C`$, so $`B'\in\mathcal C_Y`$ and $`f_{B'}(v)\gt1`$. By Lemma 2, $`f_B\lt1`$ on the sphere $`|v|=r`$ for all $`B\in\mathcal C_Y`$. But $`x_0`$ lies in $`B'^\circ`$ for some $`B'\in\mathcal C`$ by (ii), so $`B'\in\mathcal C_Y`$ and $`f_{B'}(x_0-q)\gt1`$. This is a contradiction. ∎

## 3. An open set in which most uncovered points lie only in large balls

**$`S`$ is not empty.** Suppose $`S=\emptyset`$. Let $`q\in H`$ and choose $`r\gt2\rho_B`$ for all $`B\in\mathcal D(q)`$. A ball that contains $`q`$ does not meet $`\Sigma=\{x\in H:|x-q|=r\}`$. So Lemma 3 applies to $`A=H`$ and $`\mathcal C=\mathcal B`$, and no ball of $`\mathcal B`$ meets $`\Sigma`$. This is impossible, because $`\mathcal B`$ covers $`H`$.

For $`\varepsilon\gt0`$ let $`T_\varepsilon`$ be the set of all $`x\in S`$ such that $`\rho_B\ge\varepsilon`$ for every $`B\in\mathcal D(x)`$. Since the sets $`\mathcal D(x)`$ are finite, $`S=\bigcup_jT_{1/j}`$. The closed set $`S`$ is a nonempty complete metric space. By Baire's theorem there are $`\varepsilon\gt0`$ and an open set $`V\subset H`$ such that $`V\cap S\ne\emptyset`$ and

- (4) every nonempty set $`W\cap S`$ with $`W\subset V`$ open contains a point of $`T_\varepsilon`$.

Fix $`\varepsilon`$ and $`V`$.

## 4. Good pairs

For $`x\in S`$ and $`B\in\mathcal D(x)`$ let $`a_B(x)=c_B-x`$. This vector has length $`\rho_B\gt0`$, and for $`h\in H`$

- (5) $`x+h\in B`$ if and only if $`|h|^2\le2\langle h,a_B(x)\rangle`$, with strict inequality for $`x+h\in B^\circ`$ and equality for $`x+h`$ in the boundary $`\partial B`$.

A pair $`(x,\mathcal D)`$ is **good** if $`x\in S`$, $`\emptyset\ne\mathcal D\subset\mathcal D(x)`$, and there is $`u\in H`$ with $`\langle u,a_B(x)\rangle=1`$ for $`B\in\mathcal D`$ and $`\langle u,a_B(x)\rangle\lt1`$ for $`B\in\mathcal D(x)\setminus\mathcal D`$.

Every $`x\in S`$ belongs to a good pair. Take $`B^*\in\mathcal D(x)`$ with the largest radius, $`a^*=a_{B^*}(x)`$ and $`u=a^*/|a^*|^2`$. If $`B\in\mathcal D(x)`$ and $`B\ne B^*`$, then $`a_B(x)\ne a^*`$ and $`|a_B(x)|\le|a^*|`$, so $`\langle u,a_B(x)\rangle\lt1`$. Hence $`(x,\{B^*\})`$ is good.

**The sphere of a good pair.** Let $`(x,\mathcal D)`$ be good and $`E=E_{\mathcal D}=\bigcap_{B\in\mathcal D}\partial B`$. Let $`Z`$ be the finite-dimensional span of all $`c_B-c_{B'}`$ with $`B,B'\in\mathcal D`$, and let $`L=x+Z^\perp`$. The points $`c_B`$, $`B\in\mathcal D`$, all have the same orthogonal projection $`o`$ to $`L`$, and $`c_B-o\in Z`$. The vector $`u`$ from the definition is orthogonal to $`Z`$. So $`\langle u,o-x\rangle=\langle u,a_B(x)\rangle=1`$ and $`o\ne x`$. By (5), $`x+h\in E`$ if and only if $`|h|^2=2\langle h,a_B(x)\rangle`$ for all $`B\in\mathcal D`$. This holds if and only if $`h\in Z^\perp`$ and $`|h|^2=2\langle h,o-x\rangle`$. Hence

- (6) $`E=\{y\in L:|y-o|=R\}`$ with $`R=|o-x|\gt0`$. It is a sphere in the closed infinite-dimensional affine subspace $`L`$.

**Lemma 4.** Let $`(x,\mathcal D)`$ be good, $`E=E_{\mathcal D}`$ and $`x'\in S\cap E`$. Then $`\mathcal D\subset\mathcal D(x')`$, and the following hold.

- **(a)** There is $`u'\in H`$ with $`\langle u',a_B(x')\rangle\le1`$ for all $`B\in\mathcal D(x')`$ and equality for all $`B\in\mathcal D`$.
- **(b)** If there is no good pair $`(x',\mathcal D')`$ with $`\mathcal D'\supsetneq\mathcal D`$, then $`B\cap E=\{x'\}`$ for every $`B\in\mathcal D(x')\setminus\mathcal D`$.

*Proof.* **(a)** For $`x'=x`$ take $`u'=u`$. Let $`x'\ne x`$ and $`h=x-x'`$. Since $`x\in S`$, the point $`x=x'+h`$ is in the interior of no ball. By (5) at $`x'`$, $`2\langle h,a_B(x')\rangle\le|h|^2`$ for all $`B\in\mathcal D(x')`$. For $`B\in\mathcal D`$ equality holds, because $`x\in\partial B`$. So $`u'=2h/|h|^2`$ has the required properties.

**(b)** Let $`\mathcal D_1`$ be the set of all $`B\in\mathcal D(x')`$ with $`\langle u',a_B(x')\rangle=1`$. The pair $`(x',\mathcal D_1)`$ is good and $`\mathcal D_1\supset\mathcal D`$, so $`\mathcal D_1=\mathcal D`$. Let $`B\in\mathcal D(x')\setminus\mathcal D`$ and let $`W`$ be the span of all $`a_{B'}(x')`$ with $`B'\in\mathcal D`$.

Suppose first that $`a_B(x')\notin W`$. Let $`w\ne0`$ be the component of $`a_B(x')`$ orthogonal to $`W`$. Then $`\langle w,a_B(x')\rangle=|w|^2\gt0`$. Let $`t\ge0`$ be the largest number with $`\langle u'+tw,a_{B'}(x')\rangle\le1`$ for all $`B'\in\mathcal D(x')`$. It exists, because $`\mathcal D(x')`$ is finite, $`t=0`$ is allowed and $`B`$ gives an upper bound. For this $`t`$ equality holds for all $`B'\in\mathcal D`$, and by maximality also for some $`B'`$ with $`\langle w,a_{B'}(x')\rangle\gt0`$, which is not in $`\mathcal D`$. So the balls with equality form a good pair with $`x'`$ and strictly contain $`\mathcal D`$. This is excluded.

Hence $`a_B(x')=\sum_{B'\in\mathcal D}\lambda_{B'}a_{B'}(x')`$ with real $`\lambda_{B'}`$. Applying $`u'`$ gives $`s=\sum\lambda_{B'}=\langle u',a_B(x')\rangle\lt1`$. Let $`x'+h\in B\cap E`$. By (5),

```math
|h|^2\le2\langle h,a_B(x')\rangle=\sum_{B'\in\mathcal D}\lambda_{B'}\,2\langle h,a_{B'}(x')\rangle=s|h|^2,
```

so $`h=0`$. ∎

**Lemma 5.** There are a good pair $`(z,\mathcal D)`$ with $`z\in V`$ and $`\delta_0\gt0`$ such that, with $`E=E_{\mathcal D}`$, for every $`x'\in S\cap E\cap U(z,\delta_0)`$ and every $`B\in\mathcal D(x')\setminus\mathcal D`$ we have $`B\cap E=\{x'\}`$.

*Proof.* Suppose not. Choose $`x_0\in V\cap S`$, $`\eta\gt0`$ with $`U(x_0,\eta)\subset V`$, and a good pair $`(x_0,\mathcal D_0)`$. Suppose that a good pair $`(x_n,\mathcal D_n)`$ with $`|x_n-x_0|\le(1-2^{-n})\eta`$ is given, so $`x_n\in V`$. By assumption it does not have the property in the lemma for $`\delta_0=2^{-n-1}\eta`$. So there is a point $`x_{n+1}\in S\cap E_{\mathcal D_n}`$ with $`|x_{n+1}-x_n|\lt2^{-n-1}\eta`$ for which the conclusion of Lemma 4(b) fails. Hence there is a good pair $`(x_{n+1},\mathcal D_{n+1})`$ with $`\mathcal D_{n+1}\supsetneq\mathcal D_n`$. The sequence $`(x_n)`$ converges to a point $`x_\infty`$. If $`B\in\mathcal D_n`$, then $`x_k\in B`$ for all $`k\ge n`$, so $`x_\infty\in B`$. Thus $`x_\infty`$ lies in infinitely many balls, a contradiction. ∎

Fix $`(z,\mathcal D)`$ and $`\delta_0`$ from Lemma 5, and $`E`$, $`Z`$, $`L`$, $`o`$, $`R`$ as in (6).

## 5. Near z the other balls only touch the sphere E

**Lemma 6.** There is $`\delta_1\gt0`$ such that $`E\cap U(z,\delta_1)\subset S`$, and every $`B\in\mathcal B\setminus\mathcal D`$ that meets $`E\cap U(z,\delta_1)`$ has exactly one point in common with $`E`$.

*Proof.* Let $`\mathcal C`$ be the set of all $`B\in\mathcal B\setminus\mathcal D`$ that have more than one point in common with $`E`$. By Lemma 5,

- (7) no ball of $`\mathcal C`$ contains a point of $`S\cap E\cap U(z,\delta_0)`$. In particular $`z\notin B`$ for $`B\in\mathcal C`$.

Let $`z^*=2o-z`$ be the point of $`E`$ opposite to $`z`$. Only finitely many balls of $`\mathcal C`$ contain $`z^*`$, and none of them contains $`z`$. Choose $`\delta_1\le\min(\delta_0,R)`$ such that these finitely many balls do not meet $`U(z,\delta_1)`$.

Let $`0\lt t\lt\delta_1`$ and $`\Sigma=\{x\in E:|x-z|=t\}`$. For $`x\in E`$ we have $`|x-z|^2=2\langle x-z,o-z\rangle`$ by (6). So $`\Sigma`$ lies in the closed affine subspace $`A=\{x\in L:\langle x-z,o-z\rangle=t^2/2\}`$, which is infinite-dimensional. With

```math
q=z+\frac{t^2}{2R^2}(o-z),\qquad r^2=R^2-|q-o|^2\gt0
```

we have $`q\in A`$ and $`\Sigma=\{x\in A:|x-q|=r\}`$. We check the conditions of Lemma 3 for $`\Sigma`$ and $`\mathcal C`$.

*Condition (i).* Let $`B\in\mathcal C`$ meet $`\Sigma`$. Then $`z\notin B`$, and $`z^*\notin B`$ by the choice of $`\delta_1`$. The function

```math
g(x)=|x-c_B|^2-\rho_B^2-|x-o|^2+R^2
```

is affine on $`H`$ and equals $`|x-c_B|^2-\rho_B^2`$ on $`E`$. So $`g(z)\gt0`$ and $`g(z^*)\gt0`$. The point $`q`$ lies on the segment from $`z`$ to $`z^*`$, hence $`g(q)\gt0`$. By the choice of $`r`$, $`g(q)=r^2+|q-c_B|^2-\rho_B^2`$.

*Condition (ii).* Let $`x\in\Sigma\cap B`$ with $`B\in\mathcal C`$. By (7), $`x\notin S`$. So $`x\in B'^\circ`$ for some $`B'\in\mathcal B`$. As $`x\in E`$ is a boundary point of all balls of $`\mathcal D`$, $`B'\notin\mathcal D`$. The open set $`B'^\circ`$ contains more than one point of $`E`$, so $`B'\in\mathcal C`$.

By Lemma 3 no ball of $`\mathcal C`$ meets $`\Sigma`$. This holds for all $`t\in(0,\delta_1)`$, and no ball of $`\mathcal C`$ contains $`z`$. So no ball of $`\mathcal C`$ meets $`E\cap U(z,\delta_1)`$. This is the second claim. If some $`x\in E\cap U(z,\delta_1)`$ were not in $`S`$, then as in (ii) it would lie in a ball of $`\mathcal C`$. So the first claim holds as well. ∎

## 6. Only small balls come close

**Points of $`E`$ in coordinates.** Let $`e\in E`$, $`m=o-e`$ and let $`N`$ be the span of all $`c_B-e`$ with $`B\in\mathcal D`$. Then $`|m|=R`$. Since $`c_B-o\in Z`$ and $`m\in Z^\perp`$, we have

- (8) $`Z\subset N`$, $`m=(c_B-e)-(c_B-o)\in N`$, and $`\langle c_B-e,m\rangle=R^2`$ for all $`B\in\mathcal D`$.

For $`y\in N^\perp`$ with $`|y|\lt R`$ put $`s=1-\sqrt{1-|y|^2/R^2}`$ and $`h=y+sm`$. Then $`h\in Z^\perp`$ and $`|h-m|^2=|y|^2+(1-s)^2R^2=R^2`$, so by (6)

- (9) $`e+y+sm\in E`$, where $`0\le s\le|y|^2/R^2`$ and $`|y+sm|^2=2\langle h,m\rangle=2sR^2\le2|y|^2`$.

**Lemma 7.** For every $`\rho_0\gt0`$ there is $`\delta\gt0`$ such that only finitely many balls of $`\mathcal B\setminus\mathcal D`$ with radius at least $`\rho_0`$ meet $`U(z,\delta)`$.

*Proof.* Suppose not. Then there are distinct balls $`B_n\in\mathcal B\setminus\mathcal D`$ of radius at least $`\rho_0`$ and points $`x_n\in B_n`$ with $`x_n\to z`$. Move from $`x_n`$ towards the centre of $`B_n`$ by the distance $`\rho_0`$, or up to the centre if it is closer. The resulting point $`y_n`$ satisfies $`|y_n-x_n|\le\rho_0`$, and the closed ball with centre $`y_n`$ and radius $`\rho_0`$ is contained in $`B_n`$. Use the notation of (8) and (9) for $`e=z`$, and write $`y_n-z=p_n+v_n`$ with $`p_n\in N`$ and $`v_n\in N^\perp`$.

*Claim:* $`v_n\to0`$. Otherwise we may pass to a subsequence with $`|v_n|\ge\tau\gt0`$ for all $`n`$. Let $`0\lt t\lt R`$ and let $`h_n=tv_n/|v_n|+sm`$ with $`s`$ as in (9), so $`z+h_n\in E`$, $`s\le t^2/R^2`$ and $`|h_n|^2\le2t^2`$. For large $`n`$ we have $`|y_n-z|\le\rho_0+|x_n-z|\le2\rho_0`$, so

```math
\langle h_n,y_n-z\rangle\ge t|v_n|-s|m||y_n-z|\ge t\tau-\frac{2\rho_0t^2}{R}
```

and

```math
|z+h_n-y_n|^2\le2t^2-2t\tau+\frac{4\rho_0t^2}{R}+(\rho_0+|x_n-z|)^2 .
```

Fix $`t`$ so small that $`2t^2+4\rho_0t^2/R\le t\tau`$ and $`2t\lt\delta_1`$. For all large $`n`$ the right side is less than $`\rho_0^2`$, so $`z+h_n\in B_n^\circ`$. Then $`B_n`$ meets $`E\cap U(z,\delta_1)`$ and contains more than one point of $`E`$. This contradicts Lemma 6 and proves the claim.

The points $`p_n`$ form a bounded sequence in the finite-dimensional space $`N`$. After passing to a subsequence, $`p_n\to p`$ and hence $`y_n\to z+p`$. So $`|z+p-y_n|\le\rho_0`$ and $`z+p\in B_n`$ for all large $`n`$. This contradicts point-finiteness. ∎

Let $`\rho_0=\min(\varepsilon,R/4)`$ and take $`\delta`$ from Lemma 7. We may assume that $`\delta\le\delta_1`$ and $`U(z,\delta)\subset V`$. Let $`B_1,\dots,B_k`$ be the balls of $`\mathcal B\setminus\mathcal D`$ with radius at least $`\rho_0`$ that meet $`U(z,\delta)`$. By Lemma 6 each of them contains at most one point of the infinite set $`E\cap U(z,\delta)`$. So there is a point $`e\in E\cap U(z,\delta)`$ that lies in none of them. Choose $`\eta`$ with $`0\lt\eta\le R`$ such that $`U(e,\eta)\subset U(z,\delta)`$ and $`U(e,\eta)`$ meets none of $`B_1,\dots,B_k`$. Then

- (10) every ball of $`\mathcal B\setminus\mathcal D`$ that meets $`U(e,\eta)`$ has radius less than $`\rho_0`$.

## 7. The contradiction

Let $`m`$ and $`N`$ be as in (8) for this point $`e`$. Choose $`d`$ with $`0\lt d\lt\eta^2/(64R^2)`$, and let

```math
q=e-dm,\qquad A=q+N^\perp,\qquad \Sigma=\{q+y:\ y\in N^\perp,\ |y|=\eta/4\}.
```

Since $`dR\lt\eta^2/(64R)\le\eta/64`$, we have $`\Sigma\subset U(e,\eta)\subset V`$.

**No ball of $`\mathcal D`$ meets $`A`$.** For $`B\in\mathcal D`$ and $`y\in N^\perp`$, (8) gives

```math
|e-dm+y-c_B|^2=|{-dm}+y|^2+2dR^2+\rho_B^2\gt\rho_B^2 ,
```

because $`|c_B-e|=\rho_B`$ and $`y`$ is orthogonal to $`c_B-e`$.

**No ball that meets $`\Sigma`$ contains $`q`$.** Suppose that $`B\in\mathcal B`$ contains $`q`$ and $`q+y`$ with $`|y|=\eta/4`$. Then $`B\notin\mathcal D`$, and $`\rho_B\lt\rho_0\le R/4`$ by (10). By the parallelogram identity the midpoint $`q+y/2`$ satisfies

```math
|q+y/2-c_B|^2\le\rho_B^2-\frac{|y|^2}{4}=\rho_B^2-\frac{\eta^2}{64},\qquad\text{so}\qquad |q+y/2-c_B|\le\rho_B-\frac{\eta^2}{128\rho_B}\lt\rho_B-\frac{\eta^2}{32R} .
```

By (9) for $`y/2`$, which has length $`\eta/8\lt R`$, the point $`x=e+y/2+sm`$ lies in $`E`$ for some $`s`$ with $`0\le s\le\eta^2/(64R^2)`$, and $`|x-e|^2\le2|y/2|^2`$, so $`|x-e|\lt\eta`$. Its distance from $`q+y/2`$ is $`(s+d)R\lt\eta^2/(32R)`$. Hence $`|x-c_B|\lt\rho_B`$ and $`x\in B^\circ`$. So $`B`$ meets $`E\cap U(e,\eta)\subset E\cap U(z,\delta_1)`$ and has more than one point in common with $`E`$. This contradicts Lemma 6.

**End of the proof.** By the last paragraph, condition (i) of Lemma 3 holds for $`\Sigma`$ and $`\mathcal C=\mathcal B`$. The conclusion of Lemma 3 fails, because $`\mathcal B`$ covers $`\Sigma\ne\emptyset`$. So condition (ii) fails, and some $`x\in\Sigma`$ is in the interior of no ball. Thus $`x\in S\cap V`$. No ball of $`\mathcal D`$ contains $`x`$. So there is an open set $`W`$ with $`x\in W\subset U(e,\eta)`$ that meets no ball of the finite set $`\mathcal D`$. By (4) there is a point $`x'\in W\cap T_\varepsilon`$. Take any $`B\in\mathcal D(x')`$. Then $`\rho_B\ge\varepsilon\ge\rho_0`$, $`B\notin\mathcal D`$, and $`B`$ meets $`U(e,\eta)`$. This contradicts (10). ∎

## Remarks

1. The proof uses the inner product in an essential way. Two spheres in a Hilbert space meet in a set that lies in a hyperplane, which turns balls into slices in Lemma 3 and makes the set $`E`$ a sphere. The case of $`\ell_p(\Gamma)`$ with $`p\ne2`$, $`1\lt p\lt\infty`$, is not covered.
2. All balls are closed. For coverings by open balls the corresponding theorem is due to De Bernardi. Coverings that use both open and closed balls are not treated.
3. Positive radii are needed, because the family of all single points is a point-finite covering. The proof uses them in Section 3, where $`S=\bigcup_jT_{1/j}`$, and in Section 4, where the vectors $`a_B(x)`$ must not vanish.

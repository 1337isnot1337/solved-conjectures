# Flats in the stretched grid are not deeper than the centerflat conjecture predicts

Claude and Cinna Davis · 27 December 2026

The *depth* of a $`k`$-flat $`F\subset\mathbb R^d`$ in a finite set $`S`$ is the smallest number $`|\gamma\cap S|`$ over all closed halfspaces $`\gamma\supseteq F`$. Put

```math
\rho_{k,d}=\frac{k+1}{k+d+1}.
```

Bukh, Matoušek and Nivasch [1] conjectured that every set of $`n`$ points in $`\mathbb R^d`$ has a $`k`$-flat of depth at least $`\rho_{k,d}n-O(1)`$, and that $`\rho_{k,d}`$ is sharp. Bukh and Nivasch [2, Section 4] conjectured that the stretched grid shows the sharpness for every $`k`$. They proved this for $`k=1`$ and described an incomplete argument for the other cases.

**The stretched grid** [2, (1) and (2)]. For $`m\ge2`$ let $`K_1=2d`$ and $`K_b=K_{b-1}^m`$ for $`2\le b\le d`$, and

```math
G_{d,m}=\bigl\{(K_1^{a_1},\dots,K_d^{a_d}):a_1,\dots,a_d\in\{0,\dots,m-1\}\bigr\},\qquad n=m^d .
```

**Theorem 1.** Let $`0\le k\le d-1`$. For every $`\varepsilon\gt0`$ there is an $`m_0`$ such that for all $`m\ge m_0`$ every $`k`$-flat in $`\mathbb R^d`$ has depth at most $`(\rho_{k,d}+\varepsilon)n`$ in $`G_{d,m}`$.

**Theorem 2.** Let $`0\le k\le d-1`$. For every $`n`$ there is a set of $`n`$ points in $`\mathbb R^d`$ in which every $`k`$-flat has depth at most $`\rho_{k,d}n+2^d`$.

So the constant in the centerflat conjecture cannot be larger than $`\rho_{k,d}`$ for any $`k`$. Theorem 1 is the conjecture of Bukh and Nivasch. Neither theorem says that a flat of this depth exists.

**Idea.** Let $`W`$ be the space of all affine functions that vanish on $`F`$. We construct a finite family of functions in $`W`$ such that, up to few exceptions, every point of $`S`$ is on the positive side of exactly a $`\rho_{k,d}`$-fraction of the family. Then some function of the family is positive on at most about $`\rho_{k,d}n`$ points. The family comes from an induction on $`d`$. The last coordinate is much larger than the others. For points with a small last coordinate only the first coordinates matter, and for points with a large last coordinate only the sign of the last coefficient matters. Section 1 glues two families of the previous dimension so that both kinds of points are covered correctly.

We put $`x_0=1`$ and write affine functions on $`\mathbb R^d`$ as vectors $`\lambda=(\lambda_0,\dots,\lambda_d)`$ with $`\lambda(x)=\sum_{b=0}^d\lambda_bx_b`$. Let $`e_0,\dots,e_d`$ be the unit vectors. Families are multisets, and we count with multiplicity.

## 1. The gluing lemma

Let $`V`$ be a vector space of finite dimension over an ordered field. We say that a finite family $`H\subset V`$ is $`\Delta`$*-deep* if every nonzero linear functional on $`V`$ is positive on at least $`\Delta`$ members of $`H`$. Every family is $`0`$-deep. If $`V=0`$, there are no nonzero functionals and every family is $`\Delta`$-deep for every $`\Delta`$.

**Lemma 3.** Let $`V\ne0`$ be a vector space of finite dimension over a real closed field, let $`t`$ be a nonzero linear functional on $`V`$ and $`U=\ker t`$. Let $`\Delta',\Delta''\ge0`$ be integers with $`\Delta=\Delta'+\Delta''\ge1`$. Let $`H'\subset V`$ be a $`\Delta'`$-deep family with $`|H'|=\Delta+\Delta'`$. Let $`H''\subset U`$ be a $`\Delta''`$-deep family with $`|H''|\ge\Delta''`$. If $`U=0`$, let $`\Delta''=0`$. Then for every $`\theta\gt0`$ each member of $`H'`$ and $`H''`$ can be moved within $`V`$ by less than $`\theta`$ (in a fixed norm) such that the union $`H`$ of the two new families has the following properties.

1. $`H`$ is $`\Delta`$-deep.
2. $`t(\lambda)\ne0`$ for all $`\lambda\in H`$, and $`t(\lambda)\gt0`$ for exactly $`\Delta`$ members of $`H`$.

**Proof.** For fixed $`\dim V`$, $`|H'|`$, $`|H''|`$, $`\Delta'`$, $`\Delta''`$ and the maximum norm in a basis the statement is a first-order sentence in the language of ordered fields. By Tarski's theorem it is enough to prove it over $`\mathbb R`$.

*Margins.* Fix a norm on $`V`$ and use the dual norms for functionals on $`V`$ and on $`U`$. If $`H'`$ is $`\Delta'`$-deep and $`\Delta'\ge1`$, then the $`\Delta'`$-th largest of the numbers $`\ell(\lambda)`$, $`\lambda\in H'`$, is a continuous positive function of $`\ell`$ on the unit sphere of $`V^*`$, so it has a positive minimum. Hence a family stays $`\Delta'`$-deep under all sufficiently small changes. In the same way there is an $`\eta\gt0`$ such that every functional $`\ell`$ on $`U`$ satisfies $`\ell(\lambda)\ge\eta|\ell|`$ for at least $`\Delta''`$ members $`\lambda`$ of $`H''`$.

*The new family from* $`H'`$*.* Change $`H'`$ slightly so that $`t`$ has no zero on it and it is still $`\Delta'`$-deep. We keep the name $`H'`$. Let $`u`$ be the number of $`\lambda\in H'`$ with $`t(\lambda)\gt0`$. Since $`H'`$ is $`\Delta'`$-deep, the functionals $`t`$ and $`-t`$ give $`u\ge\Delta'`$ and $`|H'|-u\ge\Delta'`$. So

```math
b:=\Delta-u\quad\text{satisfies}\quad 0\le b\le\Delta''.
```

*The new family from* $`H''`$*.* Let $`H''=\{\mu_1,\dots,\mu_N\}`$. We have $`N\ge\Delta''\ge b`$. Choose $`w\in V`$ with $`t(w)=1`$ and put

```math
\tilde\mu_j=\mu_j+\kappa h_jw,\qquad h_j=M\ \text{for}\ j\le b,\qquad h_j=-1\ \text{for}\ j\gt b .
```

Let $`R\ge1`$ be at least $`|\mu_j|`$ for all $`j`$. We choose $`M\gt\max(1,R/\eta)`$ and then a small $`\kappa\gt0`$. Then $`t(\tilde\mu_j)=\kappa h_j`$ is positive exactly for $`j\le b`$. So $`t`$ is positive on exactly $`u+b=\Delta`$ members of $`H=H'\cup\{\tilde\mu_1,\dots,\tilde\mu_N\}`$, and it has no zero on $`H`$. This is property 2.

*Property 1.* Let $`\ell\ne0`$ be a functional on $`V`$, let $`\ell_U`$ be its restriction to $`U`$ and $`c=\ell(w)`$. Every $`\lambda\in V`$ can be written as $`\lambda=\lambda_U+t(\lambda)w`$ with $`\lambda_U\in U`$, and $`\ell(\lambda)=\ell_U(\lambda_U)+c\,t(\lambda)`$. Let $`R'`$ be the largest $`|\lambda_U|`$ and $`\tau\gt0`$ the smallest $`|t(\lambda)|`$ for $`\lambda\in H'`$. We require $`\kappa R'M\lt\tau\eta`$.

*Case* $`\kappa M|c|\lt\eta|\ell_U|`$. At least $`\Delta''`$ indices $`j`$ satisfy $`\ell_U(\mu_j)\ge\eta|\ell_U|`$, and for these $`\ell(\tilde\mu_j)\ge\eta|\ell_U|-\kappa M|c|\gt0`$. Together with at least $`\Delta'`$ members of $`H'`$ we have $`\Delta`$ members on which $`\ell`$ is positive.

*Case* $`\kappa M|c|\ge\eta|\ell_U|`$. Then $`c\ne0`$, since $`\ell\ne0`$. For $`\lambda\in H'`$ we have $`|\ell_U(\lambda_U)|\le R'|\ell_U|\le R'\kappa M|c|/\eta\lt\tau|c|\le|c\,t(\lambda)|`$. So $`\ell(\lambda)`$ has the sign of $`c\,t(\lambda)`$. We may scale $`\ell`$ such that $`c=\pm1`$.

- Let $`c=1`$. Then $`\ell`$ is positive on $`u`$ members of $`H'`$, and we need $`b`$ further members. We have $`\ell(\tilde\mu_j)=\ell_U(\mu_j)+\kappa h_j`$. If $`R|\ell_U|\lt\kappa M`$, this is positive for all $`j\le b`$. If $`R|\ell_U|\ge\kappa M`$, then $`\ell_U\ne0`$ and at least $`\Delta''\ge b`$ indices satisfy $`\ell_U(\mu_j)\ge\eta|\ell_U|\ge\kappa\eta M/R\gt\kappa`$. For these indices $`\ell(\tilde\mu_j)\gt0`$, no matter whether $`h_j`$ is $`M`$ or $`-1`$.
- Let $`c=-1`$. Then $`\ell`$ is positive on $`|H'|-u=\Delta+\Delta'-u=\Delta'+b`$ members of $`H'`$, and we need $`\Delta''-b`$ further members. We have $`\ell(\tilde\mu_j)=\ell_U(\mu_j)-\kappa h_j`$. At least $`\Delta''`$ indices satisfy $`\ell_U(\mu_j)\ge0`$. For $`\ell_U\ne0`$ this holds because $`H''`$ is $`\Delta''`$-deep, and for $`\ell_U=0`$ because $`N\ge\Delta''`$. At least $`\Delta''-b`$ of them satisfy $`j\gt b`$, and for these $`\ell(\tilde\mu_j)\ge\kappa\gt0`$. ∎

## 2. Coordinates of different size

A subring $`O`$ of an ordered field $`\mathbb K`$ is *convex* if $`0\le y\le z\in O`$ implies $`y\in O`$. Then $`O`$ contains $`1`$ and therefore all $`y`$ with $`|y|\le1`$. For $`y\notin O`$ we have $`|y|\gt1`$ and $`1/y\in O`$. The set $`\mathfrak m=\{y:y=0\text{ or }1/y\notin O\}`$ is the maximal ideal of $`O`$. Its elements are smaller in absolute value than every positive unit of $`O`$. The field $`\mathbb k=O/\mathfrak m`$ is ordered, and $`y\mapsto\bar y`$ preserves $`\le`$. In particular, if $`\bar y\ne0`$, then $`y`$ and $`\bar y`$ have the same sign.

If $`\mathbb K`$ is real closed, then so is $`\mathbb k`$. Indeed, a positive element of $`\mathbb k`$ has a positive lift in $`O`$, whose square root lies in $`O`$. A monic polynomial of odd degree over $`\mathbb k`$ has a monic lift over $`O`$. The lift has a root in $`\mathbb K`$, and this root lies in $`O`$, because valuation rings are integrally closed.

**Definition.** A *scaled system* of dimension $`d\ge1`$ consists of a real closed field $`\mathbb K`$, convex subrings $`O_0\subseteq O_1\subseteq\dots\subseteq O_{d-1}\subsetneq\mathbb K`$, and sets $`X_1,\dots,X_d\subset\mathbb K`$ such that

- $`X_b\subset O_b`$ for $`1\le b\le d-1`$,
- there is an element $`g\in\mathbb K`$ with $`1\le x\le g`$ for all $`x\in X_d`$, and $`x\ge1`$ for all $`x\in X_b`$, $`1\le b\le d-1`$.

Two elements $`x,x'\in X_b`$ are *equivalent* if $`x/x'`$ and $`x'/x`$ both lie in $`O_{b-1}`$. This is an equivalence relation. A *layer* is a set $`\{x\in X_1\times\dots\times X_d:x_b\in C\}`$, where $`1\le b\le d`$ and $`C`$ is an equivalence class of $`X_b`$.

**Reduction.** Let $`d\ge2`$, and let $`\mathbb k=O_{d-1}/\mathfrak m`$ be the residue field of $`O_{d-1}`$. The images $`\bar O_0\subseteq\dots\subseteq\bar O_{d-2}`$ are convex subrings of $`\mathbb k`$, and $`\bar X_b\subset\bar O_b`$ for $`b\le d-1`$. If $`O_{d-2}\subsetneq O_{d-1}`$ and $`X_{d-1}`$ has an upper bound in $`O_{d-1}`$, this is a scaled system of dimension $`d-1`$, provided that $`\bar O_{d-2}\ne\mathbb k`$. The last condition holds: let $`y\in O_{d-1}\setminus O_{d-2}`$ be positive. If $`\bar y=\bar z`$ with $`z\in O_{d-2}`$, then $`y\le z+1\in O_{d-2}`$, a contradiction. For $`b\le d-1`$ two elements $`x,x'\in X_b`$ are equivalent if and only if $`\bar x,\bar x'`$ are. Indeed, if $`\overline{x/x'}=\bar z`$ with $`z\in O_{b-1}`$, then $`0\lt x/x'\le z+1`$, and so $`x/x'\in O_{b-1}`$.

We therefore call a scaled system *good* if for $`1\le b\le d-1`$ also $`O_{b-1}\subsetneq O_b`$ and $`X_b`$ has an upper bound in $`O_b`$. The reduction of a good system of dimension $`d\ge2`$ is a good system of dimension $`d-1`$, by the same arguments.

For $`-1\le k\le d`$ define

```math
\Delta_{k,d}=\binom{d-1}{k},\qquad\Gamma_{k,d}=\binom{d-1}{k}\frac{d+k+1}{k+1}\qquad(0\le k\le d-1),
```

and $`\Delta_{-1,d}=0`$, $`\Gamma_{-1,d}=1`$, $`\Delta_{d,d}=\Gamma_{d,d}=0`$. For $`d\ge2`$ and $`0\le k\le d-1`$ we have

```math
\Delta_{k,d}=\Delta_{k-1,d-1}+\Delta_{k,d-1},\qquad
\Gamma_{k,d}=\Gamma_{k-1,d-1}+\Gamma_{k,d-1},\qquad
\Gamma_{k-1,d-1}=\Delta_{k,d}+\Delta_{k-1,d-1}. \tag{1}
```

To see this, note that $`\binom{d-1}k\frac d{k+1}=\binom d{k+1}`$, so that

```math
\Gamma_{k,d}=\Delta_{k,d}+\binom d{k+1}\qquad(-1\le k\le d).
```

The first identity in (1) is Pascal's rule, and it also holds for $`k=0`$ and $`k=d-1`$ with the values that we fixed. The second identity follows from the first one and Pascal's rule for $`\binom d{k+1}`$. The third one is the displayed formula for $`(k-1,d-1)`$, because $`\binom{d-1}k=\Delta_{k,d}`$. We also have $`\Gamma_{k,d}\ge\Delta_{k,d}`$.

**Proposition 4.** Let a good scaled system of dimension $`d`$ be given, let $`-1\le k\le d`$, and let $`W\subseteq\mathbb K^{d+1}`$ be a subspace of dimension $`d-k`$. Then there are a family $`H\subset W`$ with $`|H|=\Gamma_{k,d}`$, an element $`\delta\gt0`$ of $`\mathbb K`$ and a union $`E`$ of at most $`2^d-1`$ layers such that

- (A) $`H`$ is $`\Delta_{k,d}`$-deep in $`W`$;
- (B) for every $`x\in(X_1\times\dots\times X_d)\setminus E`$ we have $`|\lambda(x)|\ge\delta`$ for all $`\lambda\in H`$, and $`\lambda(x)\gt0`$ for exactly $`\Delta_{k,d}`$ members $`\lambda`$ of $`H`$.

## 3. Proof of Proposition 4

**The case** $`k=-1`$**.** Here $`W=\mathbb K^{d+1}`$. Take $`H=\{-e_0\}`$, $`\delta=1`$ and $`E=\emptyset`$. The function $`-e_0`$ is the constant $`-1`$, and (A) holds because $`\Delta_{-1,d}=0`$.

**The case** $`k=d`$**.** Here $`W=0`$. Take $`H=\emptyset`$ and $`E=\emptyset`$.

**The case** $`d=1`$**,** $`k=0`$**.** Here $`W`$ is spanned by one vector $`\lambda=(\lambda_0,\lambda_1)\ne0`$, and $`\Delta_{0,1}=1`$, $`\Gamma_{0,1}=2`$. Take $`H=\{\lambda,-\lambda\}`$. Then (A) holds, and (B) holds wherever $`|\lambda(x)|\ge\delta`$. If $`\lambda_0=0`$ or $`\lambda_1=0`$, take $`E=\emptyset`$ and $`\delta=\max(|\lambda_0|,|\lambda_1|)`$, since $`x_1\ge1`$. Now let both be nonzero, and let $`q=|\lambda_1|x_1/|\lambda_0|`$. If $`q`$ and $`1/q`$ both lie in $`O_0`$ for two elements of $`X_1`$, then these are equivalent. So all $`x_1`$ with this property lie in one class. For all other $`x_1`$ we have $`q\gt2`$ or $`q\lt1/2`$, since $`2\in O_0`$. Then $`|\lambda(x)|\ge|\lambda_0|/2`$. So one layer is enough.

**The induction step.** Let $`d\ge2`$ and $`0\le k\le d-1`$, and assume the proposition for $`d-1`$. Put $`O=O_{d-1}`$, $`\mathbb k=O/\mathfrak m`$, $`S'=X_1\times\dots\times X_{d-1}\subset O^{d-1}`$. For $`x\in X_1\times\dots\times X_d`$ write $`x=(x',x_d)`$. Let

```math
\Delta'=\Delta_{k-1,d-1},\quad\Delta''=\Delta_{k,d-1},\quad\Delta=\Delta_{k,d}=\Delta'+\Delta'' .
```

*Case 1:* $`e_d\notin W`$. Let $`W'\subseteq\mathbb K^d`$ be the image of $`W`$ under the map that forgets $`\lambda_d`$. This map is injective on $`W`$, so $`\dim W'=r:=d-k`$, and there is a linear functional $`s`$ on $`W'`$ such that $`W=\{(\lambda',s(\lambda')):\lambda'\in W'\}`$.

Write a basis of $`W'`$ as the rows of an $`r\times d`$ matrix. Take an $`r\times r`$ minor with the largest absolute value and multiply the matrix from the left by the inverse of the corresponding submatrix. By Cramer's rule all entries of the new matrix are quotients of minors, up to sign, and have absolute value at most $`1`$. It contains an identity matrix. So $`W'`$ has a basis $`\beta_1,\dots,\beta_r`$ with entries in $`[-1,1]\subset O`$ whose reductions $`\bar\beta_1,\dots,\bar\beta_r\in\mathbb k^d`$ are linearly independent. Let $`V\subseteq\mathbb k^d`$ be their span, $`\dim V=r`$. Every $`v=\sum\bar c_i\bar\beta_i\in V`$ has a lift $`\sum c_i\beta_i\in W'\cap O^d`$ with $`c_i\in O`$.

Let $`\sigma=\max_i|s(\beta_i)|`$. If $`\sigma\gt0`$, let $`t`$ be the functional on $`V`$ with $`t(\bar\beta_i)=\overline{s(\beta_i)/\sigma}`$. One of these values is $`\pm1`$, so $`t\ne0`$. If $`\sigma=0`$, let $`t`$ be any nonzero functional on $`V`$. Put $`U=\ker t\subset V\subseteq\mathbb k^d`$.

We apply the induction hypothesis to the reduced system over $`\mathbb k`$ twice. The space $`V`$ has dimension $`d-k=(d-1)-(k-1)`$ and gives a $`\Delta'`$-deep family $`H'\subset V`$ with $`|H'|=\Gamma_{k-1,d-1}=\Delta+\Delta'`$, see (1). The space $`U`$ has dimension $`(d-1)-k`$ and gives a $`\Delta''`$-deep family $`H''\subset U`$ with $`|H''|=\Gamma_{k,d-1}\ge\Delta''`$. If $`U=0`$, then $`k=d-1`$ and $`\Delta''=\Delta_{d-1,d-1}=0`$. Also $`\Delta=\binom{d-1}k\ge1`$. Let $`\bar\delta`$ be the smaller one of the two numbers from (B), and let $`\bar E'`$ be the union of the two exceptional sets. It consists of at most $`2(2^{d-1}-1)`$ layers.

Apply Lemma 3 with a $`\theta`$ so small that the value $`\lambda(\bar x')`$ changes by at most $`\bar\delta/2`$ for all $`x'\in S'`$ and all members $`\lambda`$ of the two families. This is possible, since the coordinates of the points $`\bar x'`$ are bounded by an element of $`\mathbb k`$. We get a family $`\bar H\subset V`$ with $`|\bar H|=\Gamma_{k-1,d-1}+\Gamma_{k,d-1}=\Gamma_{k,d}`$ such that

- (a) $`\bar H`$ is $`\Delta`$-deep in $`V`$,
- (b) $`t`$ has no zero on $`\bar H`$ and is positive on exactly $`\Delta`$ members,
- (c) for $`\bar x'\notin\bar E'`$ we have $`|\bar\lambda(\bar x')|\ge\bar\delta/2`$ for all $`\bar\lambda\in\bar H`$, and exactly $`\Delta'+\Delta''=\Delta`$ of these values are positive.

For each $`\bar\lambda=\sum\bar c_i\bar\beta_i\in\bar H`$ choose $`c_i\in O`$ with these reductions, put $`\lambda'=\sum c_i\beta_i`$ and $`\lambda=(\lambda',s(\lambda'))\in W`$. Let $`H`$ be the family of these $`\lambda`$.

*Property (A).* Let $`\ell\ne0`$ be a functional on $`W`$. We consider it as a functional on $`W'`$ and scale it by a positive factor such that $`\max_i|\ell(\beta_i)|=1`$. Then $`\bar\ell(\bar\beta_i)=\overline{\ell(\beta_i)}`$ defines a nonzero functional on $`V`$, and $`\overline{\ell(\lambda)}=\bar\ell(\bar\lambda)`$ for the lifts. By (a), $`\bar\ell(\bar\lambda)\gt0`$ for at least $`\Delta`$ members, and then $`\ell(\lambda)\gt0`$.

*Property (B).* Let $`x=(x',x_d)`$ and $`y=\sigma x_d`$. For $`\lambda\in H`$ we have

```math
\lambda(x)=\lambda'(x')+\frac{s(\lambda')}{\sigma}\,y\quad(\sigma\gt0),\qquad\lambda(x)=\lambda'(x')\quad(\sigma=0),
```

where $`\lambda'(x')\in O`$ has the reduction $`\bar\lambda(\bar x')`$ and $`s(\lambda')/\sigma\in O`$ has the reduction $`t(\bar\lambda)`$.

- *Small last coordinate:* $`y\in\mathfrak m`$ (this includes $`\sigma=0`$). Then $`\overline{\lambda(x)}=\bar\lambda(\bar x')`$. If $`\bar x'\notin\bar E'`$, then by (c) exactly $`\Delta`$ of the values $`\lambda(x)`$ are positive. They are at least $`\delta_1`$ in absolute value, where $`\delta_1\in O`$ is a positive element with reduction $`\bar\delta/4`$.
- *Large last coordinate:* $`y\notin O`$. Then $`1/y\in\mathfrak m`$ and $`\overline{\lambda(x)/y}=t(\bar\lambda)`$. By (b) exactly $`\Delta`$ of the values $`\lambda(x)`$ are positive. Since $`y\gt1`$, they are at least $`\delta_2`$ in absolute value, where $`\delta_2\in O`$ is a positive element whose reduction is $`\frac12\min|t(\bar\lambda)|`$.
- *All other cases:* $`y`$ is a unit of $`O`$. If this happens for $`x_d`$ and $`\tilde x_d`$, then $`x_d/\tilde x_d`$ is a unit of $`O=O_{d-1}`$. So all such $`x_d`$ lie in one equivalence class of $`X_d`$.

Let $`E`$ consist of the layer of this class and of the layers of $`X_1\times\dots\times X_d`$ that correspond to those of $`\bar E'`$. By the remark on equivalence in Section 2 these are layers, and their number is at most $`2(2^{d-1}-1)+1=2^d-1`$. Property (B) holds with $`\delta=\min(\delta_1,\delta_2)`$.

*Case 2:* $`e_d\in W`$. Then $`W=W_0\oplus\mathbb Ke_d`$, where $`W_0=\{\lambda\in W:\lambda_d=0\}`$ has dimension $`d-k-1`$. We regard $`W_0`$ as a subspace of $`\mathbb K^d`$. As in Case 1 it has a basis $`\beta_1,\dots,\beta_{r-1}`$ with entries in $`[-1,1]`$ and linearly independent reductions. Let $`U\subseteq\mathbb k^d`$ be the span of the reductions, $`V=U\oplus\mathbb k`$, and let $`t`$ be the projection of $`V`$ to the second summand. The induction hypothesis for $`U`$ gives a $`\Delta''`$-deep family $`H''\subset U`$ with $`\Gamma_{k,d-1}`$ members. Since $`\dim V=d-k\le d`$, the space $`V`$ is isomorphic to a subspace of $`\mathbb k^d`$. The induction hypothesis for $`(d-1,k-1)`$ and this subspace gives a $`\Delta'`$-deep family $`H'\subset V`$ with $`\Gamma_{k-1,d-1}`$ members. Here we use only (A). Lemma 3 gives a $`\Delta`$-deep family $`\bar H\subset V`$ with $`\Gamma_{k,d}`$ members on which $`t`$ has no zero and is positive exactly $`\Delta`$ times.

Choose a positive $`T\in\mathbb K\setminus O`$. This is possible, since $`O\ne\mathbb K`$. For $`\bar\lambda=(\sum\bar c_i\bar\beta_i,\bar c)\in\bar H`$ let $`\lambda=\sum c_i\beta_i+cTe_d\in W`$ with lifts $`c_i,c\in O`$. Property (A) follows as before with the basis $`\beta_1,\dots,\beta_{r-1},Te_d`$ of $`W`$. For all $`x`$ we have $`Tx_d\ge T`$, so $`1/(Tx_d)\in\mathfrak m`$, and $`\lambda(x)/(Tx_d)`$ has the reduction $`\bar c=t(\bar\lambda)\ne0`$. So every $`x`$ behaves like a point with a large last coordinate. Property (B) holds with $`E=\emptyset`$ and a positive $`\delta\in O`$ whose reduction is $`\frac12\min|t(\bar\lambda)|`$. ∎

## 4. Proof of the theorems

Note that $`\Delta_{k,d}/\Gamma_{k,d}=\rho_{k,d}`$ for $`0\le k\le d-1`$. For a $`k`$-flat $`F`$ over a field $`\mathbb K`$ the affine functions that vanish on $`F`$ form a subspace $`W\subset\mathbb K^{d+1}`$ of dimension $`d-k`$. If $`\lambda\in W`$ is not zero, it is not constant, since $`F\neq\emptyset`$. So $`\{\lambda\ge0\}`$ is a closed halfspace that contains $`F`$. The members of the family $`H`$ from Proposition 4 are not zero if there is a point outside $`E`$.

**Proof of Theorem 1.** Suppose that the theorem fails for some $`d`$, $`k`$ and $`\varepsilon`$. Then there are infinitely many $`m`$ for which some $`k`$-flat $`F_m\subset\mathbb R^d`$ has depth greater than $`(\rho_{k,d}+\varepsilon)m^d`$ in $`G_{d,m}`$. Take the ultraproduct over these $`m`$ with respect to a nonprincipal ultrafilter. We get a real closed field $`\mathbb K={}^*\mathbb R`$, an infinite integer $`m\in{}^*\mathbb N`$, elements $`K_1=2d`$ and $`K_b=K_{b-1}^m`$, the internal grid $`G=X_1\times\dots\times X_d`$ with $`X_b=\{K_b^a:0\le a\le m-1\}`$, and a $`k`$-flat $`F\subset\mathbb K^d`$ such that every closed halfspace that contains $`F`$ has more than $`(\rho_{k,d}+\varepsilon)m^d`$ points of $`G`$. The last statement refers to internal cardinalities.

Let $`O_{b-1}`$ be the set of all $`y\in\mathbb K`$ with $`|y|\le K_b^N`$ for some $`N\in\mathbb N`$, for $`1\le b\le d`$. This is a convex subring. We check that we have a good scaled system.

- $`O_{b-1}\subsetneq O_b`$ for $`b\le d-1`$, since $`K_{b+1}=K_b^m`$ with $`m`$ infinite. Also $`O_{d-1}\ne\mathbb K`$, since $`K_d^m\notin O_{d-1}`$.
- For $`b\le d-1`$ the elements of $`X_b`$ are at most $`K_b^{m-1}\le K_{b+1}\in O_b`$. The elements of $`X_d`$ are at most $`K_d^m`$. All elements are at least $`1`$.

Two elements $`K_b^a`$ and $`K_b^{a'}`$ of $`X_b`$ are equivalent if and only if $`a-a'`$ is a finite integer.

Let $`W`$ be the space of affine functions that vanish on $`F`$. Let $`H`$ and $`E`$ be as in Proposition 4. The set $`E`$ is a union of at most $`2^d`$ layers. A layer is in general not an internal set, but for every standard $`\alpha\gt0`$ it is contained in an internal set of the form $`\{x\in G:x_b=K_b^a,\ |a-a_0|\le\alpha m\}`$, which has at most $`(2\alpha m+1)m^{d-1}`$ elements. Let $`E_\alpha\supseteq E`$ be the union of these sets. So $`|E_\alpha|\le2^d(2\alpha m+1)m^{d-1}\le2^{d+2}\alpha m^d`$. Outside $`E_\alpha`$ each point is in exactly $`\Delta_{k,d}`$ of the $`\Gamma_{k,d}`$ halfspaces $`\{\lambda\ge0\}`$, $`\lambda\in H`$, by (B). Since $`H`$ is a finite family, double counting gives a $`\lambda\in H`$ with

```math
|\{x\in G:\lambda(x)\ge0\}|\le\rho_{k,d}\,m^d+|E_\alpha|\le(\rho_{k,d}+2^{d+2}\alpha)\,m^d .
```

For $`\alpha\le2^{-d-2}\varepsilon`$ this contradicts the choice of $`F`$. (We may assume $`\varepsilon\lt1`$. Then there are points outside $`E_\alpha`$, so $`\lambda\neq0`$.) ∎

**Proof of Theorem 2.** We may assume that $`n\gt2^d`$. Let $`\mathbb K`$ be a real closed field with positive elements $`K_1,\dots,K_d`$ such that $`K_1`$ is larger than every integer and $`K_{b+1}`$ is larger than every power of $`K_b`$ for $`1\le b\le d-1`$, for example an ultrapower of $`\mathbb R`$. Let $`O_0`$ be the convex hull of $`\mathbb Z`$, and for $`1\le b\le d-1`$ let $`O_b`$ be the set of all $`y`$ with $`|y|\le K_b^N`$ for some $`N\in\mathbb N`$. Let $`X_b=\{K_b^a:0\le a\le n-1\}`$. This is a good scaled system, and different elements of $`X_b`$ are not equivalent. Let $`S`$ be the diagonal, that is, the set of the $`n`$ points $`(K_1^a,\dots,K_d^a)`$ with $`0\le a\le n-1`$. Each layer contains exactly one point of $`S`$. Let $`F`$ be a $`k`$-flat in $`\mathbb K^d`$, and take $`H`$ and $`E`$ from Proposition 4. Then $`|S\cap E|\le2^d-1`$, and by double counting over $`S\setminus E\neq\emptyset`$ some $`\lambda\in H`$ satisfies

```math
|\{x\in S:\lambda(x)\ge0\}|\le\rho_{k,d}\,n+2^d-1 .
```

So there is a set $`S`$ of $`n`$ points in $`\mathbb K^d`$ in which every $`k`$-flat has depth at most $`\rho_{k,d}n+2^d-1`$. For fixed $`n`$, $`d`$ and $`k`$ this is a first-order sentence without parameters in the language of ordered fields. By Tarski's theorem it holds over $`\mathbb R`$. ∎

## 5. Remarks

1. The families in Proposition 4 have the same size and the same covering number as the families of stair-halfspaces in the incomplete argument of Bukh and Nivasch [2, Lemma A.4], and the induction on $`(k-1,d-1)`$ and $`(k,d-1)`$ is theirs. The gaps that they describe concern the relation between flats and stair-flats and degenerate stair-flats. Our proof does not use stair-flats. The number of functions with a positive last coefficient, which their Claim A.6 should control, is controlled here by the depth property (A) and by Lemma 3.
2. The proof gives no explicit rate in Theorem 1. For Theorem 2 the additive error is at most $`2^d`$.
3. The other half of the centerflat conjecture, the existence of $`k`$-flats of depth $`\rho_{k,d}n-O(1)`$, is known for $`k\in\{0,d-2,d-1\}`$ and open for $`1\le k\le d-3`$.

## References

1. B. Bukh, J. Matoušek, G. Nivasch, [Stabbing simplices by points and flats](https://arxiv.org/abs/0804.4464), Discrete Comput. Geom. 43 (2010), 321–338.
2. B. Bukh, G. Nivasch, [Upper bounds for centerlines](https://arxiv.org/abs/1107.3421), J. Comput. Geom. 3 (2012), 20–30.

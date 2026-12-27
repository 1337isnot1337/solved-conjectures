# An explicit pro-p group with a nontrivial perfect abstract quotient

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Not yet read by an independent reviewer.

**Prior work.** J. Wilson asked for a pro-$`p`$ group with a nontrivial perfect abstract quotient ([Kourovka Notebook, Problem 18.104](https://kourovkanotebookorg.wordpress.com/); also [Caprace and Monod, Problem 3.1](https://arxiv.org/pdf/1801.05187#page=2) and [Segal, Question 2](https://arxiv.org/pdf/1304.3893#page=8)). [S. Zhang](https://doi.org/10.5281/zenodo.24828360) answered this on 4 December 2026 by solving Problem 18.105. That normal subgroup comes from a transfinite choice, and the paper notes that it is not explicit. This note is a later, independent second example. Its normal subgroup is given by a formula and no choice is used. It does not answer 18.105 again, since the ring here is not commutative.

**Theorem.** For every prime $`p`$ there is an explicit Cartesian product $`G`$ of countably many finite $`p`$-groups and an explicit normal subgroup $`N\ne G`$ of the abstract group $`G`$ such that $`G/N`$ is perfect. The set $`N`$ is a countable union of closed subsets of $`G`$.

## 1. The ring

Fix $`p`$ and let $`F=\mathbb F_p`$. Let $`v(i)`$ be the exponent of 2 in the positive integer $`i`$. For $`s\ge1`$ and $`1\le i\le 2^s-1`$ let $`U_i`$ be the vector space $`F^{2^{v(i)}}`$, and let $`V_s=\bigoplus_iU_i`$. Let $`A_s`$ be the ring of linear maps $`x:V_s\to V_s`$ whose components $`x_{ij}:U_j\to U_i`$ vanish unless $`i\lt j`$. It is a finite nilpotent ring. Put
```math
A=\prod_{s\ge1}A_s .
```
We work inside the ring $`\prod_s\mathrm{End}(V_s)`$ with identity 1. For $`x\in A`$ the element $`1+x`$ is invertible, and its inverse lies in $`1+A`$. Statements about the components $`x_{ij}`$ of $`x\in A`$ refer to every $`s`$ at once. Let
```math
I=\{x\in A:\ \sup_s 2^{-s}\,\mathrm{rank}(x_s)\lt\infty\}.
```
This is a two-sided ideal of $`A`$.

**Lemma 1.** $`I\ne A`$.

*Proof.* For each $`w`$ with $`0\le w\lt s`$ there are $`2^{s-w-1}`$ indices $`i`$ with $`v(i)=w`$. Let $`x_s`$ map $`U_j`$ identically to $`U_i`$ whenever $`i\lt j`$ are neighbours among them, for every $`w`$, and let its other components be zero. Its rank is $`\sum_{w\lt s}2^w(2^{s-w-1}-1)=s2^{s-1}-2^s+1`$. So $`x=(x_s)`$ is not in $`I`$. $`\square`$

Write $`A=O\oplus R\oplus C`$, where a component $`x_{ij}`$ with $`i\lt j`$ belongs to

* $`O`$ if $`i`$ or $`j`$ is odd,
* $`R`$ if $`1\le v(i)\le v(j)`$,
* $`C`$ if $`v(i)\gt v(j)\ge1`$.

There are $`2^{s-1}`$ odd indices and their spaces have dimension 1. So elements of $`O`$ have rank at most $`2^s`$ in $`A_s`$, and $`O\subseteq I`$. Each of $`R`$, $`C`$ and $`R\oplus C`$ is closed under multiplication.

**Reflection.** For $`x\in A`$ let $`(x^\tau)_{ij}`$ be the transpose of $`x_{2^s-j,\,2^s-i}`$. This makes sense because $`v(2^s-i)=v(i)`$. The map $`\tau`$ is additive, $`(xy)^\tau=y^\tau x^\tau`$ and $`\tau^2=1`$. It preserves ranks, so $`I^\tau=I`$. Also $`C^\tau\subseteq R`$.

**Halving.** For even $`i`$ put $`i'=i+2^{v(i)-1}`$. Then $`i'\le2^s-1`$ and $`v(i')=v(i)-1`$, and $`i=i'-2^{v(i')}`$ is determined by $`i'`$. The space $`U_i`$ has twice the dimension of $`U_{i'}`$, and we identify $`U_i=U_{i'}\oplus U_{i'}`$. Let $`a,c\in A`$ be the elements whose only nonzero components are $`a_{i,i'}`$ and $`c_{i,i'}`$ for even $`i`$, the embeddings of $`U_{i'}`$ as the first and the second summand of $`U_i`$.

**Lemma 2.** Let $`z\in R`$. There are $`b,d\in A`$ with $`z=ab+cd`$. Their components in rows that are not of the form $`i'`$ vanish, and $`b_{i'j}`$, $`d_{i'j}`$ are the two coordinates of $`z_{ij}:U_j\to U_{i'}\oplus U_{i'}`$.

*Proof.* The formula defines $`b`$ and $`d`$. They lie in $`A`$: if $`z_{ij}\ne0`$ then $`i\lt j`$ and $`2^{v(i)}`$ divides $`j-i`$, so $`j\ge i+2^{v(i)}\gt i'`$. $`\square`$

By Lemma 2 and the reflection, every element of $`A`$ is the sum of an element of $`I`$ and four products of two elements of $`A`$.

## 2. Homomorphisms on 1 + A

**Proposition 3.** Let $`D`$ be an abelian group, written additively, and let $`\delta:1+A\to D`$ be a homomorphism such that

1. $`\delta(1+x)=0`$ for $`x\in I`$,
2. $`\delta(1+xy)=\delta(1+yx)`$ for $`x,y\in A`$.

Then $`\delta=0`$.

*Proof.* *Step 1: $`\delta(1+u)=0`$ for $`u\in R`$.* For $`z\in R`$ take $`b,d`$ as in Lemma 2 and put
```math
P(z)=ba,\qquad Q(z)=d(1+ab)^{-1}c .
```
Since $`1+z=(1+ab)\big(1+(1+ab)^{-1}c\cdot d\big)`$, property 2 gives
```math
\delta(1+z)=\delta(1+P(z))+\delta(1+Q(z)).\tag{1}
```
A nonzero component of $`P(z)`$ or $`Q(z)`$ is in a position $`(i',j')`$ with $`i,j`$ even and $`v(i)\le v(j)`$. Here we use that $`ab\in R`$, so that a nonzero component $`k,j`$ of $`(1+ab)^{-1}`$ has $`v(k)\le v(j)`$. Since $`v(i')\le v(j')`$, both elements lie in $`O\oplus R`$. Let $`P_0(z)`$ and $`Q_0(z)`$ be their components in $`R`$. For $`x\in O`$ and $`y\in R`$ we have $`1+x+y=(1+x(1+y)^{-1})(1+y)`$ and $`x(1+y)^{-1}\in I`$, so $`\delta(1+x+y)=\delta(1+y)`$. Thus we may replace $`P,Q`$ by $`P_0,Q_0`$ in (1).

We claim that there is $`z\in R`$ with
```math
1+z=(1+u)(1+P_0(z))(1+Q_0(z)).\tag{2}
```
Call $`v(i)`$ the level of row $`i`$. If $`x,y\in R`$ then the rows of level at least $`w`$ of $`xy`$ and of $`(1+x)^{-1}`$ depend only on the rows of level at least $`w`$ of $`x`$ and $`y`$, because $`x_{ik}\ne0`$ implies $`v(k)\ge v(i)`$. Row $`i'`$ of $`P(z)`$ depends only on row $`i`$ of $`z`$. Row $`i'`$ of $`Q(z)`$ depends only on row $`i`$ of $`z`$ and on the rows of $`(1+ab)^{-1}`$ of level at least $`v(i)`$, hence only on rows of $`z`$ of level at least $`v(i)=v(i')+1`$. So the rows of level $`w`$ on the right side of (2) depend on $`u`$ and on the rows of $`z`$ of level greater than $`w`$. In $`A_s`$ the levels are at most $`s-1`$, so (2) defines the rows of $`z_s`$ of levels $`s-1,s-2,\dots,1`$ one after another. The right side of (2) lies in $`1+R`$, so $`z\in R`$.

Apply $`\delta`$ to (2) and compare with (1). This gives $`\delta(1+u)=0`$.

*Step 2: $`\delta(1+u)=0`$ for $`u\in C`$.* Put $`\delta'(1+x)=\delta(1+x^\tau)`$. This is a homomorphism because $`D`$ is abelian, and it has properties 1 and 2. By Step 1 it vanishes on $`1+R`$. Since $`u^\tau\in R`$ we get $`\delta(1+u)=\delta'(1+u^\tau)=0`$.

*Step 3: the general case.* Let $`x\in A`$ and write $`x=x_0+y`$ with $`x_0\in O`$ and $`y\in R\oplus C`$. As in Step 1, $`\delta(1+x)=\delta(1+y)`$. It remains to write $`1+y=(1+r)(1+t)`$ with $`r\in R`$ and $`t\in C`$. This can be done in each $`A_s`$ separately. Let $`R_s,C_s`$ be the parts of $`R,C`$ in $`A_s`$. The sets $`1+R_s`$ and $`1+C_s`$ are subgroups of the finite group $`1+(R_s\oplus C_s)`$ with trivial intersection, and the product of their orders is the order of that group. So every element of the group is such a product. By Steps 1 and 2, $`\delta(1+x)=0`$. $`\square`$

## 3. The group

Let
```math
G=1+M_3(A)=\prod_{s\ge1}\big(1+M_3(A_s)\big),\qquad N=1+M_3(I).
```
Each factor is a finite $`p`$-group, since $`M_3(A_s)`$ is a finite nilpotent ring of $`p`$-power order. With the product topology $`G`$ is a pro-$`p`$ group. The set $`N`$ is the kernel of the reduction of $`G`$ modulo the ideal $`M_3(I)`$ of $`M_3(A)`$, so it is a normal subgroup. By Lemma 1, $`N\ne G`$. For each integer $`m`$ the elements $`x\in M_3(A)`$ whose entries have rank at most $`m2^s`$ in $`A_s`$ for every $`s`$ form a closed set, and $`N`$ is the union of the corresponding sets $`1+x`$.

*Proof of the Theorem.* Let $`\varphi:G\to D`$ be a homomorphism to an abelian group, written additively, with $`\varphi(N)=0`$. We show that $`\varphi=0`$. This proves that $`G/N`$ is perfect.

For $`i\ne j`$ and $`x\in A`$ let $`e_{ij}(x)=1+xE_{ij}`$, where $`E_{ij}`$ is the matrix unit. If $`i,j,k`$ are distinct then $`[e_{ik}(x),e_{kj}(y)]=e_{ij}(xy)`$. By the remark after Lemma 2, $`e_{ij}(x)`$ is a product of an element $`e_{ij}(x_0)`$ with $`x_0\in I`$ and four such commutators. So $`\varphi(e_{ij}(x))=0`$.

For $`x\in A`$ let $`\delta_i(1+x)`$ be the value of $`\varphi`$ at the diagonal matrix with $`1+x`$ in place $`i`$ and 1 in the other two places. This is a homomorphism $`1+A\to D`$ with property 1 of Proposition 3. Let $`x,y\in A`$. The identity
```math
\begin{pmatrix}1&x\\0&1\end{pmatrix}\begin{pmatrix}1&0\\y&1\end{pmatrix}
=\begin{pmatrix}1&0\\y(1+xy)^{-1}&1\end{pmatrix}
\begin{pmatrix}1+xy&0\\0&(1+yx)^{-1}\end{pmatrix}
\begin{pmatrix}1&(1+xy)^{-1}x\\0&1\end{pmatrix}
```
in the places $`i\ne j`$ gives $`\delta_i(1+xy)=\delta_j(1+yx)`$. It holds for all $`i\ne j`$ and all $`x,y`$, so with the third index $`k`$ we get
```math
\delta_i(1+xy)=\delta_j(1+yx)=\delta_k(1+xy)=\delta_i(1+yx).
```
This is property 2. By Proposition 3, $`\delta_i=0`$.

Finally let $`g\in G`$. Its diagonal entries lie in $`1+A`$ and are invertible there, and this remains true during Gaussian elimination. So $`g`$ is a product of matrices $`e_{ij}(x)`$ and a diagonal matrix with entries in $`1+A`$. Hence $`\varphi(g)=0`$. $`\square`$

## 4. Remarks

* The quotient $`Q=A/I`$ is a nonzero ring with $`Q^2=Q`$, although $`A`$ is a product of finite nilpotent rings.
* A finitely generated pro-$`p`$ group has no nontrivial perfect quotient ([Barnea et al., Lemma 9.5](https://arxiv.org/pdf/2507.04120v3#page=38)). The group $`G`$ here is countably based and not finitely generated.

# Unexpected systems of parameters of acyclic complexes

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3641](https://github.com/1337isnot1337/solved-conjectures/issues/3641)

We answer [Question 7.2](https://arxiv.org/pdf/2510.10884#page=23) of Holleben.

## 1. Statements

Let $`K`$ be any field and $`\Delta`$ a $`d`$-dimensional simplicial complex with vertices $`x_1,\ldots,x_n`$ that is Cohen–Macaulay over $`K`$. Let $`R=K[x_1,\ldots,x_n]`$, let $`I_\Delta`$ be the Stanley–Reisner ideal, $`K[\Delta]=R/I_\Delta`$, and let
```math
\frac{h_\Delta(q)}{(1-q)^{d+1}}
```
be the Hilbert series of $`K[\Delta]`$. We write $`f_j`$ or $`f_j(\Delta)`$ for the number of $`j`$-dimensional faces, with $`f_{-1}=1`$ and $`f_{-2}=0`$. Put $`L=x_1+\cdots+x_n`$ and, for an integer $`a\ge1`$, let $`A(a)=R/(I_\Delta+(x_1^a,\ldots,x_n^a))`$.

By [Definition 3.2](https://arxiv.org/pdf/2510.10884#page=9) of the paper, $`\theta_1,\ldots,\theta_{d+1}\in R`$ is an *$`a`$-unexpected system of parameters* of total degree $`t\ge\deg h_\Delta`$ if

* (U1) $`\theta_1,\ldots,\theta_{d+1}`$ is a homogeneous system of parameters of $`K[\Delta]`$,
* (U2) $`\sum_i\deg\theta_i+\deg h_\Delta-d-1=t`$,
* (U3) $`L\in I_\Delta+(\theta_1,\ldots,\theta_{d+1})`$,
* (U4) $`x_i^a\in I_\Delta+(\theta_1,\ldots,\theta_{d+1})`$ for all $`i`$,
* (U5) $`\dim A(a)_t\le\dim A(a)_{t-1}`$.

Question 7.2 asks whether a contractible or acyclic complex can have such a system. The paper adds that no collapsible example is known.

**Theorem 1.** For every $`d\ge2`$ there is a $`d`$-dimensional ball that is a cone, hence collapsible, and that has an unexpected system of parameters over every field. One can take

1. for $`d=2`$ the cone over a $`2m`$-gon, $`m\ge2`$, with $`a=3`$ and $`t=4`$,
2. for $`d\ge3`$ the join of an edge with the boundary of the $`(d-1)`$-dimensional cross-polytope, with $`a=2`$ and $`t=d`$.

**Theorem 2.** Let $`d\ge6`$, and let $`\Gamma`$ be any $`d`$-dimensional complex that is Cohen–Macaulay and acyclic over $`K`$. Then the barycentric subdivision of $`\Gamma`$ has a 2-unexpected system of parameters of total degree $`d`$. It consists of linear forms. The same is true for $`d=5`$ if every 4-dimensional face of $`\Gamma`$ lies in at most three facets.

**Theorem 3.** An acyclic complex of dimension 0 or 1 has no $`a`$-unexpected system of parameters, for any $`a`$ and any field.

So acyclic complexes with unexpected systems of parameters exist exactly in the dimensions $`d\ge2`$. For $`d\ge6`$ every acyclic Cohen–Macaulay complex is homeomorphic to one that has such a system. By [Corollary 5.9](https://arxiv.org/pdf/2510.10884#page=18) of the paper, a Cohen–Macaulay collapsible complex has, in characteristic zero, no $`a`$-unexpected system of total degree $`t>d(a-1)`$. All systems in Theorem 1 have $`t=d(a-1)`$. So this bound is sharp in every dimension $`d\ge2`$.

If powers of all variables lie in $`I_\Delta+(\theta_1,\ldots,\theta_{d+1})`$, then the quotient has finite length, and so (U1) holds. Therefore we only have to check (U2) to (U5).

## 2. Dimension two

Let $`m\ge2`$ and let $`C`$ be the cycle with vertices $`x_1,\ldots,x_{2m}`$ in this order. Let $`\Delta`$ be the cone over $`C`$ with apex $`v`$. This is a disc. Put
```math
u_1=\sum_{i\text{ odd}}x_i,\qquad u_2=\sum_{i\text{ even}}x_i,\qquad \theta=(L,\,u_1^2,\,u_2^2),\qquad L=v+u_1+u_2 .
```
Two different vertices of the same parity are not adjacent in $`C`$. So in $`K[\Delta]`$ we have $`x_iu_1=x_i^2`$ for odd $`i`$ and $`x_iu_2=x_i^2`$ for even $`i`$. Hence $`x_i^3=x_iu_1^2`$ or $`x_i^3=x_iu_2^2`$, and $`x_i^3`$ is in the ideal. Modulo $`L`$ we have $`v=-(u_1+u_2)`$, and
```math
(u_1+u_2)^3=u_1^2(u_1+3u_2)+u_2^2(3u_1+u_2).
```
So $`v^3`$ is in the ideal as well. This proves (U3) and (U4) for $`a=3`$, and (U1).

Since $`K[\Delta]=K[C][v]`$, the polynomial $`h_\Delta=h_C=1+(2m-2)q+q^2`$ has degree 2. So $`t=(1+2+2)+2-3=4`$. This is (U2).

A monomial of $`K[C]`$ with exponents 1 and 2 is supported on the empty set, on one of $`2m`$ vertices or on one of $`2m`$ edges. So the Hilbert series of $`A(3)`$ is
```math
(1+2m(q+q^2)+2m(q+q^2)^2)(1+q+q^2)=(1+2mq+4mq^2+4mq^3+2mq^4)(1+q+q^2).
```
The coefficients of $`q^3`$ and $`q^4`$ are $`4m+4m+2m=10m`$ and $`2m+4m+4m=10m`$. This is (U5). ∎

For $`m=2`$ the complex is a square with one interior vertex, and the two dimensions are 20.

## 3. Dimension at least three

Let $`d\ge3`$ and $`s=d-1\ge2`$. Let $`\Delta`$ be the join of the edge $`\{v,w\}`$ with the boundary of the $`s`$-dimensional cross-polytope. The vertices of the latter are $`x_i,x_i'`$ for $`1\le i\le s`$, and $`I_\Delta=(x_1x_1',\ldots,x_sx_s')`$. The dimension of $`\Delta`$ is $`1+(s-1)+1=d`$. The join of a vertex with a sphere is a ball, and the join of a vertex with a ball is a ball. So $`\Delta`$ is a ball. Take
```math
\theta=(L,\;x_1+x_1',\;\ldots,\;x_s+x_s',\;v^2),
```
which has $`s+2=d+1`$ elements. In $`K[\Delta]`$ we have $`x_i^2=x_i(x_i+x_i')`$ and $`x_i'^2=x_i'(x_i+x_i')`$. Modulo $`\theta`$ we have $`w=-v`$, so $`w^2=v^2=0`$. This proves (U3) and (U4) for $`a=2`$, and (U1).

$`K[\Delta]`$ is a complete intersection with $`h_\Delta=(1+q)^s`$. So $`t=(1+s+2)+s-(d+1)=s+1=d`$. This is (U2), and $`t\ge\deg h_\Delta`$.

The Hilbert series of $`A(2)`$ is $`(1+q)^2(1+2q)^s`$. The coefficients of $`q^{s+1}`$ and $`q^s`$ are
```math
2\cdot2^s+s2^{s-1}=2^{s-2}(8+2s),\qquad 2^s+2s2^{s-1}+\binom s22^{s-2}=2^{s-2}(4+4s+\frac{s(s-1)}2).
```
The first minus the second is $`2^{s-2}(4-2s-\frac{s(s-1)}2)`$. This is negative for $`s\ge2`$. So (U5) holds with a strict inequality. ∎

Both complexes are cones, and cones are collapsible. They are Cohen–Macaulay over every field, because $`K[\Delta]`$ is a polynomial ring over $`K[C]`$ or a complete intersection. This proves Theorem 1.

## 4. Balanced complexes

Let $`\Delta`$ be *balanced*. So its vertices have colours in $`\{0,\ldots,d\}`$, and the vertices of each face have different colours. Let $`\theta_c`$ be the sum of the vertices of colour $`c`$. The paper shows in [Theorem 4.5](https://arxiv.org/pdf/2510.10884#page=12) that $`\theta_0,\ldots,\theta_d`$ is 2-unexpected if $`\Delta`$ is a sphere. We need the following general form.

**Lemma 4.** Let $`\Delta`$ be balanced and Cohen–Macaulay, and let $`s=\deg h_\Delta`$. If $`f_{s-1}(\Delta)\le f_{s-2}(\Delta)`$, then $`\theta_0,\ldots,\theta_d`$ is a 2-unexpected system of parameters of total degree $`s`$.

*Proof.* We have $`L=\theta_0+\cdots+\theta_d`$. Two different vertices $`x,y`$ of colour $`c`$ are not adjacent, so $`x^2=x\theta_c`$ in $`K[\Delta]`$. This proves (U3), (U4) and (U1). The $`d+1`$ parameters have degree 1, so the total degree is $`t=s`$. The monomials that are not zero in $`A(2)`$ are the products of the vertices of a face. So $`\dim A(2)_j=f_{j-1}(\Delta)`$, and (U5) is the assumption. ∎

## 5. Barycentric subdivisions

Let $`\Gamma`$ be as in Theorem 2, but at first with any $`d\ge2`$. Let $`\Delta`$ be its barycentric subdivision. The vertices of $`\Delta`$ are the nonempty faces of $`\Gamma`$, and its faces are the chains of such faces. We give the vertex $`G`$ the colour $`\dim G`$. Then $`\Delta`$ is balanced. The Cohen–Macaulay property and acyclicity over $`K`$ only depend on the topological space, so $`\Delta`$ has both.

**Lemma 5.** $`\deg h_\Delta=d`$.

*Proof.* The coefficient of $`q^{d+1}`$ in $`h_\Delta`$ is, up to sign, the reduced Euler characteristic of $`\Delta`$. This is 0. So $`\deg h_\Delta\le d`$. Since $`K[\Delta]`$ is Cohen–Macaulay, the coefficient of $`q^d`$ is the dimension of the degree $`d`$ part of $`B=K[\Delta]/(\theta_0,\ldots,\theta_d)`$. We show that this part is not zero.

The colours give a grading of $`K[\Delta]`$ by $`\mathbb Z^{d+1}`$, and $`\theta_c`$ is homogeneous of degree $`e_c`$, the unit vector. Let $`S=\{0,\ldots,d-1\}`$ and consider the degree $`e_S=e_0+\cdots+e_{d-1}`$. The part of $`K[\Delta]`$ of this degree has a basis of all faces with colour set $`S`$. The part of the ideal $`(\theta_0,\ldots,\theta_d)`$ of this degree is spanned by the products $`\theta_cx_\tau`$, where $`c\in S`$ and $`\tau`$ is a face with colour set $`S\setminus\{c\}`$. The product is the sum of all faces with colour set $`S`$ that contain $`\tau`$. If we order the vertices of faces by colour, this is, up to a sign that only depends on $`c`$, the coboundary of $`\tau`$ in the subcomplex $`\Delta_S`$ of all faces with colours in $`S`$. So
```math
B_{e_S}\cong H^{d-1}(\Delta_S;K).
```
$`\Delta_S`$ is the barycentric subdivision of the $`(d-1)`$-skeleton of $`\Gamma`$. So this space has the dimension of the space of $`(d-1)`$-cycles of $`\Gamma`$. The latter contains the boundaries of the $`d`$-chains. As $`\Gamma`$ has no $`d`$-cycles except 0, the boundaries have dimension $`f_d(\Gamma)\gt0`$. ∎

**Lemma 6.** Let $`F=(d+1)!\,f_d(\Gamma)`$, $`P=d!\,f_{d-1}(\Gamma)`$ and $`T=(d-1)!\,f_{d-2}(\Gamma)`$. Then
```math
f_{d-2}(\Delta)-f_{d-1}(\Delta)=(\frac{(d-1)(d-2)}8+\frac{d-1}6-\frac d2)F+\frac{d-3}2\,P+T .
```

*Proof.* Since $`\Gamma`$ is pure, every chain of faces is part of a chain $`G_0\subset G_1\subset\cdots\subset G_d`$ with $`\dim G_i=i`$. The number of these full chains is $`F`$. A face of $`\Delta`$ of dimension $`d-1`$ misses exactly one colour, and a face of dimension $`d-2`$ misses exactly two. We count them by the missing colours.

* *Only $`i`$ is missing, $`i\lt d`$.* There are exactly two choices for $`G_i`$. So there are $`F/2`$ such faces.
* *Only $`d`$ is missing.* There are $`P`$ such faces.
* *The missing colours are $`i\lt j\lt d`$.* If $`j\ge i+2`$, there are $`2\cdot2`$ choices for the two missing faces, and we get $`F/4`$. If $`j=i+1`$, then $`G_{j+1}`$ has three more vertices than $`G_{i-1}`$, where $`G_{-1}`$ is empty. There are $`3\cdot2`$ choices, and we get $`F/6`$.
* *The missing colours are $`i`$ and $`d`$ with $`i\le d-2`$.* There are two choices for $`G_i`$, and we get $`P/2`$.
* *The missing colours are $`d-1`$ and $`d`$.* There are $`T`$ such faces.

Among the pairs $`i\lt j\lt d`$ there are $`d-1`$ with $`j=i+1`$ and $`\binom d2-(d-1)=\frac{(d-1)(d-2)}2`$ others. So
```math
f_{d-1}(\Delta)=\frac d2F+P,\qquad f_{d-2}(\Delta)=\frac{(d-1)(d-2)}8F+\frac{d-1}6F+\frac{d-1}2P+T .
```
The difference is the claim. ∎

*Proof of Theorem 2.* By Lemmas 4 and 5 it is enough to show $`f_{d-1}(\Delta)\le f_{d-2}(\Delta)`$. Let $`g(d)`$ be the factor of $`F`$ in Lemma 6. Then $`g(6)=\frac13`$ and $`g(d+1)-g(d)=\frac{d-1}4-\frac13\gt0`$ for $`d\ge3`$. So for $`d\ge6`$ all three terms in Lemma 6 are positive.

For $`d=5`$ the difference is $`-\frac13F+P+T`$. Suppose that every 4-dimensional face of $`\Gamma`$ lies in at most three facets. Each facet has six such faces, so $`6f_5(\Gamma)\le3f_4(\Gamma)`$. Then $`P=5!\,f_4(\Gamma)\ge2\cdot5!\,f_5(\Gamma)=\frac13F`$, and the difference is positive. ∎

The condition for $`d=5`$ holds for all triangulated balls. As in Theorem 1, the total degree is $`d(a-1)`$.

## 6. Dimensions zero and one

The following is [Proposition 3.3](https://arxiv.org/pdf/2510.10884#page=9) of the paper. We include a short proof.

**Lemma 7.** If $`\Delta`$ has an $`a`$-unexpected system of parameters of total degree $`t`$, then $`\times L:A(a)_{t-1}\to A(a)_t`$ is not surjective.

*Proof.* Let $`Q=R/(I_\Delta+(\theta_1,\ldots,\theta_{d+1}))`$. As $`K[\Delta]`$ is Cohen–Macaulay, $`Q`$ has the Hilbert series $`h_\Delta(q)\prod_i(1+q+\cdots+q^{\deg\theta_i-1})`$. By (U2) this polynomial has degree $`t`$, so $`Q_t\ne0`$. By (U4) $`Q`$ is a quotient of $`A(a)`$, and by (U3) $`L`$ is zero in $`Q`$. If $`A(a)_t=L\cdot A(a)_{t-1}`$, then $`Q_t=0`$, a contradiction. ∎

*Proof of Theorem 3.* An acyclic complex of dimension 0 is a point, and one of dimension 1 is a tree with $`n\ge2`$ vertices. Suppose that there is an $`a`$-unexpected system of total degree $`t`$. By Lemma 7 $`A(a)_t\ne0`$. We write $`H(j)=\dim A(a)_j`$.

*A point.* Then $`A(a)=K[x]/(x^a)`$ and $`L=x`$. All maps $`\times L`$ into degrees $`t\ge1`$ are surjective. So $`t=0`$, and (U5) says $`1\le0`$. This is a contradiction.

*A tree.* If $`t\ge1`$ then $`a\ge2`$, since $`A(1)=K`$. A monomial that is not zero in $`A(a)`$ is supported on a vertex or on one of the $`n-1`$ edges. So $`H(0)=1`$ and
```math
H(j)=n+(n-1)(j-1)\qquad(1\le j\le a-1).
```
With $`n\ge2`$ we get $`H(-1)\lt H(0)\lt H(1)\lt\cdots\lt H(a-1)`$. Hence (U5) fails for $`t\le a-1`$.

We show that $`\times L:A(a)_{a-1}\to A(a)_a`$ is surjective for $`a\ge2`$. Then $`A(a)_t=L\cdot A(a)_{t-1}`$ for all $`t\ge a`$, because $`A(a)_t`$ is the product of $`A(a)_{t-a}`$ and $`A(a)_a`$. This contradicts Lemma 7 for $`t\ge a`$.

We use induction on $`n`$, also for $`n=1`$. For $`n=1`$ we have $`A(a)_a=0`$. Let $`n\ge2`$, let $`x`$ be a leaf and $`y`$ its neighbour. Let $`M`$ be the image of $`\times L`$ in $`A(a)_a`$. Since $`x`$ is only adjacent to $`y`$ and $`x^a=0`$, we have
```math
L\,x^{a-1}=x^{a-1}y,\qquad L\,x^iy^{a-1-i}=x^{i+1}y^{a-1-i}+x^iy^{a-i}\quad(1\le i\le a-2).
```
So $`x^{a-1}y\in M`$, and then $`x^iy^{a-i}\in M`$ for $`i=a-2,a-3,\ldots,1`$. Hence $`M`$ contains all monomials of degree $`a`$ that are divisible by $`x`$. Let $`\mu`$ be a monomial of degree $`a`$ without $`x`$. By induction for the tree without $`x`$ there is a form $`g`$ of degree $`a-1`$ in the other variables with $`(L-x)g=\mu`$ in the algebra of this smaller tree. This equation also holds in $`A(a)`$, because the smaller algebra is a subalgebra. So $`Lg=\mu+xg`$, and $`xg\in M`$. Hence $`\mu\in M`$. ∎

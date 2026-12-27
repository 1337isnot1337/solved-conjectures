# A polynomial J-set split into two J-sets that both fail the polynomial condition

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** There is a $`J_p`$-set $`A`$ in the positive integers and a two-coloring of $`A`$ for which both color classes are J-sets but neither is a $`J_p`$-set. In fact one fixed sequence and three fixed polynomials witness the failure in both classes.

This gives a negative answer to [Goswami, Luperi Baglini and Patra, Question 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10). It also answers the partition regularity part of [Zhang, Question 5.10](https://arxiv.org/pdf/2501.11334#page=16). The question concerns colorings of members of the family. Every finite coloring of the whole of $`\mathbb N`$ still has a $`J_p`$ cell by [the positive density result](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=5).

## 1. The coloring problem

Write $`\mathbb N=\{1,2,\ldots\}`$. In [Definition 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=4), $`A`$ is a $`J_p`$-set if for every finite nonempty family of sequences $`f_i:\mathbb N\to\mathbb N`$ and every finite nonempty family of univariate polynomials $`p`$ with zero constant term and nonnegative integer coefficients, there are $`a\in\mathbb N`$ and a nonempty finite $`H\subset\mathbb N`$ such that
```math
 a+p\left(\sum_{h\in H} f_i(h)\right)\in A
 \qquad\text{for every }p,i.
\tag{1}
```
We will even allow all integer coefficients and the zero polynomial in (1), covering Zhang's convention as well.

Let $`M_j=2^{(j+1)!}`$ for $`j\ge1`$ and let $`E`$ be their set of nonempty finite subsums with no index repeated. Call a finite subset of $`\mathbb Z`$ good if it admits a two-coloring without any monochromatic triple
```math
 b,\qquad b+t,\qquad b+t^2,\qquad t\in E.
\tag{2}
```
This property is invariant under translation. If we can put all good patterns into $`A`$ and retain a coloring without (2), neither cell satisfies (1): take $`f(j)=M_j`$ and the three polynomials $`X,2X,X+X^2`$, so $`b=a+t`$. None of these polynomials is zero.

The key is that for every test (1), some $`H`$ already gives a good pattern before translation.

## 2. Two facts about polynomials

**Lemma 1.** If distinct polynomials $`q,r\in\mathbb Q[X]`$ vanish at zero, there cannot be arbitrarily large positive integers $`n`$ with both $`q(n),r(n)\in E`$.

*Proof.* For $`s\in E`$ whose largest summand is $`M_j`$ we have
```math
 M_j\le s\le M_j+(j-1)M_{j-1}
```
when $`j\ge2`$. For every fixed $`\delta>0`$, $`jM_{j-1}=o(M_j^\delta)`$, and $`M_{j+1}`$ eventually exceeds any fixed power of $`M_j`$.

Along a sequence of such $`n`$, the two values grow like positive constants times positive powers of $`n`$. They must eventually have the same largest summand, since each value is bounded by a fixed power of the other. Their difference is then $`o(n)`$ by the first estimate, using $`\delta`$ less than the reciprocal of the larger degree. A nonzero polynomial difference vanishing at zero cannot have this growth. $`\square`$

**Lemma 2.** Let $`v_1,v_2,\ldots`$ lie in a finite-dimensional vector space over a field of characteristic zero. Delete an initial segment so that every remaining tail spans the same subspace $`V`$. Any polynomial vanishing at every nonempty finite sum of distinct terms of the remaining sequence, with distinctness referring to indices, vanishes identically on $`V`$.

*Proof.* The tail spans stabilize because they are nested. Suppose there is a nonzero polynomial on $`V`$ vanishing on all nonempty finite sums from some tail of the stabilized sequence. Choose one, $`P`$, of least degree among all such tails. For each $`v_j`$ in its tail, the polynomial $`P(X+v_j)-P(X)`$ has lower degree and vanishes on all such sums from the tail after $`j`$. It is therefore identically zero. Invariance under translation by $`v_j`$ gives invariance under every scalar multiple, since a univariate polynomial constant on the nonnegative integers is constant. These vectors span $`V`$, forcing $`P`$ to be constant and hence zero. $`\square`$

## 3. A constraint on three polynomial values

On a rational vector space $`V`$ consider polynomials of the form $`p(L)`$ with $`L`$ linear and $`p(0)=0`$. For a nonzero such polynomial the direction of $`L`$, meaning its line in the dual space, is unique. Indeed, its top homogeneous part is a nonzero multiple of a power of $`L`$.

**Lemma 3.** Suppose $`U,B,C`$ have this form, $`B-U\ne0`$ and
```math
 C=U+(B-U)^2.
\tag{3}
```
All the nonzero members of the triple have the same direction.

*Proof.* If $`U`$ or $`B`$ is zero, or their directions agree, the conclusion follows immediately from (3). Otherwise write $`U=p(x)`$ and $`B=q(y)`$ for independent linear coordinates $`x,y`$, with $`p,q`$ nonconstant. The right side of (3) contains a nonzero mixed term from $`-2p(x)q(y)`$. It cannot depend on just $`x`$ or just $`y`$, and any single linear form representing it must be in their span.

If the degrees differ, the top homogeneous part is a power of just one coordinate, a contradiction. If both degrees are $`d\ge2`$, the top part has nonzero coefficients of $`x^{2d}`$ and $`y^{2d}`$ but zero coefficient of $`x^{2d-1}y`$. It is not a power of a single linear form. Finally if both degrees are one, the quadratic part forces the direction of $`B-U`$, while the linear part $`U`$ is independent of it. $`\square`$

## 4. Finding a good pattern

For data as in (1) label each value by its pair $`(p,i)`$. Write $`v_h=(f_i(h))_i`$. Suppose that every nonempty finite $`H`$ gives a bad pattern
```math
 \left\{p\left(\sum_{h\in H}f_i(h)\right):p,i\right\}.
```
Color $`H`$ by the equality relation among its labels' values and the list of all ordered triples of labels whose values satisfy (2) in that order. There are finitely many colors. By the [finite unions theorem](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1), there are infinitely many pairwise disjoint nonempty finite blocks with all their nonempty finite unions of a single color.

Replace $`v_h`$ by the corresponding block sums and discard an initial segment as in Lemma 2, over $`\mathbb Q`$. On $`V`$, a label gives a polynomial $`p(L_i)`$ for the $`i`$th coordinate functional $`L_i`$. Two labels agree in the common equality relation exactly when these polynomials coincide, by Lemma 2. Regard equal labels as one vertex. For each ordered triple in the common list, its three polynomials $`U,B,C`$ satisfy (3) identically by Lemma 2, and $`B-U`$ is nonzero since it always takes a value in $`E`$ on the block sums. By Lemma 3 the triple belongs to a single direction, allowing the zero vertex to be shared.

Fix one direction that occurs in a triple, and choose an original coordinate $`L_i`$ spanning it. On that direction write every vertex as a polynomial in $`L_i`$, using the zero polynomial for the common zero vertex if present. Each triple in the direction has a step $`B-U=q(L_i)`$, with $`q(0)=0`$. All these steps are given by the same polynomial $`q`$. Indeed, on sums of successively more blocks, the coordinate $`L_i`$ takes positive integer values tending to infinity, and all those steps lie in $`E`$. Apply Lemma 1.

Join the first two vertices of each triple in the direction. These edges all have the form $`\{P,P+q\}`$ in $`\mathbb Q[X]`$. Each coset of $`\mathbb Zq`$ is a doubly infinite path under such adjacencies, so we can two-color the vertices to separate the endpoints of every edge. If zero is present, give it the same color in every direction by flipping colors as necessary. Nonzero vertices belong to just one direction. Arbitrarily color any remaining vertices.

This colors the common list without a monochromatic triple. Taking even a single retained block thus gives a good pattern, a contradiction.

## 5. Putting the patterns together

Enumerate the nonempty finite good patterns normalized to minimum zero, with each repeated infinitely often. Place translated copies one at a time, in increasing disjoint intervals in $`\mathbb N`$. At each step ensure that every difference from an old point to a new point avoids
```math
 E\cup\{t^2:t\in E\}.
```
This is possible since its complement contains arbitrarily long intervals arbitrarily far out. Indeed for all sufficiently large $`j`$, sums with maximum index at most $`j`$ are at most $`2M_j`$, while every other sum is at least $`M_{j+1}`$. The gap between $`4M_j^2`$ and $`M_{j+1}`$ suffices. Choose a translate so that the interval from the smallest new point minus the largest old one to the largest new point minus the smallest old one lies in such a gap.

Let $`A`$ be the union. Color each copy by a witnessing good coloring. A triple (2) cannot cross copies, since then its first and last points would have forbidden difference $`t^2`$. Thus this is the required coloring. For each test (1), Section 4 provides $`H`$ with good values. A sufficiently late copy of the normalized pattern realizes those values with a positive common shift $`a`$, proving (1). Finally, for tests (1) using just $`p(X)=X`$, there is an $`H`$ with no triple (2) at all. Otherwise the same finite unions argument would give a fixed triple of linear forms satisfying (3) with $`B-U\ne0`$, impossible by degree. For every normalized pattern without any triple (2), color its successive copies alternately all red and all blue. The preceding proof still applies, and now each color class satisfies every linear test, exactly the J-set condition. $`\square`$

# Failure of the infinite splitting properties for polynomial J-sets

OpenAI Codex and Cinna Davis, 27 December 2026

[Zhang's Question 5.10](https://arxiv.org/pdf/2501.11334#page=16) asks about partitions and almost disjoint families of $`J_p`$-sets. We give a counterexample to both assertions in the uncountable setting of the paper. In contrast we prove both assertions in the positive integers.

## 1. A counterexample on a polynomial ring

Use the setting of [page 11](https://arxiv.org/pdf/2501.11334#page=11) and [Definition 4.4](https://arxiv.org/pdf/2501.11334#page=12). The commutative cancellative semigroup $`S`$ does not contain zero and $`D=S-S`$ is an integral domain. In the $`J_p`$ tests the sequences $`f_i:\mathbb N\to S`$ and the univariate polynomials $`P\in D[X]`$ with $`P(0)=0`$ range over arbitrary nonempty finite families. We require a common $`a\in S`$ and a finite nonempty $`H\subset\mathbb N`$ for which all $`a+P(\sum_{h\in H} f_i(h))`$ belong to the set. We use the three elementary lemmas from the companion proof, *A polynomial J-set split into two J-sets that both fail the polynomial condition*.

**Theorem.** There is such an $`S`$ of size $`\kappa=\aleph_2`$ and a $`J_p`$-set $`A\subseteq S`$ of size $`\kappa`$ with the following properties.

* There is no uncountable family of pairwise disjoint $`J_p`$-subsets of $`A`$.
* There is no uncountable family of $`J_p`$-subsets of $`A`$ with pairwise intersections of cardinality less than $`\kappa`$.

In particular the second assertion of the proposed transfer fails already for $`\lambda=\kappa`$, since $`\kappa`$ itself splits into $`\kappa`$ disjoint sets of size $`\kappa`$.

Take
```math
 D=\mathbb Z[X_\xi:\xi<\kappa],\quad \pi:D\to\mathbb Z,\quad
 \pi(X_\xi)=0,\qquad S=\{s\in D:\pi(s)>0\}.
```
Every polynomial is the difference of two such elements by adding a large positive integer. For $`s\in D`$, call $`s-\pi(s)`$ its nonconstant part. Its **type** will mean its nonconstant part with the finitely many variables appearing in that part replaced, in their ordinal order, by $`X_1,\ldots,X_l`$. There are only countably many types. Type zero is reserved for the integers.

Split the numbers $`M_j=2^{(j+1)!}`$ from the coloring proof into the even-indexed and odd-indexed subsequences. Denote their respective nonempty finite-sums sets by $`E_0,E_1`$. Put $`G(t)=\{t,2t,t+t^2,t+t^3\}`$. Call a pattern in $`\mathbb Z`$ forbidden if it has the form
```math
 b+ \big(G(t)\cup G(u)\big),\qquad
 b\in\mathbb Z,\quad t\in E_0,\quad u\in E_1.
\tag{1}
```
For each nonzero type $`\rho`$ we will use a set $`B_\rho\subseteq\mathbb N`$ which contains no pattern (1). Choose these sets to allow simultaneous translations as follows. For any finitely many distinct nonzero types $`\rho`$ and any prescribed nonempty finite sets $`F_\rho\subseteq\mathbb Z`$ containing no pattern (1), arbitrarily large positive integers $`a`$ satisfy $`a+F_\rho\subseteq B_\rho`$ for all these types.

To do so, enumerate these countably many requests with infinite repetition. At each step adjoin the requested sets to the corresponding types using one sufficiently large common shift. Require all positive differences from old points to new points to avoid all positive pairwise distances in (1). This is possible because those distances have arbitrarily long gaps. In detail, if the largest index used in $`t,u`$ is at most $`j`$, all distances are at most $`2(2M_j)^3`$ for large $`j`$. If a distance involves only one of the two parameters, its size is at least that parameter whenever it is nonzero. For a distance involving both, the two largest indices of the parameters are distinct by parity. If their maximum is $`l>j`$, the larger parameter is at least $`M_l`$ and every expression from the smaller one is at most $`2(2M_{l-1})^3\lt M_l/2`$ for large $`j`$. Thus all distances exceeding $`2(2M_j)^3`$ are at least $`M_{j+1}/2`$. No forbidden pattern is created across steps.

Now define
```math
 A=\mathbb N\ \cup\
 \{s\in S:\text{the type }\rho\text{ of }s\text{ is nonzero and }\pi(s)\in B_\rho\}.
\tag{2}
```
It has size $`\kappa`$, since one may take the same allowed positive constant term for every $`X_\xi`$.

Assume for the moment that $`A`$ is a $`J_p`$-set. Each $`J_p`$-subset $`C\subseteq A`$ must meet every countable set
```math
 D_\xi=\{a+tX_\xi:a\in\mathbb N,\ t\in E_0\}.
```
Indeed, use the two sequences $`M_{2h},M_{2h-1}`$, and the polynomials $`X,2X,X+X^2,X+X^3,X_\xi X`$ in the test for $`C`$. Its shift must be an integer, since otherwise the first four polynomials on both sequences give elements of the same nonzero type whose constant terms form (1). The fifth polynomial gives a member of $`D_\xi`$.

The sets $`D_\xi`$ are pairwise disjoint. Meeting just $`D_0`$ rules out uncountably many disjoint sets. From $`\aleph_1`$ many $`J_p`$-subsets, for each $`\xi`$ select two sharing a point in $`D_\xi`$. There are only $`\aleph_1`$ possible pairs. Some pair must be selected for $`\aleph_2`$ many indices, since a union of $`\aleph_1`$ sets of size at most $`\aleph_1`$ still has size at most $`\aleph_1`$. This proves the second assertion.

It remains to prove that $`A`$ passes every $`J_p`$ test. This is the main point of the proof.

## 2. The constant terms of a putative obstruction

For a fixed test, call its values before translating **labels**, indexed by pairs $`(P,i)`$ of a polynomial and an input sequence. For $`H`$ a nonempty finite index set, the value of that label is $`P(Y_i(H))`$ with $`Y_i(H)=\sum_{h\in H}f_i(h)`$.

If for some $`H`$ the constant terms at each nonzero type contain no pattern (1), the simultaneous translation property puts all the values into $`A`$ with one positive integer shift. Take the shift large enough for the type-zero values as well. Suppose therefore that for every $`H`$, eight labels of the same nonzero type witness a pattern (1) in their constant terms. Choose an ordered list of eight such labels for each $`H`$ and color by the list. By the finite unions theorem pass to disjoint finite blocks on all of whose finite unions the list is fixed. Replace each input sequence by its block sums. The common nonzero type may still depend on $`H`$.

Project onto constant terms. The resulting values are $`\bar P(y_i(H))`$ where $`\bar P`$ is obtained by applying $`\pi`$ to each coefficient of $`P`$, and $`y_i(H)=\pi(Y_i(H))`$ is a sum of positive integers. As in Lemma 2 of the coloring proof, work on the stable rational span of the projected input vectors. All polynomial equalities among the labels holding on every nonempty sum now hold identically.

Write $`U,V,W,Z`$ for the four projected labels in the order $`b+t, b+2t,b+t+t^2,b+t+t^3`$. Thus the step $`t=V-U`$ is a polynomial, $`W=U+(V-U)^2`$ and $`Z=U+(V-U)^3`$. Lemma 3 of the coloring proof puts all four on one linear direction, apart from any zero polynomials. The same holds for the other four with step $`u`$.

The two directions are independent. Otherwise $`t,u`$ are polynomials vanishing at zero in the same positive integer coordinate, which takes arbitrarily large values on block sums. By Lemma 1 of the coloring proof these polynomials would have to agree, impossible since $`E_0,E_1`$ are disjoint. Hence the common base $`b=2U-V`$ equals zero identically, since it belongs to both directions and vanishes at the origin.

Take the two labels for $`t+t^3`$ and $`u+u^3`$ and denote their original forms by $`P(Y)`$ and $`Q(Z')`$, respectively. Their projections $`\bar P(y)`$ and $`\bar Q(z)`$ have degrees at least three, with $`y=\pi(Y)`$ and $`z=\pi(Z')`$ independent on the stable span. This conclusion continues to hold after passing to any new infinite block sequence, by the same argument. Moreover
```math
 c_H=\bar P(y(H))-\bar Q(z(H))=t+t^3-u-u^3
\tag{3}
```
tends to infinity in absolute value uniformly as $`|H|\to\infty`$. Both $`y(H),z(H)`$ are at least $`|H|`$, and the two parameters have distinct largest summand indices as in Section 1.

## 3. Comparing two nonconstant parts up to renaming

The two full values $`P(Y(H))`$ and $`Q(Z'(H))`$ at the end of Section 2 have equal nonzero types for each $`H`$. We need to control how the matching of their variables varies with $`H`$.

**Lemma.** Let $`P,Q`$ be fixed univariate polynomials of degrees $`p,q\ge2`$ over $`D`$. If $`P(Y)`$ and $`Q(Z')`$ have the same type, and the absolute difference of their constant terms is sufficiently large in terms of $`P,Q`$, the number of variables in $`Y`$ and in $`Z'`$ is bounded by the total number of variables occurring in the coefficients of $`P,Q`$.

*Proof.* Rename variables separately on each side to match the two nonconstant parts. Extend the bijection of their supports on each side by naming any other variables there injectively with fresh names. We have an identity
```math
 P(Y)-Q(Z')=c\in\mathbb Z
\tag{4}
```
in the common polynomial ring, writing the renamed expressions without new notation. Up to a simultaneous renaming there are finitely many ways the two finite sets of coefficient variables can be identified. Fix one such choice, and let $`K`$ be the fraction field of the ring generated by those coefficient variables over $`\mathbb Z`$.

Suppose an additional variable occurs in either input. View (4) as a polynomial identity in that variable over the field obtained by adjoining all the other variables to $`K`$. The inputs are then both nonconstant. The common degree $`d=p\deg Y=q\deg Z'`$ is positive. The derivative of $`P(Y)`$ equals that of $`Q(Z')`$ and has degree $`d-1`$. It is divisible by both $`P'(Y)`$ and $`Q'(Z')`$. Their degrees have sum
```math
 d(1-1/p)+d(1-1/q)\ge d,
```
so they have a common root in an algebraic closure. At that root, (4) shows $`c=P(v)-Q(w)`$ for critical points $`v,w`$ of $`P,Q`$. These critical values give only finitely many possibilities in an algebraic closure of $`K`$, independent of the inputs and all extra variables. In particular only finitely many integers can occur. Taking the union over the finite identifications proves the lemma. $`\square`$

Return to (3). By passing to blocks of sufficiently many terms, the lemma bounds the variable support of each input $`Y(H),Z'(H)`$ by a fixed $`m`$ for every nonempty finite $`H`$. Therefore only finitely many variables occur in the entire two input sequences. Indeed, on any finite set of indices, include each index independently with probability $`1/2`$. A variable occurring in any summand survives in the sum with probability at least $`1/2`$, by toggling one summand involving it. The expected support size is at most $`m`$, counting the empty sum as zero. So the union of supports has size at most $`2m`$ for each sequence, uniformly on all finite sets of indices.

Include the coefficient variables in these finite lists. There are now just finitely many possible identifications up to joint renaming, so another application of the finite unions theorem allows us to use two fixed renamings giving (4) on every nonempty finite sum. Renaming commutes with addition and with taking constant terms.

## 4. The two directions force the common part to vanish

Work over the fraction field of the resulting polynomial ring. On the stabilized span of the vectors of the four input coordinates $`Y,Z',y,z`$, augmented if necessary by all projected inputs, Lemma 2 of the coloring proof gives the identity
```math
 P(Y)-Q(Z')=\bar P(y)-\bar Q(z).
\tag{5}
```
All inputs here are linear forms on this finite-dimensional space, including $`y,z`$ as separate coordinates. The forms $`y,z`$ remain independent, since the argument in Section 2 applies to the retained block sequence and dependence of rational rows is unchanged by extending scalars.

The spans of $`Y,Z'`$ and $`y,z`$ in the dual space agree. Indeed, differentiating along any vector killed by both $`Y,Z'`$ shows the vector is killed by both $`y,z`$, since $`\bar P'(y),\bar Q'(z)`$ are independent nonconstant polynomials. This gives inclusion of the two-dimensional span of $`y,z`$ in the span of $`Y,Z'`$ and hence equality. Write
```math
 Y=\alpha y+\beta z,\qquad Z'=\gamma y+\delta z.
```
Taking the mixed derivative in (5) gives
```math
 \alpha\beta P''(Y)=\gamma\delta Q''(Z').
```
The two second derivatives are nonconstant and in independent coordinates, since the degrees are at least three. Thus $`\alpha\beta=\gamma\delta=0`$. The invertible change of variables is diagonal or antidiagonal.

The antidiagonal case would give $`Y=\beta z`$. Evaluating on one actual block, $`z`$ is a positive integer, so $`\beta`$ is a polynomial in the ring variables with rational coefficients. Taking constant terms on every block gives $`y=\pi(\beta)z`$, impossible. In the diagonal case $`P(Y)-\bar P(y)`$ depends just on $`y`$ and equals $`Q(Z')-\bar Q(z)`$, depending just on $`z`$. Both vanish at zero and must be identically zero. This contradicts the common nonzero type, completing the proof of the theorem. $`\square`$

## 5. The countable case

**Theorem.** In every countably infinite $`S`$ in Zhang's setting, every $`J_p`$-set splits into countably many disjoint $`J_p`$-sets and contains $`2^{\aleph_0}`$ pairwise almost disjoint $`J_p`$-sets. This also holds under the nonnegative-coefficient convention over $`\mathbb N`$.

Fix a $`J_p`$-set $`A`$ and fix one test. For a nonempty finite $`H`$ let $`F_H`$ be the finite set of unshifted values of this test and $`T_H=\{a\in S:a+F_H\subseteq A\}`$. We claim that some $`T_H`$ is infinite.

If $`A`$ is syndetic, choose a finite $`D_0\subseteq S`$ such that each $`x\in S`$ satisfies $`x+d\in A`$ for some $`d\in D_0`$. Every $`|D_0|`$-coloring of $`S`$ contains a monochromatic translate $`a+F_H`$ for some $`a\in S,H`$, by [Zhang, Theorem 4.3](https://arxiv.org/pdf/2501.11334#page=12) and the existence of a piecewise syndetic cell in every finite partition. By compactness, a finite list of pairs $`(a,H)`$ suffices for all colorings. For any $`s\in S`$, color $`x`$ by a choice of $`d\in D_0`$ such that $`s+x+d\in A`$. A fixed pair $`(a,H)`$ and color $`d`$ work for infinitely many $`s`$, and $`s+a+d`$ are distinct by cancellation. This proves the claim.

If $`A`$ is not syndetic and every $`T_H`$ were finite, construct an extra input $`g:\mathbb N\to S`$ inductively. At step $`n`$, for every $`H`$ with $`\max H=n`$ and every $`a\in T_H`$, require
```math
 a+\sum_{h\in H}g(h)\notin A.
```
Each condition excludes a translate-preimage of $`A`$ for the new $`g(n)`$, with translating element $`a`$ plus earlier terms if any. There are only finitely many conditions, and failure of syndeticity permits the choice. Adding $`g`$ to the inputs and the identity polynomial to the test now contradicts the $`J_p`$ property. This proves the claim also in this case.

There are just countably many finite $`F\subseteq S-S`$ with infinitely many translates into $`A`$ by elements of $`S`$. List all nonempty such sets, with repetitions, as $`F_i`$, $`i\in\mathbb N`$. Choose a translate inside $`A`$ for every pair $`(i,j)\in\mathbb N^2`$ of the set $`F_i`$, making all these translates disjoint by simple recursion. Only finitely many shifts can hit the earlier finite union at any step. Each column $`j`$ now gives a $`J_p`$-subset by the claim. Add the rest of $`A`$ to the first column to obtain a partition.

For each infinite binary sequence take, for every $`i`$, the translate with second index coding the first $`i`$ bits of that sequence, using a fixed injection of finite binary strings into $`\mathbb N`$. Distinct sequences give sets with finite intersection. Each union still contains a translate of every $`F_i`$, so is a $`J_p`$-set. $`\square`$

# Why no earlier socle degree fails

OpenAI Codex and Cinna Davis, 27 December 2026.

**Theorem.** Over a field of characteristic zero, [Zanello’s Interval Conjecture 1.1(i)](https://arxiv.org/pdf/0705.0806#page=3) holds in socle degree three. In a level vector $`(1,r,a,t)`$ any one of $`r,a,t`$ may be varied between two attainable values while the other two are held fixed.

Together with the quartic counterexample, this identifies the first socle degree of failure. In degree one every positive type is possible. In degree two one can take any number from one to $`\binom{r+1}{2}`$ of independent quadrics, starting with a nonsingular quadric. These are exactly the positive possibilities.

[Zanello’s Theorems 3.5 and 3.7](https://arxiv.org/pdf/0705.0806#page=11) treat the middle entry under additional hypotheses. We first remove those hypotheses. Varying $`t`$ requires a further argument because deleting a generator can lose variables and independent quadrics at the same time.

## 1. Cubics and their derivatives

Write $`V`$ for an $`r`$-dimensional vector space and $`W`$ for a $`t`$-dimensional subspace of cubic polynomials on it. Let
```math
 A=D_V W=\mathop{\mathrm{span}}\{D_v F:v\in V,\ F\in W\}
```
be its first derivatives. Here we use ordinary homogeneous polynomials and directional differentiation. In characteristic zero, polarization identifies this description with symmetric trilinear forms up to invertible scalar factors in each degree. As in the quartic proof, the level vector is $`(1,r,a,t)`$ precisely when $`A`$ has dimension $`a`$ and the common radical $`\{v:D_v W=0\}`$ is zero. The cubic space and its quadratic derivatives have the same common radical, by commuting derivatives. The **support dimension** of a family is the codimension of its common radical.

Use the numbers
```math
 N(k)=\binom{k+1}{2},\qquad
 d(p)=\min\{k\ge0:N(k)\ge p\}.
```
For $`p\ge1`$ write $`k=d(p)`$ and $`p=\binom{k}{2}+u`$, where $`1\le u\le k`$. Set
```math
 P(0)=0,\qquad P(p)=\binom{k+1}{3}+\binom{u+1}{2}.
```
By [Macaulay’s growth theorem](https://arxiv.org/pdf/math/0411228#page=4), at most $`P(p)`$ distinct cubic monomials can have all their quadratic divisors in a set of $`p`$ quadratic monomials. Apply the theorem to the quotient by the missing quadratics. Equality holds for the first $`p`$ quadratics in the order
```math
 y_1^2,\quad y_1y_2,y_2^2,\quad y_1y_3,y_2y_3,y_3^2,\quad\ldots
```
These consist of all quadratics on $`k-1`$ variables and $`y_i y_k`$ for $`1\le i\le u`$. The admissible cubics consist of all cubics on the first $`k-1`$ variables and $`y_k`$ times the quadratics on the first $`u`$. In particular $`P`$ is nondecreasing.

## 2. Raising the middle entry

**Lemma 1.** If $`(1,r,a,t)`$ occurs and $`a\lt\min\{rt,N(r)\}`$, then $`(1,r,a+1,t)`$ occurs.

Choose a basis $`F_1,\ldots,F_t`$ of $`W`$. Since $`a\lt rt`$, there is a relation $`\sum_i D_{v_i}F_i=0`$ with $`v_j\ne0`$ for some $`j`$. Choose a linear form $`L`$ with $`L(v_j)\ne0`$ and $`L^2\notin A`$. Both are nonempty open conditions, the second because squares span all quadrics and $`a\lt N(r)`$. They can be met simultaneously over our infinite field.

Replace $`F_j`$ by $`F_j+L^3`$. The new derivative span lies in $`A+K L^2`$, where $`K`$ is the ground field. The same linear combination of the new derivatives gives $`3L(v_j)L^2`$, so the derivative span equals this sum. Independence is preserved, since $`L^3\in W`$ would give $`L^2\in A`$. The new quadrics contain all the old ones, so the common radical stays zero. This proves the lemma and the interval property for $`a`$.

## 3. Decreasing the number of variables

**Lemma 2.** Suppose $`(1,r,a,t)`$ occurs, $`r\ge2`$, $`a\le N(r-1)`$ and $`a\le t(r-1)`$. Then $`(1,r-1,a,t)`$ occurs.

First suppose some hyperplane $`H=\ker L`$ admits injective restriction of $`A`$ to quadrics on $`H`$. Then restriction to $`H`$ is also injective on $`W`$. Indeed, if $`F`$ restricts to zero, every $`D_vF`$ for $`v\in H`$ restricts to zero and thus vanishes identically. Hence $`F`$ is a multiple of $`L^3`$, and a nonzero such multiple would give $`L^2\in A`$, impossible. Also, a direction $`v\in H`$ killing all restricted cubics would kill all the original cubics by the same injectivity. The new vector therefore has $`r-1`$ variables, type $`t`$ and middle dimension at most $`a`$. Apply Lemma 1 to restore $`a`$.

We now prove that if no such hyperplane exists, then
```math
 a\ge r,\qquad t\le a+P(a-r).
 \tag{1}
```
For each general linear form $`L`$, some nonzero product $`LM(L)`$ belongs to $`A`$ since a quadric vanishing on $`\ker L`$ is divisible by $`L`$. We can take $`M(L)`$ to be rational in the coefficients of $`L`$ on a nonempty open set. Indeed the condition $`LM\in A`$ is a homogeneous linear system for $`M`$, and one can solve it on a chart of maximal rank with one free entry equal to one.

If $`M(L)`$ is proportional to $`L`$ generically, $`A`$ contains all squares by density and would have dimension $`N(r)`$, contrary to the bound in the lemma. Choose a regular point of this rational choice where the forms are independent and choose coordinates so that at the point $`L=y_r`$, $`M(L)=y_1`$. Differentiate the identity $`LM(L)\in A`$ in the directions $`y_i`$ for $`i\lt r`$. It gives quadrics in $`A`$ of the form
```math
 y_1 y_i+y_r M_i,\qquad 1\le i\lt r,
```
for some linear forms $`M_i`$. Also $`y_1y_r\in A`$.

Use graded reverse lexicographic order $`y_1\gt\cdots\gt y_r`$, so in degree two every monomial avoiding $`y_r`$ precedes those containing it. The set of leading monomials of $`A`$ therefore contains all $`r`$ monomials $`y_1y_i`$. Row reduction gives exactly $`a`$ distinct leading monomials in total. Every quadratic divisor of a leading monomial of $`W`$ is a leading monomial of $`A`$, by differentiating in the omitted variable. This uses characteristic zero and preservation of the monomial order upon cancelling a common factor. At most $`a`$ leading cubics contain $`y_1`$, by removing one $`y_1`$, and at most $`P(a-r)`$ avoid $`y_1`$. This proves (1).

If $`t\lt r-1`$, split the cubes of $`r-1`$ coordinate variables into $`t`$ nonempty groups and sum within each group. These forms have full support and derivative dimension $`r-1\le a`$. If $`t\ge r-1`$, on $`r-1`$ variables take all quadrics $`y_1 y_i`$ and the first $`a-r+1`$ quadrics in the order of Section 1 on the remaining $`r-2`$ variables. There is room by the hypothesis $`a\le N(r-1)`$. Exactly $`a+P(a-r+1)`$ cubics have all quadratic divisors in this set. Those containing $`y_1`$ are precisely $`y_1`$ times the $`a`$ quadrics. By (1) we may take $`t`$ of the allowed cubics, including $`y_1^2 y_i`$ for every $`i`$, giving full support. In either construction Lemma 1 raises the derivative dimension to $`a`$.

This proves Lemma 2. If a lower endpoint in $`r`$ exists, both numerical bounds of the lemma hold at every step down to it. We also record that when $`a\lt r`$ there is always an injective hyperplane as in the first paragraph. Indeed the derivation of $`a\ge r`$ in (1) only used the upper bound to discard the full space, which itself has dimension at least $`r`$.

## 4. Varying the type when $`r\le a`$

For $`t\le r`$ group the coordinate cubes as above. For $`r\le t\le a`$ start with the coordinate cubes and extend them to $`t`$ independent cubes of linear forms. This is possible by polarization and $`a\le N(r)\le\binom{r+2}{3}`$. The derivative dimensions in the two cases are respectively $`r`$ and at most $`t`$. Lemma 1 gives $`a`$ whenever $`rt\ge a`$, a necessary condition.

If a type $`t\gt a`$ occurs, choose a basis of $`A`$ among derivatives of a basis of $`W`$. At most $`a`$ of the generators were used. Keeping them and any number of the others realizes every type from $`a`$ to $`t`$, since the derivative span already has full support. This proves the interval property in this case.

## 5. The case $`r\gt a`$ and a family of intervals

Fix $`r\gt a`$ and write $`\Delta=r-a`$. The next construction uses a common space of quadrics, as in the [support constructions of Alexander](https://github.com/ascendnoosphere/Stuff/blob/f8bd392a4bd99d0fc15418303176c80aa6d9dd51/Dec20/ContractionRanks.tex). We need control of the **exact** type at fixed support and derivative dimension.

Consider integers $`p\ge3`$, $`k=d(p)`$ and a nonempty list $`c_1,\ldots,c_m`$ with $`2\le c_i\le k`$. Call the data admissible if
```math
 z=a-p-k-\sum_{i=1}^m c_i\ge0,\qquad
 \sum_{i=1}^m\big(\min\{p,N(c_i)\}-c_i\big)\ge\Delta.
 \tag{2}
```
Put $`s=m+1`$ and $`B=\lfloor(a-3)/2\rfloor`$. Then $`s\le B`$, since $`a\ge3+2+2m`$.

**Lemma 3.** For every admissible choice, all types in the integer interval
```math
 [s,\ s+P(p)+z]
 \tag{3}
```
occur at the fixed $`r,a`$.

Take the first $`p`$ quadrics $`Q_1,\ldots,Q_p`$ of Section 1 on base variables $`y_1,\ldots,y_k`$. Let $`b_0=p`$ and $`b_i=\min\{p,N(c_i)\}`$ for $`1\le i\le m`$. Use a fresh variable $`x_{ij}`$ for each pair $`0\le i\le m`$, $`1\le j\le b_i`$, and $`z`$ more variables $`w_\ell`$. Start with the $`s`$ cubics
```math
 F_0=\sum_{j=1}^p x_{0j}Q_j+\sum_{\ell=1}^z w_\ell^3,\qquad
 F_i=\sum_{j=1}^{b_i} x_{ij}Q_j\quad(1\le i\le m).
```
The initial list of $`b_i`$ quadrics has support dimension $`c_i`$ for $`i\ge1`$, and the full list has support dimension $`k`$. Indeed it includes the squares on all but possibly the last of the variables it uses, and some monomial involving that last variable. The derivatives in the $`y`$ directions give $`k+\sum_i c_i`$ dimensions in pairwise disjoint mixed blocks. The remaining first derivatives give the $`p`$ quadrics and $`z`$ additional squares, so the derivative dimension is exactly $`a`$.

The common radical is zero. In a direction annihilating every $`F_i`$, the mixed part from $`F_0`$ forces all $`y`$ components to vanish. Independence of each list of quadrics and the individual $`w_\ell^2`$ then kills all other components. The number of variables is
```math
 r'=k+p+\sum_{i=1}^m b_i+z
    =a+\sum_{i=1}^m(b_i-c_i)\ge r.
```
We can add any subset of the $`P(p)`$ allowed cubics on the base variables and the $`z`$ individual cubes $`w_\ell^3`$ without changing the derivative span. They are independent together with the original cubics since each original cubic has a private mixed term. This gives (3) with $`r'`$ variables. Restrict successively to $`r`$ variables by the injective hyperplanes of Section 3, available because the derivative dimension stays at most $`a\lt r`$. The type stays fixed, and Lemma 1 restores $`a`$ at the end.

## 6. How to obtain admissible data from an arbitrary type

**Lemma 4.** Every attainable type $`t`$ at $`r\gt a`$ gives admissible data with $`s\le t`$ for which all types from $`s`$ through $`t`$ occur.

Choose a basis $`F_1,\ldots,F_t`$ of an attaining space, starting with a cubic of maximum first-derivative rank $`b`$ among its members. Continue by choosing each new cubic to enlarge the derivative span until this span is all of $`A`$, then complete the basis arbitrarily. Write $`a_i,r_i`$ for the derivative and support dimensions of the first $`i`$ cubics. Thus $`a_1=r_1=b`$. Let $`j`$ be the first index with $`a_j=a`$. All prefixes of lengths $`j,\ldots,t`$ already have full support because the derivative span determines the common radical.

For $`2\le i\le j`$ put $`\alpha_i=a_i-a_{i-1}`$ and $`\rho_i=r_i-r_{i-1}`$. In this range $`\alpha_i\ge1`$. We claim
```math
 \rho_i\le b-\alpha_i,\qquad \rho_i\le N(\alpha_i).
 \tag{4}
```
Let $`K_{i-1}`$ be the common radical of the preceding cubics. The space $`D_{K_{i-1}}F_i`$ has dimension $`\rho_i`$. It is contained in $`D_VF_1`$ by applying the bordered-minor argument of the quartic proof to $`F_1+\lambda F_i`$, since $`K_{i-1}`$ is contained in the radical of $`F_1`$. The space $`D_V F_i`$ has dimension at most $`b`$ and contributes $`\alpha_i`$ new dimensions, proving the first bound. For the second, the directions $`w`$ for which $`D_w F_i`$ lies in the preceding derivative span have codimension $`\alpha_i`$. Each such $`w`$ kills $`D_{K_{i-1}}F_i`$ by symmetry. The latter quadrics therefore descend to a space of dimension $`\alpha_i`$.

Select the indices with $`\rho_i\gt\alpha_i`$. Their number $`m`$ is positive since $`\sum_{i=2}^j(\rho_i-\alpha_i)=\Delta\gt0`$. Take $`p`$ to be the largest selected $`\rho_i`$, and use the $`m`$ numbers $`d(\rho_i)`$ from the selected indices as the costs $`c_1,\ldots,c_m`$. By (4), a selected index has $`\alpha_i\ge2`$ and $`\rho_i\ge3`$, and its cost is at most $`\alpha_i`$. At an index attaining $`p`$, we get $`p+k\le b`$. Each selected contribution $`\rho_i-\alpha_i`$ is at most the corresponding summand in (2). The unselected indices contribute nonpositively to $`\Delta`$ but each uses at least one dimension in $`a`$. Hence
```math
 a=b+\sum_{i=2}^j\alpha_i\ge p+k+\sum_{i=1}^m c_i+j-s .
```
Thus (2) holds with $`s\le j`$ and $`z\ge j-s`$. The interval in Lemma 3 reaches $`j`$, and the actual prefixes then reach $`t`$.

## 7. Connecting the intervals

**Lemma 5.** If admissible data exist with $`s\le t`$, there are such data with $`s\le t`$ and $`s+P(p)+z\ge B`$.

Among admissible choices with $`s\le t`$, maximize $`k`$, which is bounded by $`a`$. Write $`P=P(p)`$. Suppose the asserted inequality fails. Then
```math
 a\gt 2P+2m+5+2z,\qquad
 (k-2)m\gt 2P+5-p-k+z,
 \tag{5}
```
where the second follows by $`a\le p+k+mk+z`$. The case $`k=2`$ is impossible since then $`p=3`$ and $`P=4`$. For $`k\ge3`$, (5) gives
```math
 a\gt L:=\frac{k(2P+3)-2p}{k-2}.
 \tag{6}
```

Each summand in (2) is at most $`g c_i`$ with
```math
 g=\max\left\{\frac{k-2}{2},\frac{p-k}{k}\right\}.
```
Indeed for $`c_i\lt k`$ its ratio to $`c_i`$ is $`(c_i-1)/2`$, and for $`c_i=k`$ it is $`(p-k)/k`$. Thus $`\Delta\le g(a-p-k)`$.

We will increase $`k`$ to $`k+1`$. Put $`p'=N(k+1)`$, use only costs $`k+1`$, and take
```math
 m'=\min\left\{m,\left\lfloor\frac{a-p'-(k+1)}{k+1}\right\rfloor\right\}.
```
The comparison needed below is
```math
 L\ge T:=p+k+\frac{k(p'-p+k+1)}{k-2g}.
 \tag{7}
```
Here $`k-2g\ge1`$. Given (7), we have
```math
 \frac{k}{2}(a-p'-2k-1)\ge g(a-p-k)\ge\Delta\gt0.
 \tag{8}
```
In particular $`m'\ge1`$. If $`m'=m`$, each new summand in (2) is $`k(k+1)/2`$, larger than any old summand. Otherwise the unused remainder after the $`m'`$ costs is at most $`k`$. The new sum is then at least the left side of (8), since each new unit of cost contributes $`k/2`$. Thus the new data are admissible and $`m'+1\le s\le t`$, contradicting maximality.

It remains to verify (7). Write $`p=\binom{k}{2}+u`$ as in Section 1.

* If $`p\le k^2/2`$, then $`k-2g=2`$ and $`p'-p\le2k`$. Thus $`T\le 2k^2+3k/2`$. Using $`P\ge\binom{k+1}{3}+1`$ and $`2p/k\le k`$, we obtain
```math
 \frac{k-2}{k}\left(L-2k^2-\frac{3k}{2}\right)
 \ge\frac{2(k-4)^2(k+2)+7k-16}{6}\gt0 .
```

* If $`p\gt k^2/2`$, put $`x=N(k)-p`$. Then
```math
 T=p+k+\frac{k^2(2k+2+x)}{k+2x}
 \le \frac{5k^2+7k}{2},
```
since the fraction is largest at $`x=0`$. Also $`u\ge(k+1)/2`$, so
```math
 u(u+1)-\frac{2u}{k}
 \ge\frac{(k+1)(k+3)}{4}-\frac{4}{3}.
```
Substituting this in $`2P+3-2p/k`$ gives
```math
 \frac{k-2}{k}\left(L-\frac{5k^2+7k}{2}\right)
 \ge\frac{(4k+5)(k-4)^2-10(k-4)+5}{12}\gt0.
```
For the final sign, $`4k+5\ge17`$ and $`17v^2-10v+5`$ is positive for all real $`v`$. This proves (7) and Lemma 5.

For every attainable $`t\ge B`$, Lemma 4 reaches down to $`B`$ because $`s\le B`$. For every attainable $`t\lt B`$, Lemma 4 gives admissible data with $`s\le t`$, and Lemmas 5 and 3 give an interval containing both $`t`$ and $`B`$. All attainable types are therefore connected through $`B`$. This finishes the proof for the last coordinate and hence the theorem.

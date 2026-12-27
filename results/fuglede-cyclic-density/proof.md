# Common tiling complements above density one thirtieth

For $`G=\mathbb Z_N`$, call two nonempty sets $`A,B\subseteq G`$ a spectral pair if they have the same size $`m`$ and the matrix $`M=(\zeta_N^{xy})_{x\in A,y\in B}`$ satisfies $`MM^*=mI`$, where $`\zeta_k=\exp(2\pi i/k)`$. Call $`A`$ a partner of $`B`$. A **common complement** for $`B`$ is a set $`T\subseteq G`$ such that $`A\oplus T=G`$ for every partner $`A`$. The direct sum requires unique representations.

**Theorem.** Suppose $`B`$ has a partner. In each of the following cases it has a common complement.

1. $`N/m\lt30`$.
2. $`N/m=3\cdot 2^a`$ or $`N/m=4\cdot 3^a`$ for an integer $`a\ge0`$.

In particular the first hypothesis implies $`m\mid N`$. We start without assuming this divisibility. [Liang, Theorem 1.1](https://doi.org/10.5281/zenodo.24092725) gives the conclusion for $`N/m\lt6`$. We use [Uyar's odd-prime reduction](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4.pdf) and treat the two remaining small-prime cases by Fourier inversion in characteristic two or three. In characteristic three a triangle of orders can be realized on the three perfect matchings of four labels. This turns the failure of a large packing into a restriction on products of functions.

## 1. Two trees and a bound at each cut

Fix a prime $`p`$ and write

```math
 N=p^n h,\qquad m=p^v s,\qquad p\nmid hs,\qquad
 H=\mathbb Z_h,\qquad \theta=h/s .
```

Use product coordinates $`\mathbb Z_{p^n}\times H`$ with the standard character pairing on each factor, absorbing the unit multipliers from the Chinese remainder theorem in the column coordinates. We refer to elements of $`H`$ as labels. Use $`\chi_x(t)=\zeta_h^{xt}`$.

Number the row digits of the first coordinate from 1 to $`n`$ in order of increasing significance, and the column digits in the opposite order. Prefixes always start with the least significant digits. Thus in the column tree we encounter the positions in order $`n,n-1,\ldots,1`$. Say a position splits on a side when the counts of the $`p`$ children at that position agree for each full prefix leading to it.

For $`d\mid h`$, write $`F(i,d)`$ if the Fourier sum of $`B`$ at order $`p^{n+1-i}d`$ is nonzero. Use $`F(\infty,d)`$ for order $`d`$. A zero at one character of an order gives a zero at every character of that order by Galois conjugacy. Thus $`F(i,d)`$ forbids a pair of rows with first difference at $`i`$ and label difference of order $`d`$. An infinite first difference means the first coordinates are equal.

For finite $`i`$, failure of $`F(i,d)`$ means that the column counts split at $`i`$ when weighted by any $`\chi_x`$ of order $`d`$. Indeed collect the weights by column residue modulo $`p^{n+1-i}`$. The resulting polynomial of degree below $`p^{n+1-i}`$ vanishes at a primitive root of that order. Its minimal polynomial over $`\mathbb Q(\zeta_h)`$ is still

```math
 \Phi_{p^{n+1-i}}(X)=\sum_{j=0}^{p-1}X^{jp^{n-i}}
```

by coprimality. Comparison of coefficients gives exactly the equality of the $`p`$ weighted child counts. The converse follows by substitution.

Let $`I`$ be the positions splitting on the column side, equivalently those where $`F(i,1)`$ fails. Let $`J`$ be their complement in the finite positions. Let $`K`$ be the positions splitting on the row side. First differences over a common label must lie in $`I`$ for rows and in $`K`$ for columns, using also the transposed pair. Hence the row digits on $`I`$ determine a row given its label. The analogous statement uses $`K`$ for columns.

A prescription at a position retains one child at each reached prefix, possibly with different choices at every prefix. Prescribing any set of splitting positions divides the total by $`p`$ once for each position, by summing at the intervening free positions. In particular $`|I|,|K|\le v`$. Write

```math
 a=v-|I|,\qquad i_b=|I\cap[1,b]|,\qquad k_b=|K\cap[1,b]|.
```

From $`m\le hp^{|I|}`$ we have $`p^a\le\theta`$. Interchanging the sides gives $`p^{v-|K|}\le\theta`$ as well.

We need a bound even when the splitting positions on the two sides differ. We use the complementary cuts of [Uyar, Lemma 2](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4.pdf). The following calculation works also at two. Write $`P_u`$ for a row prefix projection and $`Q_w=M1_{B_w}M^*/m`$ for the projection onto columns with prefix $`w`$, where $`1_{B_w}`$ is diagonal. These commute when the prefix lengths sum to at most $`n`$. Indeed two rows in different classes at depth $`b`$ first differ at some $`i\le b`$. Weighted splitting at $`i`$ gives zero inner product separately on each column prefix of length $`n-i`$, hence on each of length at most $`n-b`$.

At depths $`b,n-b`$ every two occupied classes of sizes $`u_0,w_0`$ therefore satisfy $`m\mid u_0w_0`$, since the trace of the product is $`u_0w_0/m`$. The minimum $`p`$-adic valuation of the occupied class sizes on either side starts at $`v`$, never increases under refinement, and drops by one at each split. The two minima at the indicated depths are at most $`v-k_b`$ and $`a+i_b`$ and can be attained independently. Thus

```math
 k_b\le a+i_b .
 \tag{1}
```

## 2. Deleting one splitting position

We use the erasure and collision argument of [Uyar, Lemma 6 and Proposition 7](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4.pdf) in the following form, valid also at two. Suppose $`r\in I`$ is determined by $`B`$. For every partner suppose $`r\in K`$ and that for two rows agreeing through $`r`$, their inner product restricted to the columns with digit zero at $`r`$ is $`1/p`$ of the original inner product. This includes identical rows.

Retain the column digit zero at $`r`$. In the rows choose the digit at $`r`$ as any function of the lower row prefix. Delete that digit on both sides. This gives sets $`A',B'`$ of size $`m/p`$ in order $`N/p`$. Deletion is injective on the retained sets. The new $`B'`$ is the same for all partners and choices.

They are spectral partners. For rows first differing at $`i\lt r`$ the weighted split of the columns at $`i`$ is preserved, since the position fixed and removed belongs to the lower column prefix there. This gives the required split in the shorter tree. Remaining row pairs agree through $`r`$. Their first-coordinate difference is divided by $`p`$ on deletion, while the column residue modulo $`p^{n-r}`$ is unchanged. Their character ratio on retained columns thus agrees with the old one, so the inner product condition gives orthogonality.

A common complement $`T'`$ in the shorter problem lifts by inserting a zero at row position $`r`$ in all its elements. Indeed no nonzero difference of any partner of $`B'`$ can have the order of a difference in $`T'`$. Two elements of the same order in a cyclic group are related by a unit, and multiplying a partner by any unit preserves spectrality with the fixed spectrum by Galois conjugacy. Equal orders would therefore contradict the common complement property.

Now suppose a nonzero difference of original rows equals a difference in the lifted set. The first differing position cannot be $`r`$. Both rows can be retained by the same prescription, since either their earlier prefixes differ or they already agree at $`r`$. On deletion the orders still match. The first differing positions on the two sides change in the same way and the label differences do not change. This contradicts the preceding paragraph. The lifted set thus packs every partner and has the required size.

## 3. The odd-prime input

We use [Ali Uyar, Proposition 7 under condition (5)](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4.pdf). If $`p`$ is odd and $`\theta\lt p`$, then $`v\le n`$ and the given spectrum determines a spectrum $`B_0`$ of size $`s`$ in $`H`$. A common complement for $`B_0`$ lifts to a common complement for $`B`$. Indeed his $`b,c,k`$ are $`h,s,m`$ here, so the size condition $`b\lt pc`$ is precisely $`\theta\lt p`$. The proposition fixes all column choices independently of the partner. It does not require $`s\mid h`$.

The next sections supply the other inputs to the arithmetic in section 7. We cannot assume that the two lists of splitting positions agree at the ratios used there.

## 4. The two small primes

We prove the following assertions by induction on $`v`$ for fixed $`p,h,s`$.

* For $`p=2`$ and $`\theta\le3`$, we have $`\theta\in\{1,3\}`$ and a common complement.
* For $`p=3`$, $`\theta\le4`$ and $`h\equiv s\bmod3`$, we have $`\theta\in\{1,4\}`$ and a common complement.

In each case we will also have $`v\le n`$. The congruence ensures $`s/h=1`$ in characteristic three. This equality holds automatically in characteristic two.

For any nontrivial order $`d\mid h`$ call $`i\in I`$ usable for $`d`$ if $`F(i,d)`$ holds and $`F(j,d)`$ holds at every $`j\in J`$ earlier in row order. Also call infinity usable if the tests hold on $`J\cup\{\infty\}`$. Let $`W`$ be the set of nonzero frequencies in $`H`$ whose order admits a usable position.

Choose distinct labels in $`H`$. Over each take all first coordinates with a prescribed word at $`I`$ and free digits at $`J`$. For any two labels require that the first difference of the two prescribed words, possibly infinity, be usable for the order of the label difference. The resulting set packs every partner of $`B`$. Indeed within one label the first difference belongs to $`J`$, so is excluded by $`F(j,1)`$. Across labels, the first difference is either the specified one or an earlier free position, both excluded. A packing on $`k`$ labels gives

```math
 k p^{n-|I|}\le N/m,\qquad k p^a\le\theta .
 \tag{2}
```

Equality gives a common complement.

### Fourier support of prescribed columns

Compute transforms $`\widehat f(x)=\sum_{t\in H} f(t)\chi_x(t)`$ in the ring $`\mathbb Z[\zeta_h]/p\mathbb Z[\zeta_h]`$. Here $`h`$ is a unit, the character orthogonality identities still hold, and the integers modulo $`p`$ embed because rational algebraic integers are integers. Fourier inversion is therefore valid. The Fourier support of a product is contained in the sum of the two supports.

For any selection prescribing all column positions in $`I`$, let $`f`$ count the selected columns at each label. Its total is $`p^a s`$, and

```math
 \mathop{\mathrm{supp}}\widehat f\subseteq\{0\}\cup W .
 \tag{3}
```

Indeed for a frequency outside this union there is a first failure on $`J\cup\{\infty\}`$ in row order. Every prescribed position before it in row order has weighted splitting. At a finite failure, in each reached column prefix the $`p`$ equal child weights undergo the same division by a power of $`p`$ from the remaining prescriptions. This follows recursively by summing at free positions and retaining one equal part at each prescribed position. These divisions take place before reduction and give algebraic integers, being actual selected sums. The failure position is free, so the resulting sum is divisible by $`p`$. At infinity the zero weighted total stays zero. This proves (3).

Since $`p^a\le\theta`$, we have $`a=0`$ or $`1`$. If $`a=1`$, then $`W`$ is empty. Otherwise choose two labels at a difference in $`W`$, making the words differ at one usable position or using identical words for infinity. This violates (2) since $`2p>\theta`$. So all the counts $`f`$ are zero modulo $`p`$ by (3) and their total. Section 6 will rule out this case.

### Leaving the first splitting position free

Now take $`a=0`$. Assume no packing above with $`p+1`$ labels exists, as otherwise (2) gives the desired conclusion. If $`I\ne\varnothing`$, put $`r=\min I`$. Let $`E\subseteq W`$ consist of the frequencies for which $`r`$ is usable and $`S\subseteq E`$ those for which there is also a later usable position, possibly infinity.

Prescribe the columns at $`I\setminus\{r\}`$, leaving $`r`$ free. Let $`g`$ count the selected columns over each label. Then

```math
 \mathop{\mathrm{supp}}\widehat g\subseteq S .
 \tag{4}
```

Its total is $`ps`$. Failure at $`r`$ gives divisibility by $`p`$ since that position is free and no prescriptions remain after it in the column tree. Failure at an earlier $`j\in J`$ does likewise. When $`r`$ is usable but no later position is usable, apply the first-failure argument for (3). The only possible exception to weighted splitting before that failure is $`r`$ itself, which was left free.

At $`p=2`$ the proof of the required divisibility is now short. For any $`d>1`$ dividing the odd number $`h`$, the three labels $`0,h/d,2h/d`$ have all pairwise differences of order $`d`$. If infinity is usable, equal words over these labels give a packing. Two usable finite positions permit three distinct two-digit words, also giving a packing. Thus $`S`$ is empty, and (4) gives $`g=0`$ modulo two. If $`I`$ is empty instead, the infinity test shows that $`W`$ is empty.

## 5. A four-point test for the ternary case

Take $`p=3`$ and $`a=0`$, still assuming there is no four-label packing. Any three distinct elements of $`H`$ determine three nontrivial orders of differences. Assign those orders to the three perfect matchings of four vertices. There exist four labels in $`H`$ whose six differences have exactly the assigned orders.

To prove this, work separately on each prime-power factor of $`H`$. For a prime $`\ell`$, the three exponents of the local orders are either all equal or have a strictly smaller one with the other two equal, by the valuation of a sum. In the latter case make two pairs at the smaller order, separating their base points by the larger order. One may use local labels $`0,u,v,v+u`$ with $`u,v`$ of the smaller and larger orders. This works also with $`u=0`$. In the all-equal case use identical labels locally for exponent zero. For a positive common exponent the original three labels already require three distinct digits at the branching position. Since $`3\nmid h`$, this forces $`\ell\ge5`$. Take the multiples $`0,1,2,3`$ of a local element of that order. Combine the local choices by the Chinese remainder theorem. Each global order is nontrivial, so the four labels are distinct.

When $`I`$ is empty, $`(W+W)\cap W=\varnothing`$. Otherwise a triangle $`0,x,x+y`$ with $`x,y,x+y\in W`$ gives four labels on which all differences admit infinity. This would give a packing. When $`I`$ is nonempty we have

```math
 (E+W)\cap S=\varnothing .
 \tag{5}
```

Indeed suppose $`x\in E`$, $`y\in W`$ and $`x+y\in S`$. Realize the triangle on the three matchings. We can use $`r`$ for two matchings and a later position for the third. If $`y`$ admits a later position, use its matching as the third. Otherwise $`y`$ admits $`r`$, so use the matching for $`x+y`$ as the third. Give digit zero at $`r`$ to one pair of the third matching and digit one to the other pair. Within each pair use the given later position for the first difference, or equal words for infinity. All other edges first differ at $`r`$. This gives a four-label packing and proves (5).

### Isolating one prefix

Suppose $`I`$ is nonempty. In the selection defining $`g`$, fix a reached column prefix $`w`$ just before $`r`$ and write $`T_i`$ for the count function within its child $`i`$. These are indicators, since by (1) no position smaller than $`r`$ is in $`K`$. For two distinct children put $`D=T_i-T_j`$. Its transform is supported on $`E`$. Indeed its total is zero, failure at $`r`$ gives equal weights and a failed test at a smaller position gives divisibility separately in each child.

By (5) the product of $`D`$ with any function of Fourier support contained in $`W`$ has zero transform on $`S`$. This applies to differences of full selections, to $`f-1`$ by (3) and $`s/h=1`$ modulo three, and to any other child difference at $`r`$.

We claim that $`\widehat D`$ itself vanishes on $`S`$. If $`r\notin K`$, the three child label sets are disjoint. For distinct $`i,j,k`$ we have $`(T_i-T_j)(T_i-T_k)=T_i`$. Thus each indicator has zero transform on $`S`$, as required.

If $`r\in K`$, let $`c`$ be the first position of $`I\setminus K`$ greater than $`r`$ in row numbering, or $`n+1`$ if none exists. Every member of $`K`$ strictly between $`r`$ and $`c`$ lies in $`I`$ by (1). Let $`f_i,f_j`$ be full selections extending the prescriptions for $`g`$, using the indicated child at $`w`$ and identical choices elsewhere. Within the selected child of the ancestor at $`c`$, or within the whole selection if $`c=n+1`$, no other reached prefix at $`r`$ can contribute a label in the support of $`D`$. Such two columns would first differ at a prescribed position of $`K`$.

For $`c\le n`$ change the choice at this ancestor to a different child to form a new full selection $`f'`$, keeping choices outside the ancestor unchanged. The new child has disjoint label set from the old one since $`c\notin K`$. Contributions from outside the ancestor cancel. Consequently

```math
 D(f_i-f')=DT_i,\qquad D(f_j-f')=DT_j .
```

Both products have zero transform on $`S`$. Their sum is $`D(T_i+T_j)=D`$ since $`T_i,T_j`$ are indicators. For $`c=n+1`$ use $`D(f_i-1)+D(f_j-1)=-D`$ instead. This proves the claim.

Finally $`g`$ is the sum of three full selections taking a common digit throughout position $`r`$, once for each choice of the digit. Their pairwise differences are sums of child differences $`D`$. The three transforms thus agree on $`S`$, so their sum vanishes there modulo three. By (4), $`g=0`$ modulo three at every label.

## 6. Divisibility forces a complete branch

We finish the two inductions from section 4. In the case $`a=0`$ we are still assuming there is no packing on $`p+1`$ labels. When $`v=0`$, both $`I,K`$ are empty. Each count $`f`$ in (3) is an indicator since there are no first differences between columns of the same label. At two, $`W`$ is empty. At three, the square of $`f-1`$ has zero transform on $`W`$ by $`(W+W)\cap W=\varnothing`$. But $`(f-1)^2=1-f`$. In either case $`f=1`$ modulo $`p`$, so every label occurs and $`s=h`$. Every partner also projects bijectively to $`H`$, giving complement $`\mathbb Z_{p^n}\times\{0\}`$.

Take $`v>0`$. If $`a=1`$, use a sentinel $`r=0`$ and prescribe every position of $`I`$. If $`a=0`$, use $`r=\min I`$ and prescribe all of $`I`$ except $`r`$. By sections 4 and 5 each label count is divisible by $`p`$ for every such selection.

As above let $`c`$ be the smallest position of $`I\setminus K`$ greater than $`r`$, or $`n+1`$ if there is none. The divisibility holds separately in each subtree just below $`c`$ in column order. If $`c=n+1`$ this is the starting statement. Otherwise fix a label and a prefix reaching $`c`$. The child label sets are disjoint since $`c\notin K`$. Compare selecting a given child to selecting a child without the label, keeping all choices outside this ancestor fixed. Every prefix can be reached by prescribing its path.

Below $`c`$ all prescribed positions belong to $`K`$. At most one free position there lies in $`K`$ by (1) at $`b=c-1`$. Indeed the slack is one when $`r=0`$, and otherwise the sole unprescribed member of $`I`$ is $`r`$. Descend in column order. Divisibility passes to every child at a prescribed position since any one can be chosen. At a free position outside $`K`$ it passes by disjointness of the child label sets. Without a free position in $`K`$ we would reach individual columns, which is impossible.

At the unique such free position $`b`$, each of the $`p`$ children contributes zero or one selected column for each label, since all remaining possible first differences for that label are prescribed. The $`p`$ contributions sum to a multiple of $`p`$, so all agree. Choices inside the children are independent, hence the contributions are constant across all choices. Average over uniform independent choices at each remaining prescribed node. Every column has the same survival probability, so the actual counts of each label in the $`p`$ children agree. This holds at every prefix there, giving $`b\in I`$.

It follows that $`a=0`$ and $`b=r`$, since no position of $`I`$ is free when $`a=1`$. Thus $`v=|I|\le n`$. The columns over every fixed lower column prefix at $`r`$ and fixed label, if present, occur once in each child, since by (1) no smaller position lies in $`K`$. For rows agreeing through $`r`$ the character ratio is constant across these $`p`$ columns, regardless of the higher column digits. This gives the hypothesis of section 2. Deleting $`r`$ reduces $`v`$ by one without changing $`h,s`$. Induction and lifting give the two assertions of section 4.

## 7. Reciprocal densities

The two infinite index families in the theorem now follow from section 4. For index $`3\cdot2^a`$ take $`p=2`$, giving $`h/s=3`$. For index $`4\cdot3^a`$ take $`p=3`$, giving $`h/s=4`$ and $`h\equiv s\bmod3`$.

Write the reciprocal density $`N/m=A_0/B_0`$ in lowest terms. Suppose $`p\mid A_0`$ with $`\delta=v_p(A_0)`$. Then $`\delta=n-v`$. If $`p^{\delta+1}>A_0/B_0`$, we have $`\theta\lt p`$. At two, section 4 supplies a common complement. For odd $`p`$, section 3 reduces to a spectrum of size $`s`$ in order $`h`$, at reciprocal density $`A_0/(p^\delta B_0)`$. A common complement there lifts to one for the original spectrum. The numerator decreases and the reduced denominator stays fixed.

Thus for $`N/m\lt30`$ it remains to handle $`A_0/B_0\lt30`$ with

```math
 p^{v_p(A_0)+1}\le A_0/B_0\qquad(p\mid A_0).
 \tag{6}
```

In particular $`A_0\mid 2^3 3^2 5=360`$. The ratio one is immediate, and a prime-power numerator greater than one is impossible by (6).

For $`B_0=1`$, five cannot occur, since the only multiple of five in $`[25,30)`$ is $`25`$. Both two and three must occur. A factor of nine would require $`A_0\ge27`$ and $`18\mid A_0`$, impossible. Thus $`A_0=3\cdot2^a`$, already covered.

For $`B_0>1`$ and exactly two prime divisors of $`A_0`$ there are three cases.

* For two and three, $`B_0\ge5`$. If $`9\mid A_0`$, the ratio is at most $`72/5\lt27`$. Otherwise it is at most $`24/5\lt9`$.
* For two and five, $`B_0\ge3`$ and the ratio is at most $`40/3\lt25`$.
* For three and five, $`B_0\ge2`$ and the ratio is at most $`45/2\lt25`$.

Each contradicts (6). With all three primes, $`B_0\ge7`$. Without nine the ratio is at most $`120/7\lt25`$. With nine we need $`A_0\ge27\cdot7>180`$, so $`A_0=360`$. The inequalities $`27\le360/B_0\lt30`$ force $`B_0=13`$. But $`360/13`$ gives $`h/s=40/13`$ at $`p=3`$, with $`h\equiv s\bmod3`$. Section 4 forces $`h/s\in\{1,4\}`$, a contradiction.

This proves the theorem. The ratio $`30`$ itself satisfies (6) and is outside both small-prime reductions. This argument does not decide that case or establish optimality of the density bound.

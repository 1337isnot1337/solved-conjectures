# Four conclusions of the central sets theorem

OpenAI Codex and Cinna Davis, 27 December 2026

## 1. The questions and the separations

We compare the conclusions of four versions of the central sets theorem as properties of arbitrary sets. The difference is in how many sequences one must accommodate and when the choice of sequence can change.

Write $`\mathbb N=\{1,2,\ldots\}`$ and $`\mathcal F(X)`$ for the finite nonempty subsets of $`X`$. Put $`f(H)=\sum_{t\in H} f(t)`$ and write $`H\lt K`$ for $`\max H<\min K`$. In the first three conditions the data are sequences $`f_j`$ and a finite nonempty family $`T`$ of polynomials in one variable with zero constant term. We seek positive integers $`b_n`$ and sets $`H_1\lt H_2<\cdots`$ in $`\mathcal F(\mathbb N)`$. For every $`I\in\mathcal F(\mathbb N)`$ and every $`P\in T`$ we require
```math
 \sum_{n\in I}b_n+P\left(\sum_{n\in I} f_{j_n}(H_n)\right)\in A.
\tag{1}
```

1. **One column at a time.** For every finite list $`f_1,\ldots,f_k`$, (1) holds for each constant choice $`j_n=j\le k`$.
2. **Finite list with mixing.** For every finite list $`f_1,\ldots,f_k`$, (1) holds for every choice $`1\le j_n\le k`$.
3. **Countable list with mixing.** For every list $`f_1,f_2,\ldots`$, (1) holds for every choice $`1\le j_n\le n`$.
4. **All sequences simultaneously.** For every $`T`$ there are $`b(G)`$ and $`H(G)`$ for all finite nonempty sets $`G`$ of sequences. If $`G\subsetneq G'`$ then $`H(G)\lt H(G')`$. The shifts are positive integers and the index sets are finite and nonempty. For each chain $`G_1\subsetneq\cdots\subsetneq G_l`$, each $`g_i\in G_i`$ and each $`P\in T`$,
```math
 \sum_{i=1}^l b(G_i)+P\left(\sum_{i=1}^l g_i(H(G_i))\right)\in A.
\tag{2}
```

Condition 4 implies 3 by taking a strictly increasing chain whose $`n`$th set contains the first $`n`$ sequences. One may add extra sequences to ensure strictness. Condition 3 implies 2 by using only rows $`n\ge k`$. Condition 2 implies 1.

**Theorem.** Every implication is strict on $`\mathbb N`$, both for the linear version and for the polynomial version. The same holds on $`\mathbb Z`$. More precisely, for each $`i=1,2,3`$ there is $`A_i\subseteq\mathbb N`$ with the following two properties.

* It satisfies condition $`i`$ for arbitrary sequences $`\mathbb N\to\mathbb Z`$ and finite $`T\subseteq\mathbb Z[X]`$ with $`P(0)=0`$ for each $`P\in T`$. The shifts $`b_n`$ may all be taken at least two.
* It fails condition $`i+1`$ already for sequences $`\mathbb N\to\mathbb N`$ and $`T=\{X\}`$, even allowing arbitrary integer shifts.

Here the linear version takes just $`P(X)=X`$. For the polynomial theorem on $`\mathbb N`$ it suffices to take positive sequences and nonnegative coefficients. In the classical linear formulation one also allows signed inputs in condition 1 on $`\mathbb N`$. The implication from 2 still holds. Add the same sufficiently large positive integer to every entry in each input row to make all entries positive, then add the corresponding row sums of those corrections to the output shifts.

This answers [De, Hindman and Strauss, Question 2.9](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=11) by separating the conclusions of their [Theorems 1.4 and 1.6](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=2) and [Theorem 2.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=5). It also answers their [Question 4.5](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=20) for a countable semigroup. In additive notation the factors in [Theorems 4.1 and 4.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=18), [Theorem 3.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=11) and [Corollary 3.10](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=17) reduce to one shift and a sum over the union of their ordered index sets. Conversely, use one index set per row and split $`b_n`$ as $`1+(b_n-1)`$.

[Goswami, Luperi Baglini and Patra, Question 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=12) asks about their [polynomial extension](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=7) of the stronger theorem compared with the [original polynomial conclusion](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=3). These are conditions 4 and 1. Even condition 3 with polynomials does not give condition 4 for the identity polynomial.

## 2. A choice of input blocks

We first give the two examples with a finite list. The countable list construction is in the companion proof.

**Lemma.** Let $`R`$ be a polynomial over $`\mathbb Q`$ in $`k`$ variables with $`R(0)\ne0`$. For any sequence of vectors in $`\mathbb Z^k`$, any tail and any positive integer $`q`$, there is a nonempty finite block of indices in the tail whose sum $`y`$ lies in $`q\mathbb Z^k`$ and satisfies $`R(y)\ne0`$.

*Proof.* Repeatedly take a nonempty interval with sum divisible coordinatewise by $`q`$, using two equal prefix sums modulo $`q`$. Take $`\deg R+1`$ such successive intervals with sums $`z_i`$. The alternating sum of $`R(\sum_{i\in I}z_i)`$ over all subsets $`I`$ with signs $`(-1)^{|I|}`$ is zero. In the expansion of each monomial at least one summand index is missing, so its contributions cancel in pairs. The empty subset contributes $`R(0)\ne0`$, so some nonempty union works. $`\square`$

In particular finitely many polynomial inequalities of the form $`R(y)\ne0`$, all valid at zero, can be imposed at once by taking the product.

## 3. Two trees of finite lists

Construct $`A_1`$ and $`A_2`$ separately. In each construction enumerate the pairs $`(k,T)`$ by positive integers $`r`$. For each pair build a rooted tree. Its nodes record successively chosen rows $`y=(y_1,\ldots,y_k)\in r\mathbb Z^k`$. Each nonroot node also carries a positive shift $`b`$ divisible by $`r`$.

Along a path we keep all the values
```math
 B_I+P(u),\qquad B_I=\sum_{n\in I}b_n,\qquad
 u=\sum_{n\in I}y_{n,j_n},
\tag{3}
```
where $`I`$ is any subset of the rows on the path and $`P\in T`$. For the empty subset the value is zero. The choices of $`j_n`$ obey condition 1 in the first construction and condition 2 in the second. A *label* in the first construction is $`(P,j)`$ with the chosen constant $`j`$. In the second it is just $`P`$.

At a node we add to the set all values using its row, hence with this node last. Call these the new values. We choose the shifts so that all new values at a node are in $`[1.9L,2.1L]`$, with $`L`$ greater than ten times every previously added value across all trees and increasing to infinity. Indeed after choosing $`y`$, take $`L`$ a sufficiently large multiple of $`r`$ and set $`b=2L`$. Thus distinct nodes give disjoint intervals whose gaps tend to infinity. A nonconstant three-term arithmetic progression in their union together with zero must lie in one interval. If only the last term is in the highest interval it exceeds twice the preceding term. If two terms are there, their distance is at most $`0.2L`$, whereas the gap to the lower term is at least $`1.8L`$.

We impose two rules for each fixed label on a path, including zero.

* Equal values in (3) must have the same subset $`I`$.
* There is no nonconstant arithmetic progression of length $`l`$, where $`l=3`$ in the first construction. In the second take $`l=\max(3,k\deg P+1)`$ for nonconstant $`P`$ and $`l=3`$ for $`P=0`$.

Here is how to choose the children of each node, including the root. Assume the rules already hold along the path to the parent. A prospective new value, with the common new shift omitted, is a polynomial in the next row $`y`$ of the form
```math
 B_I+P(u+y_j)
\tag{4}
```
where $`I,u`$ refer just to earlier rows. At $`y=0`$ this is an old value on the path. For each label consider all differences between expressions (4) and all second differences $`v_1-2v_2+v_3`$ of three such expressions, repetitions allowed. Require each expression in this finite list that is nonzero at $`y=0`$ to remain nonzero. Include as children all rows in $`r\mathbb Z^k`$ satisfying these requirements.

If two new values coincide, their old values coincide, so their earlier subsets agree. The separation of the intervals excludes equality with older values. If $`l`$ new values form a progression, their old values in the same order have all second differences zero. By induction these old values are constant and come from the same subset $`I`$. For a fixed label in the first construction this already determines $`u`$ and $`j`$, so all new values coincide. In the second construction, for nonconstant $`P`$ there are at most $`\deg P`$ possibilities for $`u`$ because $`P(u)`$ is fixed. Thus there are at most $`k\deg P`$ distinct new values, too few for a nonconstant progression of length $`l`$. The zero polynomial gives just one new value for this subset. Progressions crossing intervals are excluded by the three-term observation, applied to consecutive triples. This proves both rules.

All trees can be built together in a sequence. Index potential nodes by the tree number and the finite string of integer rows. Use a coding of these countably many strings by distinct positive integers with the parent preceding its children, and skip inadmissible strings. For example, order first by the tree number plus the sum of one plus the sum of absolute entries over the rows, breaking finite ties arbitrarily. At every step there are just finitely many earlier intervals.

Let $`A_i`$ be the union of the new values in construction $`i`$. For any given array and family $`T`$, start in the corresponding tree. At each step use the lemma with $`q=r`$ on the unused tail to obtain a row of column sums giving an allowed child. All nonempty finite selections along the resulting path were included when their last row was added. This proves condition $`i`$.

## 4. Excluding the next conclusion

Suppose $`A_1`$ satisfies condition 2 for the three constant sequences with values $`1,2,3`$ and $`P=X`$. Write $`h_n=|H_n|>0`$. For every $`m`$ all the values
```math
 \sum_{n=1}^m(b_n+j_nh_n),\qquad (j_1,\ldots,j_m)\in\{1,2,3\}^m,
\tag{5}
```
belong to $`A_1`$. Varying one coordinate through its three choices gives a nonconstant progression. Thus all three values lie in one node interval, and by changing one coordinate at a time all of (5) lies in a single interval. The tree number $`r`$ divides all its values, hence divides $`h_1`$.

Only finitely many trees are possible, so the numbers of labels are bounded independently of $`m`$. Color each word in (5) by any label representing its value at the node. By the Hales–Jewett theorem for sufficiently large $`m`$ there is a monochromatic combinatorial line. Its three values are a progression with positive step equal to the sum of $`h_n`$ over the variable positions. This contradicts the first construction.

For $`A_2`$ each fixed tree has a bound on the lengths of its nonconstant progressions. Indeed, by the second rule and the separation of intervals, the values for each label in the whole tree have such a bound. A finite union of sets with this property still has it by van der Waerden's theorem, coloring a long progression by the set containing each term.

Fix $`x\in\mathbb N`$. If $`z,z+x\in A_2`$, then apart from finitely many possibilities both points belong to the same interval. Its tree number divides $`x`$. Thus
```math
 \{z\in A_2:z+x\in A_2\}
```
has bounded progression lengths, being covered by finitely many such trees and a finite set. But condition 3 for the constant columns $`f_j(t)=j`$ would give $`x=b_1+|H_1|\in A_2`$ and, for every $`n>1`$, all $`n`$ terms $`z=b_n+j|H_n|`$ with $`1\le j\le n`$ in this intersection by using row $`n`$ alone and together with row 1. This proves the second separation. $`\square`$

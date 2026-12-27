# Arbitrary series lengths on a rank-three matroid

**Theorem.** Let $K$ be a finite matroid of rank at most three. Replace each element $e$ by a series class of any positive integer length $w_e$, and write $M$ for the resulting matroid. Then the h-vector of the independence complex of $M$ is a pure O-sequence.

Equivalently, let $N$ be a loopless rank-$`d`$ matroid with at most $d+3$ parallel classes. The independence h-vector of its dual is a pure O-sequence. Indeed take $K$ to be the dual of the simplification of $N$ and use the class sizes for the lengths. Conversely, if $K$ has no coloops, the dual of a series expansion is a parallel expansion of the dual, with at most $`|E(K)|=d+\mathop{\mathrm{rk}} K`$ classes. Coloops can be discarded as explained below.

Both the rank and corank of $M$ can grow without bound. The restriction on $K$ leaves [Stanley's general problem](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) open. [Issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336) tracks the [ProofAtlas rank 440 question](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences).

## 1. Separating the lengths outside a basis

For a rank-$`r`$ matroid write

```math
 H_M(z)=\sum_{I\ \mathrm{independent}}z^{|I|}(1-z)^{r-|I|}.
```

A pure realization is a divisor-closed family of monomials counted by this polynomial, all its maximal monomials having the same degree. Such realizations multiply on disjoint variables, as do the polynomials for direct sums.

In a series expansion a set is independent precisely when the indices of its completely occupied classes form an independent set of $K$. This follows from taking spanning complements in the dual parallel expansion. A coloop gives $w_e$ coloops, which have no effect on $H$. A loop gives a circuit direct summand with polynomial $`[w_e]=1+z+\cdots+z^{w_e-1}`$, realized on one variable. Remove those summands. The case of rank at most two is [Constantinescu, Kahle and Varbaro, Theorem 2.18](https://arxiv.org/pdf/1212.3426#page=12), applied to the dual of the expansion, since its number of parallel classes exceeds its rank by at most two. We can therefore assume $K$ is loopless and coloopless of rank three.

Fix **any** basis $`B=\{1,2,3\}`$, numbered so its lengths satisfy $`a_1\le a_2\le a_3`$. Put $`a(S)=\sum_{i\in S}a_i`$, $`R=E(K)\setminus B`$, and $`W=\sum_{e\in E(K)}w_e`$. The rank of $M$ is $`W-|R|`$. For independent $`J\subseteq R`$ let $P_J$ be the series expansion of the restriction of $K/J$ to $B$, using the three lengths $a_i$.

We have

```math
 H_M(z)=
 \sum_{\substack{J\subseteq R\\J\ \mathrm{independent}}}
 z^{\sum_{e\in J}w_e}\!
 \left(\prod_{e\in R\setminus J}[w_e]\right)H_{P_J}(z).
 \qquad (1)
```

Indeed, multiply $H_M$ by $`(1-z)^{|R|}`$ to weight each occupied copy by $z$ and each omitted copy by $1-z$. Group by the full classes outside $B$. Each incomplete outside class contributes $`1-z^{w_e}`$. The contribution on $B$ is $`(1-z)^{|J|}H_{P_J}(z)`$, since the matroid on $B$ after contraction has rank $`3-|J|`$ before expansion. Division gives (1).

Use one variable $x_e$ per element of $R$. For each term in (1) take exponents

```math
 \begin{cases}
 0\le u_e\lt w_e & e\notin J,
 \\ u_e=w_e+v_e & e\in J,\quad v\in V_J .
 \end{cases}
```

Here $V_J$ will be a union of boxes of nonnegative integer vectors on $J$. A box with side lengths $b_e$ contains the vectors satisfying $`0\le v_e\lt b_e`$. We will give $V_J$ degree polynomial $H_{P_J}$. The terms of (1) are disjoint because the thresholds $w_e$ recover $J$.

To close under division, it suffices that projecting any box in $V_J$ away from $e$ puts it inside $`V_{J-\{e\}}`$. This checks the only step that crosses a threshold. Purity also requires the maximal vectors in a term of low degree to extend into another term. These are separate checks.

## 2. Which side lengths to use

For $e$ outside $B$, let $A_e$ be the basis elements of its fundamental circuit. Thus $i$ belongs to $A_e$ exactly when exchanging $i$ for $e$ gives a basis. Write

```math
 S_i=\{i\},\qquad D_i=B\setminus\{i\},\qquad X=B
```

for possible supports. We also use these names for the types of the outside elements. The type $S_i$ consists of points parallel to basis point $i$. Order the other elements by increasing priority

```math
 D_3\quad\text{then}\quad X\quad\text{then}\quad D_1\quad\text{then}\quad D_2,
```

breaking ties by any fixed total order. All rules below use this same order, including on subsets of a triple. When listing box sides we use a subset $U$ of $B$ to mean the length $a(U)$, and a single index $i$ to mean $a_i$.

The empty term has just the empty vector. For a singleton $e$ take one interval of length $a(A_e)$. In the contraction on $B$ there is one circuit, $A_e$, with all other elements coloops. Its expanded circuit gives exactly this interval.

### Pairs

For an independent pair $e,f$, put $`L=B\cap\mathop{\mathrm{cl}}_K\{e,f\}`$. The contracted matroid on $B$ has rank one. Its loops are $L$ and its nonloops are a single parallel class on $`B\setminus L`$.

* If $`|L|=2`$ there is one rectangle with the two lengths in $L$. The remaining basis point is a coloop before expansion.
* If $`L=\{i\}`$ the rectangle has sides $i,D_i$.
* If $`L=\varnothing`$, choose two distinct labels $u,v$ in $B$ and use the two rectangles

```math
       (u,D_u),\qquad (D_v,v). \qquad (2)
```

Their intersection has sides $u,v$. To check the degree polynomial, put $`y_i=z^{a_i}`$. The numerator after multiplication by $`(1-z)^2`$ is

```math
 (1-y_u)(1-\prod_{j\ne u}y_j)
 +(1-\prod_{j\ne v}y_j)(1-y_v)
 -(1-y_u)(1-y_v)
 =1-\sum_{i\in B}\prod_{j\ne i}y_j+2y_1y_2y_3 .
```

This counts the occupancy patterns with at most one of the three basis classes full, as required. Both corners have equal degree. For the other two cases the polynomials follow directly from the loop and circuit factors.

Here are the assignments to the two coordinates. A pair of type $S_i$ and another element must have $`i\in L`$. Give the $S_i$ coordinate side $i$ and the other coordinate the remaining rectangle side. If both are parallel to basis points this gives each its own label. For all other pairs use the table. The two coordinates are in the indicated order. In equal types the lower priority element comes first. The entry “(2) with $u,v$” specifies the union of both rectangles in (2).

| Types | Basis points on the line | Box sides |
|---|---|---|
| $D_i,D_i$ | $D_i$ | The two labels of $D_i$ in increasing order |
| $D_i,D_j$ with $`i\ne j`$ | None | (2) with $j,i$ |
| $D_i,X$ | $i$ | $`(D_i,i)`$ |
| $D_i,X$ | None | (2) with $`\max D_i,i`$ |
| $X,X$ | $i$ for $`i=1,2`$ | $`(i,D_i)`$ |
| $X,X$ | $3$ | $`(D_3,3)`$ |
| $X,X$ | None | (2) with $2,3$ |

These exhaust the possibilities. A $D_i$ point lies on the line of the other two basis points and is parallel to neither. The lines for different $D_i$ meet at a basis point, up to parallel copies. A point of type $X$ lies on none of those lines. Two distinct rank-two flats cannot have two independent points in common.

Each side in every row fits within the corresponding singleton interval. In particular, in (2) the largest first side is $D_v$ and the largest second side is $D_u$. This proves projection from pairs to singletons.

### A useful consequence of the order

Consider a pair with no $S_i$, listed now in increasing priority. Give its coordinates two different labels $l,h$ of $B$. The rectangle with those sides fits in the pair family if

1. $`l\le2`$,
2. $`l=1`$ if the line contains basis point 1, and
3. $`h\le2`$ if both elements have type $D_3$.

To verify this, for equal doubleton types use the sorted sides in the first row. For $D_1,D_2$ the first corner in (2) has sides $2,D_2$. For $D_3,D_1$ and $D_3,D_2$ the second corner, in this priority order, has sides $D_3,3$. In each of these three cases one corner therefore has sides at least $a_2,a_3$ in priority order. In the $D_i,X$ case with no basis point on the line, use the first corner of (2) for $`i=1,2`$ in table order, and the second for $i=3$. Again these give at least $a_2,a_3$ in priority order. When the line contains $i$, the side on $X$ is $i$. For $i=1$ the second condition is needed, for $i=2$ the lower priority element gets side 2, and for $i=3$ the lower priority element gets side $D_3$. The last three rows meet the same tests directly.

## 3. Triples

An independent triple contracts $B$ to three loops. Its family must count $`[a_1][a_2][a_3]`$. We use a single box assigning the three labels once each. The assignment below has two properties.

* Each projection fits into its pair family.
* If the pair line contains two basis points, the projection is exactly its rectangle.

### No point parallel to a basis point

If no pair line contains two basis points, give 3 to the highest priority element. At most one pair line contains basis point 1. Indeed two such lines would also share their common outside point, which is not parallel to 1. The lines would coincide, contradicting independence. If there is such a pair, give 1 to its lower priority element and 2 to the remaining element. If there is none, assign 1 and 2 in increasing priority. The three tests above hold on each pair.

If a pair line contains two basis points, it is a pair of the same type $D_i$. There is only one such pair in the triple. Give it its two labels in increasing priority, and give $i$ to the third element. For $i=3$ the third element is highest in priority. For $i=2$ the higher member of the pair is highest overall. In both cases the assignment meets the three tests on every pair. In particular the line containing 1 is already specified by the equal-type pair. For $i=1$ the third element gets 1 and the equal-type pair gets 2 and 3. If the third has lower priority than the pair the tests still hold. If it is higher it must have type $D_2$. On both mixed pairs the second rectangle in (2), in order $D_1,D_2$, has sides $D_1,1$, so both projections fit.

### A point parallel to a basis point

Give each $S_i$ point label $i$. With at least two such points the labels are distinct by independence. Give any remaining element the unused label, which belongs to its support. Indeed the triple is a basis. The stated pair properties follow from the $S_i$ rule.

Suppose there is just one $S_i$ point. The other elements are $f,g$. If $f$ has type $D_j$ with $`j\ne i`$, give $f$ the label $k$ outside $`\{i,j\}`$ and give $g$ the label $j$. Independence requires $`j\in A_g`$. This choice is forced on the pair with the $S_i$ point to give its exact rectangle. It also works if $g$ has type $D_k$, when the other forced choice agrees. For $f,g$ of types $D_j,D_k$ their labels are the two exclusive labels in (2). For types $D_j,D_i$ the second corner in (2) has sides $D_j,j$. For types $D_j,X$ there is either the rectangle $`(D_j,j)`$ or the second corner with those same sides. This exhausts the options for $g$.

It remains that $f,g$ each have type $D_i$ or $X$. The pairs with the $S_i$ point impose only the complementary sum $a(D_i)$ on each of them. If both are $D_i$, give their two labels in increasing priority. If just one is $D_i$, give it the larger of the two remaining labels, giving the smaller to $X$. The line cannot contain $i$, so the first corner of (2) in the $D_i,X$ row works. If both are $X$ and their line contains a basis point $`j\ne i`$, give $j$ to the coordinate assigned that side by the table and the remaining label to the other coordinate. If their line contains no basis point, give the remaining labels in increasing priority. This proves both properties for all triples.

## 4. Purity

Write $`A(J)=\bigcup_{e\in J}A_e`$. Every listed corner for $J$ has sum of side lengths $a(A(J))$. For triples $A(J)=B$, since an independent triple cannot lie in the closure of two basis points. On taking all outside exponents below threshold as large as possible, the degree of each corner in (1) becomes

```math
 \sum_{e\in R}(w_e-1)+|J|+a(A(J))-|J|
 =W-|R|-a(B\setminus A(J)).
```

All other vectors in that term divide such a corner. We check that whenever $A(J)$ misses a label, every corner extends to a term with a larger union.

* The empty term extends to any singleton. There is an outside element since $K$ has no coloops.
* For type $S_i$, choose an outside element whose support contains another basis label. It exists because no basis element is a coloop. The pair is independent and has side $i$ at the first coordinate.
* For type $D_i$, choose an outside element whose support contains $i$. It lies off the line spanned by $D_i$. The pair rule has a corner with the full side $D_i$ in the old coordinate, whether the new type is $S_i$, a different doubleton or $X$.
* For an independent pair missing a label $i$ in its union, its line is exactly the closure of $D_i$. Adjoin an outside element whose support contains $i$. The triple projects onto the old rectangle by Section 3.

At each step the new coordinate can increase from $`w_e-1`$ to at least $w_e$. All other earlier coordinates fit. This proves purity in degree $`W-|R|`$. Together with (1) and the projection checks it proves the theorem.

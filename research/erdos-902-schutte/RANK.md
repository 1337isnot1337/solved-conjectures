# Binary rank needed to reverse an order

Let $`T`$ be a tournament on a nonempty ordered vertex set. Its reversal matrix $`B`$ over $`\mathbb F_2`$ is symmetric. For $`i\lt j`$ its entry $`B_{ij}`$ is one when $`j`$ beats $`i`$, zero otherwise. Allow **any diagonal**. Write $`d`$ for the rank, $`M`$ for the number of distinct columns, and $`\gamma`$ for the minimum size of a dominating set. A dominating set beats every vertex outside it. All logarithms here have base two.

**Theorem.** For every ordering and diagonal,

```math
\gamma \le 8(d-\log M)+23.
```

If $`T`$ has property $`S_k`$, meaning that it has at least $`k+1`$ vertices and every $`k`$-set has a common dominator, then

```math
d\ge \frac{9}{8}k-\log(2k+1)-\frac{11}{4}.
```

In particular the same lower bound applies to the inversion number. Indeed, flipping all pairs within a vertex subset adds the outer product of its binary indicator with itself, up to the free diagonal. If a sequence of $`t`$ flips gives a transitive tournament, take its order. The sum of the $`t`$ outer products supplies a reversal matrix of rank at most $`t`$.

## 1. How many distinct columns are necessary?

For $`k\ge1`$, property $`S_k`$ is equivalent to $`\gamma\gt k`$. A set with no common dominator is itself dominating, and any superset of a dominating set dominates. We first prove

```math
(2k+1)M\ge 2^k.
```

Use a distribution $`p`$ on the vertices such that every vertex beats $`p`$-mass at most $`1/2`$. It exists by finite minimax applied to the skew-symmetric payoff matrix with entries $`1,-1,0`$ for a win, loss and tie. The value is zero.

Draw $`k`$ independent targets with distribution $`p`$, allowing repeats. Fix a class of identical columns. Its rows are identical as well. If some class member $`x`$ beats all targets, there are two cases.

- If no target precedes $`x`$, the first member of the class also beats all targets. This has probability at most $`2^{-k}`$.
- Otherwise, let $`z`$ be the last target before $`x`$ in the vertex order. The first class member strictly after $`z`$ beats all targets, since it has the same row as $`x`$ and lies on the same side of each target. Given the sampled position whose value is $`z`$, this member is determined by that one sample. For each of the $`k`$ possible positions, condition only on its value. The probability that the resulting member exists and beats the other $`k-1`$ independent targets is at most $`2^{1-k}`$.

Taking a union bound over classes proves the claim, since a list of at most $`k`$ distinct targets has a common dominator.

## 2. A spanning lemma

Let $`X`$ be a nonempty subset of a binary vector space, $`W=\langle X\rangle`$, and $`Z\le W`$. There is a subset of $`X`$ whose span contains $`Z`$ and whose size is at most

```math
4(\dim W-\log |X|)+2\dim Z.
```

Start with $`H=\{0\}`$ and $`A=X+H`$. Whenever $`x\in X`$ satisfies $`|A\cup(A+x)|\ge 5|A|/4`$, retain $`x`$ and replace $`H`$ by $`H+\langle x\rangle`$. This replaces $`A`$ by that union. Since $`(5/4)^4\gt 2`$, at most $`4(\dim W-\log |X|)`$ elements are retained.

At termination the same failure to grow holds for translation by **every** element of $`A`$, by $`H`$-invariance. Thus for each $`a\in A`$ the symmetric difference of $`A`$ and $`A+a`$ has size less than $`|A|/2`$. By the triangle inequality, for $`u\in A+A`$ it has size less than $`|A|`$, giving

```math
|A\cap(A+u)|\gt |A|/2.
```

For any $`u,v\in A+A`$, the two intersections with $`A`$ therefore meet. It follows that $`u+v\in A+A`$. So $`A+A`$ is a subspace. It also contains $`A`$, since $`A`$ meets $`A+a`$ for every $`a\in A`$. Hence $`A+A=W`$. Each vector of a basis of $`Z`$ is a sum of two elements of $`X`$ and an element of $`H`$. Retain the two elements per basis vector in addition to those generating $`H`$.

## 3. Ruling out one side of a cut

Choose binary labels $`u_y`$ in dimension $`d`$ by taking the coordinates of column $`y`$ in a basis of the column space. Evaluation at row $`x`$ is a linear form giving $`B_{xy}`$. Append a final coordinate one to each label, obtaining $`v_y=(u_y,1)`$ in $`V=\mathbb F_2^{d+1}`$.

Take disjoint vertex sets $`L,R`$ with every vertex of $`L`$ earlier than every vertex of $`R`$. We will choose a set $`D`$ of at most

```math
4(d+1-\log |\{v_y:y\in R\}|)+3
```

targets such that no vertex of $`L\setminus D`$ beats all of $`D`$. Assume $`R`$ nonempty. The same reasoning in the reversed order works when $`L`$ is later. In either order, each $`x`$ has a linear form $`\varphi_x`$ that reads the reversal entries on all other labels. For the reversed order add the last coordinate to the original form. To beat a target $`y\ne x`$, one needs

```math
\varphi_x(v_y) = \begin{cases}
1 & \text{if } y \text{ precedes } x,
\\ 0 & \text{if } y \text{ follows } x.
\end{cases}
```

Put $`X=\{v_y:y\in R\}`$, $`W=\langle X\rangle`$, and $`r=\dim V-\dim W`$. Write $`p_y`$ for the image of $`v_y`$ in $`V/W`$.

Make two scans of $`L`$. In the forward scan retain a vertex if $`(p_y,1)`$ is independent of the previously retained vectors. In the backward scan retain a vertex if $`p_y`$ is independent of the vectors already retained in this backward scan. The union $`P`$ has size at most $`2r+1`$. Its projected labels span all projected labels of $`L`$. If their actual rank is $`b\le r`$, then $`|P|\le 2b+1`$. Consequently

```math
Z=W\cap\langle v_y:y\in P\rangle
\quad\text{has dimension at most } |P|-b\le r+1.
```

Use the spanning lemma to choose vertices $`Q\subseteq R`$ whose labels span a space containing $`Z`$. Take $`D=P\cup Q`$. Its size is at most

```math
2r+1+4(\dim W-\log|X|)+2(r+1)
=4(d+1-\log|X|)+3.
```

Suppose $`x\in L\setminus D`$ beats all targets. Its form vanishes on the labels from $`Q`$, hence on $`Z`$. It therefore induces a well-defined linear form on the span of the $`p_y`$ for $`y\in P`$. That form has value one on the retained earlier labels and zero on the retained later labels. Since the forward scan skipped $`x`$, the vector $`p_x`$ is a sum of **an odd number** of earlier retained projected labels. Since the backward scan skipped it too, $`p_x`$ is also a sum of later retained projected labels, possibly the empty sum. The induced form must take both values on $`p_x`$. This is impossible.

## 4. Conclusion

Take one representative per distinct label. Choose a median representative and put it in the dominating set. To dominate the vertices strictly before the median, use them as $`L`$ and take all vertices from the median onward as $`R`$. Then reverse the order and repeat for the vertices strictly after it. Each such $`R`$ has at least $`M/2`$ distinct labels. The union of the two target sets and the median has size at most

```math
1+2\big(4(d+2-\log M)+3\big)=8(d-\log M)+23.
```

Every vertex outside the union loses to a member. Finally, under $`S_k`$ we have $`\gamma\ge k+1`$ and $`\log M\ge k-\log(2k+1)`$ by Section 1. Substitution gives the rank bound.

This argument concerns ranks over the binary field of the **reversals from an order**. The tournament adjacency matrix itself has a different rank obstruction, discussed in [the source notes](README.md).

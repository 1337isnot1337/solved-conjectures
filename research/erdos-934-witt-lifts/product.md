# Independent field products have bounded multiplicity

[Question and context](README.md) · [Checks](review.md)

Let $`H`$ be a finite nonempty simple triangle-free $`b`$-regular graph, $`b\ge3`$. Replace each vertex by a fiber of $`a^2`$ points, with $`a\ge1`$. The fiber is a finite abelian group. For every edge $`e`$ choose

* an abelian group $`R`$ of order $`r\ge1`$,
* a list of finite fields $`K_1,\ldots,K_s`$ of orders $`q_1,\ldots,q_s`$, possibly an empty list,

with $`a=r\prod_{k=1}^s q_k`$. Put $`U=R\times\prod_k K_k`$. At each end of the edge choose affine coordinates in $`U\times U`$ by a group isomorphism and a translation. All these choices can vary with the incidence, subject to the two ends using the same $`R`$ and fields on a given edge. Write the two points as $`(x,y)`$ and $`(u,v)`$. Join them when

```math
y+v=B(x,u)=(0,x_1u_1,\ldots,x_su_s).
```

Here and below subscript zero denotes the $`R`$ coordinate. There are no other edges. Each point has $`a`$ neighbors across each incident edge. The new degree is $`ab`$ and every edge produces $`a^3`$ edges.

**Theorem.** Suppose the new graph has line graph diameter at most three and satisfies the following path condition. On each two-edge path in $`H`$ with distinct ends, every pair of points over its ends has exactly one common neighbor in the middle fiber. Then $`a`$ is bounded solely in terms of $`b`$.

More explicitly, for $`M=2b`$, there is an incidence with $`r\le M`$, all $`q_k\le M^8`$ and $`s\le 2 M^8\log M`$. Hence $`a\le M^{1+16M^8\log M}`$. In fact at least one endpoint of each edge has such an incidence.

## 1. Differences at one vertex and at opposite ends

At a vertex write $`V`$ for the group of its fiber. For an incidence $`i`$ the differences of points having a common neighbor across it form the set

```math
D_i=\{(x,y):y_0=0,\quad x_k=0\ \Longrightarrow\ y_k=0\quad(1\le k\le s)\}.
```

Indeed the condition is $`y=B(x,u)`$ for some $`u`$. It depends only on the difference, since the common neighbor's remaining coordinate can always be determined. In particular

```math
\rho_i=\frac{|D_i|}{a^2}
=\frac1{r_i}\prod_k(1-1/q_k+1/q_k^2).
\tag{1}
```

Distinct $`D_i`$ meet only at zero. Two different points sharing neighbors across two different incidences would give two lifts between those neighbors through the middle fiber. Write $`E=V\setminus\bigcup_i D_i`$ for the separated differences.

At an edge $`i`$ and one of its ends define the set of labels

```math
T_i=\bigcup_{(x,y)\in E}\{y-B(x,u):u\in U\}\subseteq U\setminus\{0\}.
```

The corresponding sets at the two ends are disjoint. To see this, let $`(x,y)`$ and $`(u,v)`$ be separated differences in the respective coordinates. Two edges with these differences between their respective endpoints exist if and only if

```math
y+v\in B(x,u)+B(x,U)+B(U,u)=B(x,U)+B(U,u).
```

This follows by subtracting the edge equations, with the first input on each side free. The sets of separated differences are closed under negation, so an intersection of the label sets would produce such edges. Their endpoints on either side have no common neighbor. Neither cross pair is adjacent, since that would give a common neighbor on the same side. No cross pair has a two-step path, by triangle-freeness of $`H`$. Thus the two edges would have line graph distance greater than three.

Since $`(x,y)\in E`$ always contributes $`y`$, we have $`|E|\le a|T_i|`$. The sum of the sizes of the two separated sets at the ends of an edge is therefore at most $`a(a-1)`$. At one endpoint at least half the group is covered by its $`D_i`$. Fix such a vertex and an incidence there with $`\rho_i\ge1/M`$. Its opposite end at this chosen incidence has the same density by (1).

## 2. Acyclicity for two incidences

We show that for any two distinct incidences $`i,j`$ at one vertex,

```math
q_k\le r_i r_j\qquad\text{for every field block of }i.
\tag{2}
```

Use linear coordinates on differences. The map $`V\to U_i\times U_j`$ given by $`(y_i,y_j)`$ is an isomorphism. Its kernel lies in $`D_i\cap D_j`$, and the orders agree. Thus every $`x`$ coordinate is a homomorphism of these two $`y`$ vectors. In particular the map from $`y_j`$ to $`x_i`$ at $`y_i=0`$ is an isomorphism, and likewise with the indices exchanged.

Set both zeroth inputs $`y_{i,0},y_{j,0}`$ to zero. Draw a directed graph on the field blocks of both incidences. Draw an arrow from block $`c`$ to block $`d`$ if the homomorphism from input $`y_c`$ to output $`x_d`$ is nonzero. This graph has no directed cycle, including a loop. Otherwise take a shortest one. Among its vertices only the cycle arrows can occur. Choose at each of them an input with nonzero image at its successor, and set all other inputs to zero. Then every nonzero $`y`$ block has a nonzero corresponding $`x`$ block. This would give a nonzero member of $`D_i\cap D_j`$.

Take a topological order with arrows pointing forward. Just before a block of $`i`$ of size $`q_k`$, let $`P_i,P_j`$ be the products of sizes of the earlier blocks on the two sides. The earlier outputs of $`i`$ together with this block are attained surjectively from $`y_j`$ alone. They depend only on its zeroth and earlier blocks. Thus $`P_i q_k\le r_j P_j`$. The earlier outputs of $`j`$ give $`P_j\le r_i P_i`$. Multiplication proves (2).

When $`r_i=1`$, the first block in this order must belong to $`i`$. Otherwise an $`x_j`$ field coordinate would vanish identically on the subgroup $`L_j=\{y_{j,0}=0\}`$, although these are independent coordinates in chart $`j`$. Consequently for some field block $`k`$ of $`i`$,

```math
D_j\subseteq L_j\subseteq\{x_{i,k}=0\}.
\tag{3}
```

Different $`j`$ must use different such blocks. The two subgroups $`\{y_j=0\}`$ for any two different incidences have order $`a`$ and trivial intersection, so they cannot both lie in a proper subgroup of $`V`$. This proves the assertion even if a choice in (3) is available in several ways.

## 3. A large block forces equal orders

Return to the chosen incidence with $`\rho_i\ge1/M`$. Write $`r=r_i`$ and suppress the incidence subscript in its coordinates. We have $`r\le M`$. Suppose some field block has order exceeding $`M^8`$ and write $`Q`$ for the largest order. By (1) and (2), at **either end** the sum of the other densities is at most $`(b-1)r/Q`$. Also

```math
P=\prod_k(1-1/q_k)\ge M^{-3}.
```

Indeed $`(1-z+z^2)^3\le 1-z`$ for $`0\le z\le1/2`$, as follows from $`1-z+z^2\le 1-z/2`$ and $`(1-z/2)^3\le1-z`$ in this range.

If $`r\gt1`$, fix $`y_0`$ at any nonzero value and require all the field inputs $`x_k`$ to be nonzero. This part of the group, of density $`P/r\ge M^{-4}`$, misses $`D_i`$ and cannot be covered by the other incidences. At each end a separated difference there contributes **all** labels with that fixed zeroth coordinate. This violates disjointness. Hence $`r=1`$.

For a block $`k`$ and nonzero $`t\in K_k`$ consider the set

```math
C_k(t)=\{x_k=0,\ y_k=t,\ x_\ell\ne0\text{ for every }\ell\ne k\}.
```

It misses $`D_i`$ and has density at least $`P/q_k^2`$. If $`q_k\le M^2`$ this is at least $`M^{-7}`$, more than $`(b-1)/Q`$. Again both ends would have separated differences in this set, each contributing every label with coordinate $`k`$ equal to $`t`$. We conclude that all $`q_k\gt M^2`$.

For each $`k`$ at least one end fully covers $`C_k(t)`$ for at least half the nonzero $`t`$, since the two sets of missed values are disjoint. By (3), at that end only an incidence assigned block $`k`$ could cover any of these points. Every block therefore occurs among the assignments at one end or the other.

At a given end assign one block as in (3) to each of the $`b-1`$ other incidences. These are distinct, so $`s\ge b-1`$. If $`s\gt b-1`$, a block at each end is unassigned. Pick any nonzero value in each unassigned block, the same value if it is the same block. The two resulting label sets intersect, a contradiction. Thus $`s=b-1`$. Moreover, if either end misses points of some $`C_k(t)`$, the opposite end must fully cover every $`C_\ell(u)`$ for $`\ell\ne k`$. In particular there is a block fully covered for **all** nonzero values at some end, since $`s\ge2`$.

For any $`k`$ use the end covering at least half the nonzero values. Let $`j`$ be its unique incidence assigned to $`k`$. The covered sets $`C_k(t)`$ generate the entire subgroup $`\{x_k=0\}`$. Indeed the unrestricted coordinates are free, and differences of nonzero elements in a field of order greater than two fill the field. The selected $`t`$ generate the additive group of $`K_k`$ since any proper subgroup contains at most $`q_k/2-1`$ nonzero elements. By (3) we have

```math
L_j=\{x_k=0\},\qquad q_k=r_j\ge Q.
```

The inequality uses (2). Hence all field orders of $`i`$ are the same, say $`q=Q`$. For each such $`j`$ all its field orders are at most $`q`$ by (2) with the roles reversed.

## 4. One fully covered block is impossible

We use an elementary fact about subgroups. Suppose $`W`$ is a finite abelian group with $`s`$ independent, uniform coordinate homomorphisms $`w_1,\ldots,w_s`$ of order $`q`$ (their joint map is surjective). Let $`A`$ be a subgroup of index $`t\le q`$. If none of the $`w_\ell`$ vanish identically on $`A`$, then on a uniform element of $`A`$ the probability that at least one vanishes is at most

```math
\begin{cases}
s/\sqrt q &\text{if }t\le\sqrt q,
\\ 1/2+(s-1)/\sqrt q &\text{otherwise}.
\end{cases}
```

Indeed, putting $`g_\ell=|w_\ell(A)|`$, the image of $`A`$ in the coordinate product has index at most $`t`$, so $`\prod_\ell(q/g_\ell)\le t`$. At most one $`g_\ell`$ can be less than $`\sqrt q`$, and none can be that small in the first case. Use the union bound. This fact will also be used for a shorter list of coordinates.

Fix $`k`$ and an end fully covering every $`C_k(t)`$ for $`t\ne0`$, with assigned incidence $`j`$. On $`W=L_j=\{x_k=0\}`$ put

```math
(w_1,\ldots,w_s)=(y_k,(x_\ell)_{\ell\ne k})
```

in any fixed order. Every point with all $`w`$ coordinates nonzero belongs to $`D_j`$. Write $`\alpha,\beta`$ for the input and output coordinates $`x',y'`$ of any field block of $`j`$ of order $`t\le q`$. On $`A=\ker\alpha`$ in $`W`$, either some $`w`$ coordinate vanishes or $`\beta=0`$. The latter has probability $`1/t`$ by independence in chart $`j`$. If none of the $`w`$ vanish identically on $`A`$, the preceding bound plus $`1/t`$ is strictly less than one in both cases, since $`\sqrt q\gt 2b`$ and $`s=b-1`$. Thus $`A\subseteq\ker w_\ell`$ for some $`\ell`$. Comparison of indices gives $`t=q`$ and equality of the kernels.

It follows that $`j`$ has exactly $`s-1`$ field blocks, since $`a=q^s`$ and $`r_j=q`$. Their input kernels match distinct $`w`$ kernels by independence. They cannot omit $`y_k`$. Otherwise a point with $`y=0`$, $`x_k=0`$ and every other $`x_\ell`$ nonzero lies in both $`D_i`$ and $`D_j`$. Let $`x_p`$ be the omitted coordinate, $`p\ne k`$.

Take the $`j`$ block whose input kernel matches that of $`y_k`$ and let $`\beta`$ be its output. On $`W_0=W\cap\{y_k=0\}`$ the map $`\beta`$ is still surjective. If $`\beta=0`$ there with all $`x_\ell\ne0`$ for $`\ell\ne k`$, the point belongs to both $`D_i`$ and $`D_j`$. Thus the kernel of $`\beta`$ on $`W_0`$ is covered by the zeros of those $`s-1`$ independent $`x`$ coordinates. The subgroup bound with index $`q`$ forces this kernel to equal the kernel of one such coordinate on $`W_0`$. It can only be $`x_p`$, since the other ones already correspond to inputs independent of $`\beta`$ on $`W_0`$.

If $`s\ge3`$, take $`y=0`$, $`x_p=x_k=0`$ and all remaining inputs nonzero. This gives a nonzero element of both $`D_i`$ and $`D_j`$.

For $`s=2`$ the preceding kernel equality puts the entire subgroup $`\{x=0\}`$ in $`D_j`$. Indeed the only active block of $`j`$ imposes a condition only when $`y_k=0`$, and then $`x_p=0`$ gives $`\beta=0`$. Let $`j'`$ be the other incidence assigned to $`p`$. Both $`\{y_{j'}=0\}`$ and $`\{x=0\}`$ have order $`q^2`$ and lie in $`\{x_p=0\}`$ of order $`q^3`$. Their intersection has order at least $`q`$, again contradicting disjointness off zero.

This finishes the contradiction for $`Q\gt M^8`$. Finally every factor in (1) is now at most $`1-1/(2M^8)`$, so

```math
1/M\le\rho_i\le\exp(-s/(2 M^8)).
```

Together with $`r\le M`$ this proves the stated bound, including the case of no field blocks.

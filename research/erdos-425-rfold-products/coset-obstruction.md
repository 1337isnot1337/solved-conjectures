# Four-edge trades in the sum-product construction

A restriction on the counterexample route in the [even-order reduction](even-reduction.md) for [#1163](https://github.com/1337isnot1337/solved-conjectures/issues/1163). This result concerns one algebraic family. It does not prove the desired upper bound for all triple systems.

Over a finite field of size $`q`$, take any subset of the triples

```math
(x,x+w,xw),\qquad x,w\in\mathbb F_q^\times.
```

These are the triples in [Gishboliner and Shapira, Construction 2.1](https://www.math.tau.ac.il/~asafico/grid.pdf). Their Lemma 2.2 rules out the three-by-three grid. Taking $`x`$ in the squares and $`w`$ in the nonsquares in odd characteristic makes the system linear. At order four, a different obstruction occurs.

Let $`H`$ be a multiplicative subgroup of index $`m`$. Write $`Z_x`$ for the set of third coordinates retained in row $`x`$. The unique edge with prescribed first and third coordinates $`x,z`$ has second coordinate $`x+z/x`$.

**Theorem.** Suppose $`m\le q^{1/8}/2`$ and there are no two disjoint families of four edges with the same degree at every vertex. For each coset $`T`$ of $`H`$ the set

```math
B_T=\{x:T\subseteq Z_x\}
```

has distinct sums of pairs of different elements. In particular, $`|B_T|\le 2\sqrt q`$. All the full cosets in the rows together account for at most $`2q^{3/2}`$ edges, even when the choice of cosets varies between rows.

**Consequence for arbitrary index.** If in each row $`w`$ runs over one whole coset of the same subgroup or the row is empty, a system avoiding four-edge trades has at most $`2q^{15/8}`$ edges. For small index apply the theorem, since multiplication by $`x`$ maps cosets to cosets. For larger index the row size itself is less than $`2q^{7/8}`$. This rules out the power gain sought in the [prime substitution](even-reduction.md#what-remains-at-order-four) throughout this family.

## Turning an additive collision into eight edges

Suppose four distinct elements $`(x_1,x_2,x_3,x_4)=(a,b,c,d)`$ of $`B_T`$ satisfy $`a+c=b+d=s`$. Subscripts below are cyclic modulo four. Set

```math
(\lambda_1,\lambda_2,\lambda_3,\lambda_4)
=\left(1,\frac db,\frac{ad}{bc},\frac ac\right),
\qquad y_i=s+\lambda_i h,\qquad z_i=x_i(y_i-x_i).
```

Then $`x_{i+1}\lambda_{i+1}=x_{i-1}\lambda_i`$. Also $`s=x_{i-1}+x_{i+1}`$. Thus

```math
x_{i-1}(y_i-x_{i-1})
=x_{i-1}x_{i+1}+x_{i-1}\lambda_i h
=z_{i+1}.
```

If $`h\ne0`$ and every $`z_i\in T`$, we have a trade with sides

```math
\{(x_i,y_i,z_i):1\le i\le4\},\qquad
\{(x_{i-1},y_i,z_{i+1}):1\le i\le4\}.
```

The coordinate multisets agree. Each side uses each row once. The entries in a common row use $`y_i`$ and $`y_{i+1}`$, which differ since $`x_{i-1}\ne x_{i+1}`$ and $`h\ne0`$.

## Finding a common parameter

The four $`z_i`$ are affine linear functions of $`h`$ with nonzero slopes. Their roots, in order, are

```math
-c,\qquad -b,\qquad -bc/d,\qquad -bc/a .
```

They are pairwise distinct by the assumptions on $`a,b,c,d`$. The number of acceptable parameters is at least

```math
q/m^4-3\sqrt q-5. \tag{1}
```

Indeed write $`T=tH`$, take a character $`\chi`$ of order $`m`$, and away from zero expand each indicator as $`m^{-1}\sum_{j=0}^{m-1}\chi^j(z_i/t)`$. Exclude the four roots and zero. The all-zero character tuple contributes $`(q-5)/m^4`$. For any other tuple the product of the four linear factors raised to the four character exponents is not an $`m`$-th power, because its positive root multiplicities are strictly below $`m`$. The [multiplicative Weil bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) gives absolute value at most $`3\sqrt q`$ for the complete sum. Omitting five parameters costs at most five more. Averaging gives (1), including the trivial-index case where only the constant term is present. The index hypothesis gives $`q/m^4\ge16\sqrt q`$, so (1) is positive.

Distinct unordered pairs of different elements with the same sum would be disjoint by cancellation, hence would give the forbidden trade. Therefore $`\binom{|B_T|}{2}\le q`$, which yields the stated bound for $`q\ge 2`$. Summing $`|T||B_T|`$ over the cosets proves the theorem.

## Many trades in the original quadratic-residue example

For odd $`q`$ take $`H`$ to be the squares, $`T`$ the nonsquares and $`x\in H`$. Then $`B_T=H`$. There are $`\gg q^3`$ ordered choices of distinct $`a,b,c,d`$ with the required sum for all large $`q`$. Indeed Cauchy–Schwarz gives at least $`|H|^4/q`$ solutions and any prescribed equality of two variables leaves at most $`q^2`$ choices. Each quadruple admits $`\gg q`$ parameters by (1). An ordered positive side recovers the quadruple and $`h=y_1-s`$, so at most $`2\cdot 4!`$ representations give one unordered pair of four-edge sides. Conversely, fixing an edge in any one of the eight positions fixes one row, leaves at most $`q^2`$ choices for the quadruple, then fixes $`h`$ from the second coordinate. A greedy packing therefore gives $`\gg q^2`$ edge-disjoint trades. Deleting $`o(q^2)`$ edges cannot remove them all.

[Reproducible finite checks](check_trades.py) compare the parameterization with direct product collisions, including a cube with repeated vertex labels. They are not used to deduce the asymptotic estimates. The argument is a research draft without Lean verification or independent review.

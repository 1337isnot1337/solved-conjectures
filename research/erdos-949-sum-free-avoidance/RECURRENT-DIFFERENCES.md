# Repeated differences at a singular continuum

Partial result for [Erdős 949](https://www.erdosproblems.com/949), 12 December 2026. The question in [Section 6 of the original paper, scan page 15](https://old.renyi.hu/~p_erdos/1977-27.pdf#page=15) asks for a continuum-sized set $A$ of reals such that $`A\cup(A+A)`$ misses a given sum-free set $S$. All sums here include repetitions. The general case remains open.

## A sufficient condition with no common cardinal bound

Let $V$ be a rational vector space of singular cardinality $`\kappa`$ with $`\mu=\mathop{\mathrm{cf}}(\kappa)\gt\aleph_0`$. The cofinality assumption holds for the continuum by König's theorem. Suppose $`S\subset V`$ is sum-free. Call $A$ **admissible** if $`S\cap(A\cup(A+A))=\varnothing`$.

**Theorem 1.** Suppose that for some rational subspace $W$ of dimension $`\kappa`$ and some $`H\subseteq W`$ of size below $`\kappa`$,

```math
\lvert S\cap W\cap (S+d)\rvert\lt\kappa
\qquad(d\in W\setminus H).
```

Then $W$ contains an admissible set of size $`\kappa`$.

In particular, take $W=V$. The multiplicities for different displacements may be unbounded below $`\kappa`$. This removes the uniformity assumption in the [thin-intersection result](THIN-INTERSECTIONS.md) for these vector spaces. The proof uses the [regular-cardinal result](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md) to supply the smaller admissible sets. For a general graph, small codegrees alone would not suffice at a singular cardinal.

We prove a stronger statement allowing even $`\kappa`$ many exceptional displacements.

## A necessary configuration that survives repeated deletion

Work in $W$ and replace $S$ by $`S\cap W`$. For $`R\subseteq S`$ let $D(R)$ consist of the nonzero $`d\in W`$ for which there are $`\kappa`$ distinct points $b$ such that

```math
b,\ b+d\in R,\qquad b+t d\in S
\quad\text{for every dyadic rational }0\le t\le 1.
```

The two endpoints must lie in $R$. The intermediate points need only lie in the original forbidden set. In particular each $`d\in D(R)`$ has $`\kappa`$ representations as a difference in $R$.

**Theorem 2.** If there is no admissible set of size $`\kappa`$ in $W$, there is a nonempty $`R\subseteq S`$ with the following property. For every $`r\in R`$ there is a fixed $`d\in D(R)`$ and there are $`\kappa`$ distinct $v$ satisfying

```math
v,\ v+d\in R,\qquad v-r,\ v+d-r\in D(R).
```

One may also require $`v+td\in S`$ for all dyadic $`t\in[0,1]`$ for each of these $v$.

In particular every $`r\in R`$ has $`\kappa`$ neighbors $`v\in R`$ with $`v-r\in D(R)`$. This proves Theorem 1 because there $`D(R)\subseteq H`$.

Here is another way to use the criterion. Starting at $S$, delete points failing the condition of Theorem 2 in the current set, recomputing the endpoint set and $D$ after the deletions. Intersect at limit stages. One can also use the weaker test of having $`\kappa`$ neighbors. If either process empties the set, the desired $A$ exists. Indeed $D$ is monotone and the **same** $R$ survives every stage by transfinite induction. The proof below constructs it directly, without a bound on the number of deletion stages.

## Proof

Choose uncountable regular cardinals $`\lambda_i`$ strictly increasing and cofinal in $`\kappa`$, indexed by $`i\lt\mu`$. Choose independent subspaces $`W_i`$ of $W$ of dimensions $`\lambda_i`$, by partitioning part of a basis. By the regular-cardinal theorem there are admissible $`B_i\subseteq W_i\setminus\{0\}`$ of size $`\lambda_i`$. Removing zero has no effect on these cardinalities. Write $`T=\bigcup_i B_i`$. Say that $`X\subseteq T`$ is large if

```math
\sup_{i\lt\mu}\lvert X\cap B_i\rvert=\kappa.
```

Removing a set of cardinality below $`\kappa`$ from a large set leaves a large set. A finite union of sets that are not large is not large.

First we recall the key implication of the [block gluing argument](SINGULAR-BLOCKS.md). If $X$ is large, then the set of $`x\in X`$ for which $`X\cap(S-x)`$ is large is itself large. Here are the details to clarify the singular-cardinal step.

Suppose initially there is no such $x$, and put $`b(x)=\sup_i\lvert B_i\cap X\cap(S-x)\rvert\lt\kappa`$. At stage $`j\lt\mu`$ we have previously chosen fewer than $`\mu`$ blocks of sizes below $`\kappa`$, with the values of $b$ bounded below $`\kappa`$ on each block. Both the cardinality of their union $P$ and the supremum of $b$ on $P$ are below $`\kappa`$ by cofinality. Take an infinite cardinal $`\rho\lt\kappa`$ bounding both, $`\lambda_j`$ and $`\mu`$. Choose $i$ with $`\lvert B_i\cap X\rvert\gt\rho`$. Removing $P$ and every $`S-x`$ with $`x\in P`$ costs at most $`\rho+\rho^2=\rho`$ points in this block. Take $`\rho^+`$ remaining points. Since $`\kappa`$ is singular, $`\rho^+\lt\kappa`$. Partition those points according to the first $`\lambda_k`$ above their $b$ value. One part has size $`\rho^+`$, by regularity and $`\mu\lt\rho^+`$. Use it as the new block. Its own sums avoid $S$ because it lies in $B_i$, and the deletions protect all earlier blocks. The final union would be admissible of size $`\kappa`$.

If the set of such $x$ merely fails to be large, remove it and apply the preceding argument to what remains. This proves the implication.

For a finite subset $F$ of $T$ write

```math
X_F=T\cap\bigcap_{x\in F}(S-x).
```

Keep those $F$ for which $X_F$ is large and $`x+y\in S`$ for all distinct $`x,y\in F`$. The empty set qualifies. Every subset of a kept set qualifies. Most importantly, every kept set $F$ has a large set of extensions $z$ for which $`F\cup\{z\}`$ is kept. Apply the implication just proved to $X_F$. The point $z$ is new since $`2x\notin S`$ for $`x\in F`$.

Define one set of endpoints

```math
R=\{x+y:\{x,y\}\text{ is a kept pair of distinct points}\}.
```

It is nonempty by two successive extensions. Every kept pair $`\{x,y\}`$ satisfies $`x-y\in D(R)`$. In fact it has $`\kappa`$ distinct extensions $z$, and $`z+y,z+x\in R`$ by taking subsets of the resulting triple. For each fixed nonzero $h$ the set

```math
E_h=\{u\notin S:u-h,u+h\in S\}
```

is admissible since $`u+u'=(u-h)+(u'+h)`$. Its size is below $`\kappa`$. For $`d=x-y`$, a first failure of dyadic interpolation from $`z+y`$ to $`z+x`$ would have

```math
z+y+k d/2^n\in E_{d/2^n}
\qquad(n\ge 1,\ 0\lt k\lt 2^n,\ k\text{ odd}).
```

These countably many exclusions cost fewer than $`\kappa`$ extensions by the cofinality assumption. The remaining extensions prove the assertion about $D(R)$.

Finally take any $`r=x+y\in R`$ with the indicated kept pair. Use $`d=x-y`$ and for each remaining $z$ take $`v=z+y`$. Then $`v+d=z+x`$. The differences $`v-r=z-x`$ and $`v+d-r=z-y`$ belong to $D(R)$ by the assertion for the other two pairs of the kept triple. This proves Theorem 2.

## Two examples distinguishing the hypotheses

Here are tests of the difference conditions. Both have simple witnesses from a linear functional.

First take a rational basis of vectors $`t_{i,j}`$ and $`e_{i,j,a}`$ for $`i\lt\mu`$, $`j\lt\kappa`$ and $`a\lt\lambda_i`$. There are $`\kappa`$ basis elements. Include just $`e_{i,j,a}`$ and $`e_{i,j,a}+t_{i,j}`$ in $S$ for each triple. The linear functional sending each $e$ to $1$ and each $t$ to $0$ proves sum-freeness. The displacement $`t_{i,j}`$ has exactly $`\lambda_i`$ representations. A nonzero difference involving two different $e$ coordinates has at most four, since those coordinates determine the ordered pair of triples. These and the negatives of the displayed displacements exhaust all nonzero differences. Hence Theorem 1 applies. No exceptional set of size below $`\kappa`$ can restore a uniform smaller bound, since for every $i$ there are $`\kappa`$ choices of $j$.

Next take a basis $`t_j,e_{j,a}`$ with $`j,a\lt\kappa`$ and let $S$ consist of all $`e_{j,a}+qt_j`$ for dyadic $`q\in[0,1]`$. The same functional works. Now every $t_j$ belongs to $D(S)$. Yet each $`r\in S`$ has only countably many neighbors in $S$ under the test $`v-r\in D(S)`$. Indeed, a difference involving two distinct $e$ coordinates has only countably many representations, so $v$ must use the same $e$ coordinate as $r$. The weaker deletion test empties $S$ in a single round. This separates the two tests on the original space $W=V$.

## A version for specified subspaces

The $W_i$ above can be prescribed in advance, provided their sum is direct and their dimensions have the specified sizes. Every kept pair uses **different** blocks because each $B_i$ is admissible. Hence the deletion test can start from the smaller set

```math
S\cap\bigcup_{i\ne j}
\big((W_i\setminus\{0\})+(W_j\setminus\{0\})\big).
```

For example, suppose that for each $i$ there are fewer than $`\mu`$ other indices $j$ for which any $`d\in (W_i\setminus\{0\})-(W_j\setminus\{0\})`$ has $`\kappa`$ representations as a difference in $S$. Then the answer is affirmative. Otherwise take a kept pair with one endpoint $`x\in W_i`$. Its extensions $z$ must belong to the indicated exceptional blocks since $`z-x\in D(R)`$. Fewer than $`\mu`$ blocks have union of size below $`\kappa`$, a contradiction. This test puts no multiplicity restriction on directions internal to the individual subspaces.

These criteria leave open sets with a surviving configuration in every such choice of subspaces. No converse or solution of the remaining case is asserted. See the [source audit](SINGULAR-AUDIT.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/950#issuecomment-7648233018).

# The three-quarters bound with local scores

**Partial answer to [Erdős 644](https://www.erdosproblems.com/644) for sample size seven.** An arbitrary number of blocks may have unrelated rules on their subsets. A few additive inequalities couple the blocks. The error in the bound depends only on the total size of a short list of large blocks.

## Theorem

Let $`\mathcal H`$ be a finite family of nonempty sets of size at most $`k`$ on a finite set $`V`$. Write $`\tau`$ for its transversal number. Suppose that each subfamily of at most seven members can be hit by at most two points.

Partition $`V`$ into blocks $`V_i`$. Each subset $`X\subseteq V_i`$ has a score $`f_i(X)\in\mathbb R_{\ge0}^d`$, with $`f_i(\varnothing)=0`$ and $`d\ge1`$. Fix a threshold vector $`b\in\mathbb R^d`$. Assume that for every $`U\subseteq V`$,

```math
 U\text{ contains a member of }\mathcal H
 \quad\Longleftrightarrow\quad
 \exists\,(X_i)_i,\quad X_i\subseteq U\cap V_i\text{ for all }i,\quad
 \sum_i f_i(X_i)\ge b .
```

All vector inequalities are coordinatewise. Neither monotonicity of scores nor an upper bound on them is needed. Let $`B(a)`$ be the total size of the $`a`$ largest blocks, counting all blocks if fewer exist. Then

```math
 \boxed{\displaystyle
 \tau\le \frac{3k}{4}+ B\!\left(7d\left\lceil\frac{7d}{4}\right\rceil+1\right).}
```

In particular the upper bound is $`(3/4+o(1))k`$ whenever $`d^2\max_i|V_i|=o(k)`$. Even with $`d=1`$ the leading coefficient is sharp. Take all $`k`$-subsets of $`\lceil7k/4\rceil-1`$ points, singleton blocks with cardinality scores and threshold $`k`$. The transversal number is $`\lceil7k/4\rceil-k`$. If seven sets, allowing repetitions, have no two-point transversal, each point is omitted by at least three of the seven. Indeed any two members intersect, so a point missed by at most two members could be supplemented by a point hitting both of them. Thus each point is used at most four times, impossible with $`7k`$ incidences.

For another example, equip each block with an arbitrary hereditary family containing the empty set. Take all $`k`$-sets whose traces belong to these families in every block. A single score suffices, the maximum size of a permitted subset of the input in that block. The threshold is $`k`$ since one may trim local choices. This proves the bound with the sum of the fifteen largest block sizes as error. No exchange axiom is required.

## Seven slots

Index the slots by $`a\in\mathbb F_2^3\setminus\{0\}`$. In each block choose an ordered basis $`v_1,v_2,v_3`$ of $`\mathbb F_2^3`$ and three pairwise disjoint subsets $`E_1,E_2,E_3`$ of the block. Give slot $`a`$ the set $`E_h`$ for the **first** $`h`$ with $`a\cdot v_h=1`$. This gives four, two and one copies respectively. Both the basis and the sets may vary across blocks.

If each slot achieves total score at least $`b`$, each union of assigned sets contains a member. Each used point belongs only to slots $`a`$ with $`a\cdot v=1`$ for some fixed nonzero $`v`$ depending on the point. Unused points can be assigned arbitrary nonzero vectors. For any two points there is a nonzero $`a`$ orthogonal to both their vectors. Its slot misses both points. This contradicts the local property, even if some chosen members coincide.

We first allow a probability distribution over these choices in each block and impose the score inequalities in expectation for every slot. We then select actual choices using a reserve of blocks.

## Fractional assertion

Work on any nonempty collection $`I`$ of blocks, with largest size $`m`$. Suppose deletion of any $`T`$ or fewer points from their union leaves local choices attaining $`b`$ with total size at most $`k`$. If $`T`$ is a nonnegative integer with

```math
 T+1\ge 3k/4 + m ,
```

then distributions as above exist.

The attainable expected score arrays form a compact convex set in $`\mathbb R^{7d}`$. If it misses the translated positive orthant with corner $`(b,\ldots,b)`$, strict separation gives weights $`\lambda_a\in\mathbb R_{\ge0}^d`$ for which every array has weighted sum strictly below $`\sum_a\lambda_a\cdot b`$. Nonnegativity follows from the unbounded positive directions of that orthant.

Put $`\lambda=\tfrac17\sum_a\lambda_a`$ and $`u_i(X)=\lambda\cdot f_i(X)`$. We construct local choices giving at least the separating threshold. For a price $`p\ge0`$ define

```math
 D_i(p)=
 \min_{S\subseteq V_i}
 \left[
 p|S|+\max_{X\subseteq V_i\setminus S}
 \left(u_i(X)-\tfrac34p|X|\right)
 \right].
```

### Choosing a common price

There is a price satisfying

```math
 \sum_{i\in I}D_i(p)\ge\lambda\cdot b .
```

Take one minimizing deletion set per block. At $`p=0`$, if some such tuple deletes at most $`T`$ points, the remaining choices from the hypothesis prove the inequality. Otherwise all minimizing tuples delete more than $`T`$ points. For sufficiently high prices the unique minimizing deletion in every block is empty. Indeed the inner maximum is then zero for every deletion set.

Take the first price at which a minimizing tuple deletes at most $`T`$ points. The set of prices for which a fixed tuple minimizes is closed by continuity and there are finitely many tuples. Thus the first price is attained, is positive and also has a minimizing tuple deleting more than $`T`$ points, by taking a constant subsequence from below. Switch from the latter tuple to the former one block at a time. Every intermediate tuple still minimizes by separability. At the first crossing the total deletion size $`s`$ satisfies

```math
 T-m+1\le s\le T .
```

Use the surviving choices of total size at most $`k`$ attaining $`b`$ in the inner maxima. They give

```math
 \sum_{i\in I}D_i(p)\ge p s+\lambda\cdot b-\tfrac34pk\ge\lambda\cdot b .
```

### Using the price

Within a block suppress $`i`$ and write $`D=D_i(p)`$. Starting with $`S=\varnothing`$, successively choose $`E_h`$ attaining the inner maximum and then put it into the deleted set $`S`$ for the next choice. With $`e_h=|E_h|`$, each step satisfies

```math
 u(E_h)\ge D+\tfrac34p e_h-p\sum_{j\lt h}e_j .
```

The multiplicities of the seven slots give

```math
 4u(E_1)+2u(E_2)+u(E_3)
 \ge 7D+p\left(\tfrac12 e_2+\tfrac34 e_3\right)\ge7D .
```

The coefficient of $`e_1`$ vanishes because $`4\cdot(3/4)=2+1`$. A uniform ordered basis makes each slot receive the three choices with probabilities $`4/7,2/7,1/7`$, by transitivity on the seven nonzero linear functionals. Hence the expected sum weighted by the original $`\lambda_a`$ in the block equals the left side above. Summing gives at least $`7\lambda\cdot b`$, a contradiction to separation.

## Rounding without a bound on scores

Suppose the theorem fails. Write $`q=7d`$ and $`h=7\lceil q/4\rceil`$. Reserve $`h`$ blocks for each coordinate in turn. For coordinate $`j`$ take the $`h`$ still available blocks with greatest values of $`M_{ij}=\max_X f_i(X)_j`$. More than $`dh+1`$ blocks must exist since $`\tau\le |V|`$. Write $`R`$ for the number of reserved points, $`I`$ for the remaining blocks and $`m`$ for their largest size. Then

```math
 R+m\le B(dh+1),\qquad T=\tau-1-R,\qquad T+1\ge3k/4+m .
```

Deleting all reserves and any further $`T`$ or fewer points leaves a member of $`\mathcal H`$. Applying the score description to that member yields the required choices of total size at most $`k`$ on the remaining blocks. Here we used the zero score of empty selections on the reserves.

Take an extreme point of the polytope of feasible distributions there. At most $`q`$ blocks mix more than one choice. Indeed, there is one normalization per block and at most $`q`$ tight score constraints. More positive variables than the sum of these counts would give a nonzero perturbation in their joint nullspace, feasible in both directions for a sufficiently small step. Retain the deterministic choices and give all slots the empty set on every mixed block. In a slot the loss in coordinate $`j`$ is at most $`q\max_{i\in I}M_{ij}`$.

Divide the $`h`$ blocks reserved for $`j`$ into groups of seven. In a group use each nonzero vector once as first basis vector, extending it arbitrarily to a basis. In each block use a maximizing subset for $`j`$ as $`E_1`$ and take the other two sets empty. Each slot receives a maximizing subset in four blocks per group. Each such block contributes at least $`\max_{i\in I}M_{ij}`$, and scores in other coordinates are nonnegative. This restores every deficit since $`4h/7\ge q`$. The seven slots give the forbidden subfamily, proving the theorem.

## Scope

The unrestricted problem permits interactions between arbitrarily large groups of points. The proof gives no small-block representation of an arbitrary family. Its contrapositive requires any family exceeding the proposed leading constant by a fixed positive fraction of $`k`$ to have large blocks or many simultaneous inequalities in every such representation. [Source comparison and checks](audit.md)

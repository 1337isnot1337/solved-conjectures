# One unaligned position and the matching argument

We treat the first case in the [projection estimates](projections.md). Recall that $`\delta=\lambda/r\le1/(r+1)`$ and $`a=1-\delta`$. The set functions $`d_i`$ are nondecreasing, supermodular, zero on the empty set and equal to $`\lambda`$ on the full set of positions. Every singleton in every R has value zero. Some singleton in A has positive value.

Choose one position in each input as a row y and order the remaining positions as columns 1 through $`r-1`$. A subset S of columns refers to the corresponding positions in each input. We shall arrange that for every input i and every **nonempty** set of b columns S,
```math
 b+1-d_i(S\cup\{y\})-\sum_{\ell\ne i}d_\ell(S)>a.
 \tag{1}
```
We also require the actual row degrees in the selected subfamily of A to be at most $`m/h`$.

## Finding the rows

Call a set T of $`b+1`$ positions an obstruction in i if, for $`b\ge1`$,
```math
 d_i(T)-M_i(b)\ge\delta+D_b.
 \tag{2}
```
For a singleton use $`d_i(T)\ge\delta`$ as the criterion. Failure of (1) implies (2) for $`T=S\cup\{y\}`$, by using the maxima in the other inputs. From the projection bound,
```math
 \delta+D_b\ge\delta+\gamma_b\ge (b+1)\delta.
 \tag{3}
```
In fact for $`1\le b\le r-1`$ one has $`1-\lambda/b\ge b\delta`$ since $`b+r/b\le r+1`$. For $`2\le b\le r-1`$ one also has $`2-b\lambda/(b-1)\ge b\delta`$ since $`(b-1)+r/(b-1)\le r+1`$. Equality in the final inequality of (3) requires $`k=r`$ and $`b=1`$ or $`b=2`$.

If some position belongs to no obstruction, take it as row. It satisfies (1) in every column order. Its actual degree in the tuples satisfying the profile bounds is at most $`m/h`$ for any sufficiently small fixed tolerance, since its singleton value is strictly less than $`\delta`$.

Suppose instead that obstructions cover all positions of an input. Start with any obstruction and adjoin others successively as long as they add a position. Adding T to the union U so far increases its weight by at least
```math
 d_i(T)-d_i(T\cap U)\ge |T|\delta
```
by supermodularity and (2)–(3). Since the total weight is exactly $`r\delta`$, every such procedure uses disjoint sets with equality in each step. In particular distinct obstructions are disjoint. If two unequal ones overlapped we could start with one that does not contain the other, then adjoin the other. Moreover, taking any nonsingleton obstruction first shows $`M_i(|T|-1)=0`$ and $`d_i(T)=|T|\delta`$.

In A the positive singleton precludes all nonsingleton obstructions in this situation. So every position is a singleton obstruction and we may choose the originally designated position 1 with its actual degree bound. In an R whose obstructions cover all positions, the partition is into pairs or into triples, and $`k=r`$. The two sizes cannot coexist since a triple would imply $`M_i(2)=0`$ and a pair has weight $`2\delta`$.

## The column orders at equality

All rows can now be fixed. For a system partitioned into pairs or triples choose any row. Each has only one nonsingleton obstruction containing that row. We choose the column order to avoid equality in (1) there. Fix the column order of A and of each system that needs no adjustment.

For a partition into pairs, place the mate of the row in a column whose singleton in A has weight strictly smaller than $`\lambda`$. Such a column exists because the sum of all singleton weights in A is at most $`\lambda`$ and there are at least three columns. The other R singletons have weight zero. Hence the left side of (1) for this pair exceeds
```math
 2-2\delta-\lambda=1-\delta ,
```
using $`\lambda=1-\delta`$ when $`k=r`$. Fix all these orders.

For a partition into triples, place the two mates of the row on a pair of columns S minimizing the sum of $`d_\ell(S)`$ over the other inputs. The unfixed systems have zero weight on every pair, so the choices do not interfere. The average of this sum over pairs is at most
```math
 \frac{2\lambda}{r-1}+(r-2)\frac{\lambda}{r-2}\lt 2\lambda .
```
Indeed on the $`r-1`$ columns of A, the mean weight on pairs is at most $`2\lambda/(r-1)`$. On the columns of any R, the mean is at most $`\lambda/(r-2)`$ because the singleton weights vanish. To see both inequalities, expose a random ordering of the columns. The average increments along its prefixes are nondecreasing by supermodularity, comparing two consecutive positions by exchangeability. Their sum is at most $`\lambda`$. We conclude that the left side of (1) for this triple exceeds $`3-3\delta-2\lambda=1-\delta`$. This finishes the choices.

## Counting compatible rows

Restrict each partite input to the tuples in [the profile neighbourhood](projections.md) of fixed tolerance $`\epsilon>0`$. Choose it small enough to keep the required row degree bound in A, to have $`\epsilon\lt\delta/2`$, and to have $`k\epsilon`$ smaller than half the least strict margin in (1). Denote the retained sizes by $`m_i\gg m`$.

Align the columns by independent uniform bijections onto common n-point classes after padding. A witness consists of a retained tuple in each input whose column images all agree. Let Z count witnesses. For each row vertex v in input i let $`N_i(v)`$ count witnesses using v. Then
```math
 \mathbb E Z=n^{-(r-1)K}\prod_i m_i,\qquad
 \mathbb E\sum_{i,v} N_i(v)^2
 \ll (\mathbb E Z)^2/h .
 \tag{4}
```

For the second bound choose two independent tuples uniformly in each current input. In order to contribute, the set S of columns where they agree within an input must be identical across all inputs. For a specified S of size b, the probability of the two alignments conditional on this pattern, divided by $`n^{-2(r-1)K}`$, is at most $`(1+o(1)) n^{Kb}`$. An unequal column samples two different images without replacement. To contribute to the squared counts for input i we also require equality on its row.

If S is empty the row agreement costs at most $`O(1/h)`$ in A by its degree bound and $`O(n^{-1+\epsilon})`$ in each R by the singleton property. If S is nonempty, put $`T=S\cup\{y\}`$. The contribution relative to $`(\mathbb E Z)^2`$ is at most
```math
 O\left(n^{Kb}\ n^{-b-1+d_i(T)+\epsilon}
 \prod_{\ell\ne i} n^{-b+d_\ell(S)+\epsilon}\right)=o(1/h)
```
by (1). The degree bounds here apply after fixing the first tuple because its subtuples satisfy the profile estimates in the original partite system. This proves (4), including identical witnesses.

Some outcome with Z positive has $`Z^2/\sum_{i,v}N_i(v)^2\gg h`$ by Cauchy–Schwarz applied to the expectation. Join two distinct witnesses if they share a row in any input. The sum of closed-neighbourhood sizes in this graph is at most $`\sum_{i,v}N_i(v)^2`$. In a random ordering keep each witness that is earliest in its closed neighbourhood. By expectation and Cauchy–Schwarz this yields an independent set of size at least the displayed ratio. Its row correspondences are injective and all columns already agree. This gives the desired common piece.

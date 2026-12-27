# Optimizing the repeated-block construction

In the [repeated-block construction](BLOCK-REPETITION.md), $`D`$ counts the primary sum groups whose least and greatest subsets in the secondary order are disjoint. A block with $`b`$ coordinates and $`D>\varphi^b`$ would improve the exponential lower base in Erdős #1100.

The first search restricted the secondary order to lexicographic orders on the coordinates. The algorithm here optimizes both weights of one coordinate at once, with all the other weights fixed. It considers arbitrary real secondary weights subject to distinct secondary sums within each primary group. The implementation uses exact integers for the fixed weights and doubled integers for the sampled secondary weights.

## Exact optimization formula

Remove one coordinate. For every primary sum $`t`$ of the remaining coordinates, retain the subsets $`L_t,H_t`$ of least and greatest secondary weight, and their secondary weights $`a_t,b_t`$. Let $`D_0`$ be the number of original groups with $`L_t\cap H_t=\varnothing`$.

Add a coordinate with primary weight $`p>0`$ and secondary weight $`s`$. Each original group has one shifted copy containing the new coordinate. A shifted-only group contributes zero to $`D`$, since every subset in it contains that coordinate. An unshifted-only group retains its score. The score can therefore change from $`D_0`$ only at a positive primary difference $`p=t-u`$. If $`p`$ is such a difference, a collision merges the unshifted group at $`t`$ with the shifted group from $`u`$.

The merged minimum is the lesser of $`a_t`$ and $`a_u+s`$. The merged maximum is the greater of $`b_t`$ and $`b_u+s`$. For $`s`$ below both cut points $`a_t-a_u`$ and $`b_t-b_u`$, the endpoints are the shifted $`L_u`$ and the unshifted $`H_t`$. The merged group contributes exactly when $`L_u\cap H_t=\varnothing`$. For $`s`$ above both cuts, the test is $`L_t\cap H_u=\varnothing`$. Between the cuts the two endpoints come from the same copy. If the minimum switches first, both are unshifted and the original group score applies. If the maximum switches first, both are shifted and the score is zero.

For a fixed candidate $`p`$, sum those collision scores and subtract the original score of each collided unshifted group from $`D_0`$. The cases above make this a step function of $`s`$, with at most two breakpoints per collision. Sweeping the events grouped by $`p`$ gives the exact best score over both coordinates. When fixed secondary weights are integers, every tie created by joining groups occurs at an integral value of $`s`$. Choosing a half-integral value inside each sampled interval therefore avoids ties among interior subsets as well. A negative secondary weight can be made positive by adding a common positive multiple of the primary weights to the secondary vector, which preserves the ordering within each primary group.

With $`L`$ distinct primary sums in the deleted block, there are at most $`\binom L2`$ collisions distributed across all candidate shifts. Building the original groups takes an enumeration of the corresponding subsets. The remaining optimization uses just their endpoint pairs and sorts the resulting events.

## Validation

The verifier compared the event sweep with rebuilding and sorting the merged groups across every primary candidate and secondary chamber on 150 seeded blocks of one through five fixed coordinates. It also rescored every final optimized block by enumerating all of its subsets. The coordinate ascent is exact on each move and searches a finite collection of starting points. Its results establish achievable scores. They do not bound the best score over all blocks. The search found an eleven-coordinate block with $`D=101`$ and 120 positive primary sums containing a disjoint pair. Its repetition base is about 1.52129, compared with the threshold $`\varphi^{11}\approx199.005`$ on $`D`$. The previous sampled search found $`D=66`$ at that size.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 optimize_block.py --through 11 --trials 36 --rounds 10
```

## Completed twelve-weight run

The same search through twelve weights returned $`D=146`$ at size twelve, which has repetition base about 1.51483. At eight weights an exact joint-endpoint search established that $`D=28`$ is optimal for the particular primary vector returned by coordinate ascent, despite its 32 candidate groups including the empty group. This exact claim concerns that fixed vector. The search prunes a set of endpoint requirements only after checking an exact nonnegative dependence among its inequality rows. It verifies feasible directions by integer dot products. Reproduce with:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 compatible_endpoints.py --size 8
```

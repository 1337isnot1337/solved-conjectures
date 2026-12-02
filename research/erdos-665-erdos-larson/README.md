# The Erdős–Larson conjecture

**Research checkpoint.** The full conjecture, Erdős problem 665, remains open. We give a necessary condition that matches a previously proved sufficient condition, and a sparse set of design sizes on which the entire question can be tested. [Issue 1205](https://github.com/1337isnot1337/solved-conjectures/issues/1205) · [sources and priority](PRIOR-ART.md)

Write $Q(t)=t^2+t+1$. A plane of order $q$ has $Q(q)$ points and $q+1$ points on each line. Write $D(v,C)$ if there is a pairwise balanced design on $v$ points in which every block is proper, has at least two points, and has size greater than $\sqrt v-C$.

## Equivalent conditions

1. Some constant $C$ gives $D(v,C)$ for every sufficiently large $v$. This is the original conjecture.
2. Some constant $C$ gives $D(v,C)$ at every sufficiently large size of the form $v=Q(t)+\lfloor\sqrt t\rfloor$, for integer $t$.
3. There are fixed integers $B,K$ such that every sufficiently large integer $t$ admits a projective plane of some order $q$ between $t$ and $t+B$, containing a set of exactly $q$ points with at most $K$ on each line.

The first condition implies the second. The third implies the first by the pencil truncation of Open Math Agents R2, including its H2 proof. That argument deletes a bounded number of concurrent lines and then enough individual points to achieve the exact requested size. The set of $q$ points controls the loss on surviving lines. Here we prove the second condition implies the third. [Earlier sufficiency reduction](https://github.com/lefttosolve2/open-math-agents/pull/96805/files) · [proof of its truncation lemma](https://github.com/lefttosolve2/open-math-agents/pull/145571/files)

### Recovering the point set

Put $u=\lfloor\sqrt t\rfloor$ and $v=Q(t)+u$. By Shrikhande and Singhi's Theorem 1.1, a design witnessing $D(v,C)$ embeds into a projective plane of order $q=\sqrt v+O_C(1)$. Its point image $S$ has size $v$. Every line meeting $S$ at least twice traces a block, since the two points determine a unique block and a unique line in the plane. Since $Q(q)$ must contain at least $v$ points and $v>Q(t)$, we have $q=t+i$ with $1\le i\le B$ for some fixed integer $B$. [Embedding theorem](https://doi.org/10.1007/BF02579251)

Call points outside $S$ holes. Their number is exactly

```math
H=Q(q)-Q(t)-u=2iq+i-i^2-u .
```

A line meeting $S$ at most once contains at least $q$ holes. If there were at least $2i$ such lines, choose $2i$ of them. Any two share at most one hole, so their union contains at least $2iq-\binom{2i}{2}$ holes, by the first two inclusion-exclusion terms. This exceeds $H$ whenever $u>i^2$. Indeed the difference is $u-i^2$. Since $i\le B$ and $t$ tends to infinity, there are at most $2i-1$ such lines.

Remove from the holes all points on these lines and let $R$ be the remainder. Even if each of the lines removes $q+1$ holes, we have

```math
|R|\ge H-(2i-1)(q+1)=q-u-i^2-i+1 .
```

Each removed line now meets $R$ in zero points. Every other line meets $S$ in a design block, hence meets $R$ in fewer than $q+1-\sqrt v+C$ points. This gives a constant bound depending only on $C$.

If $R$ has at least $q$ points, choose any $q$ of them. Otherwise let $m=q-|R|$. Then $m\le\sqrt q+O_C(1)$. We can choose $m$ points outside $R$ with no three collinear. After choosing $j$ points, avoid $R$, the $j$ chosen points and the lines through each chosen pair. At most

```math
q+j+\binom{j}{2}(q+1)
```

points are forbidden. Uniformly for $j<m$, this is at most $q^2/2+O_C(q^{3/2})$, strictly less than $Q(q)$ for large $q$. Adding these points to $R$ raises the maximum intersection with a line by at most two. This constructs condition 3 with constants independent of $t$.

The [exceptional-line count](exceptional-lines.md) proves the sharp threshold for the extraction step and determines exactly what testing a finite set of displacements from $Q(t)$ can detect.

An [arithmetic obstruction](symmetry-obstruction.md) eliminates all constructions relying on Singer groups or on point-transitive groups with a bounded number of common stabilizer primes. A [fixed-subplane argument](transitive-orders.md) also excludes every point-transitive plane on at least a quarter of orders in the two residue classes left unrestricted by Bruck and Ryser.

The [normal-subgroup and prime-factor argument](transitive-density.md) strengthens the transitive-order bound to natural density zero. A positive answer to the full conjecture would require a positive lower density of orders having no point-transitive plane.

The [modular partition test](modular-partitions.md) replaces the symmetry assumption by congruences on line intersections. For three classes, the [sharp pencil-profile count](pencil-profiles.md) measures how many lines a proposed partition must repair. Whether the extracted point set forces the required partitions is open.

The [quantitative comparison](plane-gaps.md) bounds the optimal deficit in terms of gaps between actual plane orders. It also bounds what random deletion can guarantee without using coordinates.

A [direct interpolation theorem](interpolation.md) shows that one design at a sample size controls the worst deficit in a full interval of $2t+2$ consecutive sizes to within three. It also localizes where a negative answer would force long runs of bad sizes.

At sizes [just below squares](below-squares.md), the nearest plane order gives an exact formula for the optimum. In particular, every candidate universal constant for the full conjecture must be at least four. The [constant and gap bounds](constant-and-gaps.md) show that a constant below five forces every sufficiently large member of an explicit progression to be a plane order.

The [fixed-offset growth theorem](offset-growth.md) separates bounded deficits, square-root growth in the offset, and infinite deficits at each fixed offset.

Above a square the [arc-detection theorem](arc-detection.md) gives an exact interval of block-size tests for the largest arc at the specified plane order, with both endpoints sharp.

The [density bound](density.md) shows that each positive constant below four fails on a positive lower density of point counts. It gives an average deficit of at least $9/4$ in lower limit.

The [block-size frequency theorem](block-sizes.md) proves that two block sizes account for all blocks at only $O_C(\sqrt X)$ point counts up to $X$ under any fixed deficit. It quantifies the frequency of a third size in candidates for the full conjecture.

A [divisibility obstruction on point profiles](point-profiles.md) limits designs whose points see identical counts of each block size to $X^{1/2+o(1)}$ point counts up to $X$, with a matching exponent from affine planes. On a positive-density set of sizes every prime-order automorphism of a candidate design must fix a point.

A [symmetric-group character calculation](character-test.md) makes all indexed pairwise character matrices positive semidefinite at every sufficiently large order, even with a marked bounded-intersection permutation. The assignments also have actual permutation realizations on all graphs of pair constraints of treewidth at most two.

The [signed permutation construction](integer-permutations.md) proves Barth's two derangement-lattice inclusions in every order. It shows that integer solvability of the ordered-pair equations persists under a bounded-intersection condition on the marked graph.

The [erased-grid theorem](grid-erasures.md) gives a unique plane completion from the pair equations on the retained cells. With at least one row’s worth of bounded erasures this gives another equivalent formulation of the full conjecture.

A [simultaneous quadratic-residue sieve](central-collineations.md) rules out even positive fixed-point counts for prime-order collineations at almost all orders. In particular almost no odd order admits a nontrivial elation, and almost no even order admits a nontrivial homology.

The [quadratic divisor sieve](prime-power-fixed-points.md) also handles fixed-point-free actions. At almost every order, every prime-power collineation of every plane fixes an odd number of points.

A [field-representation obstruction](field-representations.md) rules out field or division-ring coordinates at a density-one set of sizes for each fixed deficit. It uses no symmetry of the design.

The [all-size bound over division rings](linear-optimum.md) places the optimal representable minimum block size between the two roundings of the point count divided by one more than the next prime-power plane order.

For every fixed positive deficit at most one, the [exact list of possible sizes](small-deficits.md) is determined by the actual plane orders, with at most nine sizes per order.

The [frequency over division rings](linear-frequency.md) gives the exact leading asymptotic for every fixed positive deficit.

The [upper-rounding criterion](upper-rounding.md) determines exactly which numbers of holes permit a block minimum above the pencil average in a given plane, when the number of holes is at most a fixed multiple of the plane order.

The [sparse signed constructions and agreement bound](signed-sparsity.md) give cubic total absolute weight for marked pair designs and constrain the overlaps needed by any solution with negative coefficients.

## Worker 14 handoff

The campaign paused with the full conjecture open. The strongest unrestricted conclusions are the equivalence above and the [positive-density failure for every constant below four](density.md). The [asymptotic frequency](linear-frequency.md) and [two-rounding bound](linear-optimum.md) apply to representations over division rings. An abstract projective plane need not have such coordinates.

The computations for earlier checkpoints are also available here. Run each with Python 3 from this directory.

| Argument | Reproducible check |
| --- | --- |
| Interpolation in small planes | [Enumerate retained sets and interval steps](check_interpolation.py) |
| Fractional completions and one pinned exterior point | [Check all point and pair counts](check_fractional.py) and [check pinned matchings](check_marked.py) |
| Transitivity and central collineations | [Check divisor relations](check_fitting.py) and [check central certificates](check_central.py) |
| Character constraints | [Evaluate the character bounds](check_characters.py) |
| Signed designs and the positivity obstruction | [Check insertions, agreement bounds, matchings, and the matrix example](check_signed_sparsity.py) |
| Lower and upper rounding | [Construct plane restrictions and check their block sizes](check_linear_rounding.py) |

## Remaining question

Does the set of orders of planes admitting these bounded intersections have bounded gaps for some fixed $K$? Prime-power orders supply such sets through conics, but have arbitrarily long gaps. The embedding theorem gives a conditional negative answer if all plane orders are prime powers. The equivalence above supplies neither an unconditional gap theorem nor planes of non-prime-power order.

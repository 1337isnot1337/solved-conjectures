# The sharp uniform initial interval for nonrectangles

**Theorem.** For every nonrectangular partition of $`n\ge7`$, let $`f_j`$ count standard tableaux whose major index is $`j`$ above the minimum. Then $`f_{j-1}\le f_j`$ for $`1\le j\le K`$, where

```math
 K=\begin{cases}
 n-4 & \text{if }n\text{ is even},
 \\ n-3 & \text{if }n\text{ is odd}.
 \end{cases}
```

Both endpoints are best possible at each size. The same argument reaches $`K=n-2`$ except possibly at the following two types of shape with $`\gcd(u,v)\gt1`$.

```math
 (u+1,1^v), \qquad (u,2,1^{v-2}).
```

This strengthens the [initial interval](EARLY.md) in the project on [Billey, Konvalinka and Swanson, Conjecture 8.1](https://arxiv.org/pdf/1905.00975#page=24). The proof uses the [matching argument](HOOK-GAPS.md#a-counting-proof-with-rooks) and the same regular sequence criterion. We determine exactly when the strict hook inequality used there fails through degree $`n-2`$. The hook inequality is sufficient for weak increase. Equality can occur without a coefficient drop. The [classification of early decreases](DROPS.md) settles those comparisons directly through degree $`n-2`$.

## Equality theorem

Let $`S`$ be an additive submonoid of the nonnegative integers with $`1\notin S`$. Mark the cells with hook lengths in $`S`$. Write $`e`$ for the number of marks and $`s(a)=|S\cap[1,a]|`$. The matching bound gives $`e\le s(n)`$.

Suppose $`n-1,n\in S`$. For a nonrectangle, equality holds **if and only if** one of the following descriptions applies, for some $`m\ge2`$ dividing both $`u`$ and $`v`$.

| Shape | Nongaps in $`[1,n]`$ |
| --- | --- |
| $`(u+1,1^v)`$, $`u,v\ge1`$ | multiples of $`m`$ and $`n`$ |
| $`(u,2,1^{v-2})`$, $`u,v\ge2`$ | multiples of $`m`$ and $`n-1`$ |

In the first row the largest hook is $`n`$ and the others form $`[1,u]`$ and $`[1,v]`$. In the second the largest hook is $`n-1`$ and the others are $`1`$, $`u`$, $`v`$ and the intervals $`[1,u-2]`$, $`[1,v-2]`$. These lists give the converse.

### Full scores on deleting one line

Assume equality and orient the diagram to have width $`L`$ at least its height $`d`$. Both are at least two. Put $`N=L+d-1`$. Label the rows by pivots $`\lambda_i+d-i`$ and the columns by holes $`j-1+d-\lambda'_j`$, numbering from one. These partition $`[0,N]`$, with $`0`$ a hole and $`N`$ a pivot. Each pivot $`p`$ above a hole $`b`$ in the numerical order gives one cell with hook $`p-b`$.

A matching of marked cells has score the sum of its lengths. Swap each matched pair of labels to get new positions of the pivots and holes. The score is the decrease in the sum of the pivot positions, or equivalently the decrease in the number of pairs consisting of a hole below a pivot in numerical order. The latter count starts at $`n`$. Thus every score belongs to $`S\cap[0,n]`$, and a score of $`n`$ leaves the pivots at the lowest available positions. These observations also hold on any interval of labels.

We use the following [rook bound](HOOK-GAPS.md#a-counting-proof-with-rooks). Any $`a`$ marks give at least $`a+1`$ distinct scores including zero. To see the step of the argument, adjoin the highest pivot $`p`$ to an interval. From the same matching of maximal score, try each marked edge of $`p`$ separately. If its original hole $`b`$ is currently at $`y`$, insert $`(p,b)`$ and displace its previous edge if present. The gain is $`p-y`$. All gains are positive and distinct. Dually, when adjoining the lowest hole $`0`$, the gains are the current positions of the original pivots incident with marks at $`0`$.

Equality forces these steps to exhaust the nongaps. More precisely, if an interval has $`a`$ marks, its scores are exactly the first $`a+1`$ elements of $`S`$, counting zero. Indeed, start with all its scores and adjoin endpoints until the full diagram is reached. A highest hole or lowest pivot adds no edges. Each other step contributes at least one new, larger score per new mark. Since the total is at most $`e+1`$, there was equality at every step, and every new block of gains from **any** maximizing matching fills the next block of nongaps.

Delete the first row (pivot $`N`$). When it is restored, the scores $`n,n-1`$ must both be new since the smaller diagram has size $`n-L`$. Suppose the gain reaching $`n`$ uses a hole currently at $`y`$. Before that move, the pivots were exactly $`[0,d-1]\setminus\{y\}`$. The gain reaching $`n-1`$ must use a hole currently at $`y+1`$. Thus $`y=d-1`$, so the smaller diagram was already fully sorted. Its maximal score is $`n-L`$. By reflection the first-column deletion also reaches its full size, $`n-d`$.

### The common interior

Delete both endpoints $`0,N`$. The interior has size $`r=n-N`$. Fix a matching of maximum score $`t`$ there, and let $`Q`$ be its resulting set of pivot positions. Adjoining $`0`$ alone reaches the full score for the first-row deletion, by replacing one member of $`Q`$ by zero. Adjoining $`N`$ alone reaches the full score for the first-column deletion, by inserting a pivot at one vacant position. Thus

```math
 [1,d-2]\subseteq Q\subseteq[1,d],\qquad |Q|=d-1.
```

Consequently $`Q=[1,d-2]\cup\{d-1+\epsilon\}`$ with $`\epsilon\in\{0,1\}`$, and $`r-t=\epsilon`$. Write

```math
 u=L-1+\epsilon,\qquad v=d-1+\epsilon,\qquad
 x=N-u=v+1-2\epsilon.
```

The maximum gains when adjoining $`N`$ and $`0`$ separately are $`u`$ and $`v`$ respectively. The former uses the hole now at $`x`$. Put

```math
 T=\{i\ge0:t+i\in S\},\qquad X=T\cap[0,u],\qquad Y=T\cap[0,v].
```

By exhaustion, $`X,Y`$ are precisely the respective sets of gains, including zero.

### The largest hook must be marked

Suppose $`N\notin S`$. First adjoin $`N`$ using the gain $`u`$, then adjoin $`0`$. The gain $`x`$ in the second step must occur, because $`t+u+x=n-\epsilon\in S`$ and $`x\gt0`$. If the hole now used in the first step had its original label $`x`$, only the new pivot $`N`$ could give gain $`x`$ in the second step, contrary to the missing mark at $`(N,0)`$.

Thus the interior matching had an edge $`(x,b)`$, with $`k=x-b\in S`$ and $`1\le b\lt x`$. In the first step the new pivot replaces $`x`$ at $`b`$, returning the old pivot $`x`$ to position $`x`$. For the second step, gain $`x`$ therefore requires $`x\in S`$. Comparing the gains at $`0`$ before and after the first step gives

```math
 b\in T,\qquad
 T\cap(u,u+x)=\{u+j: j\in T,\ 0\lt j\lt x,\ j\ne b\}.
 \tag{1}
```

Indeed the pivot originally at $`x`$ gave gain $`b`$ before the change, while the pivot now at $`b`$ has original label $`N\notin S`$. Every other position below $`x`$ is unchanged.

Since $`k\in S`$, translating by $`k`$ sends $`T\cap[1,u]`$ into $`T\cap[k+1,u+k]`$. But $`k\le x-1\le v\le u`$, so (1) bounds the cardinality of the latter interval's intersection by that of the former. Equality forces $`b\gt k`$ and the translation to be onto. In particular $`b-k\in T`$. Now (1) gives $`u+b-k\in T`$ and adding $`k`$ contradicts the exclusion of $`u+b`$. This proves $`N\in S`$.

### A common step

For finite integer sets $`A,B`$ each with at least two elements, $`|A+B|\ge |A|+|B|-1`$, with equality only for arithmetic progressions of common difference. In the grid of pairwise sums, a monotone path between opposite corners gives that many increasing values. At equality, interchanging two successive steps through any unit square preserves the intermediate value. This equates each consecutive difference in $`A`$ with each one in $`B`$.

We have $`X+Y\subseteq T`$. For two positive gains, apply the corresponding row and column moves at once. If they displace different edges or use free endpoints the gains add. If they displace the same edge of length $`h`$, their sum is $`N-h`$. In that case replace this edge by $`(N,0)`$, now known to be marked.

The number of elements of $`T`$ through $`n-t`$ is $`|X|+|Y|`$ by counting the marks outside the interior, including $`(N,0)`$. One element is missed by the sumset.

* For $`\epsilon=0`$, $`n-t=u+v+1`$ is missed.
* For $`\epsilon=1`$, $`n-t=u+v`$ and $`n-t-1`$ is missed. Indeed $`v-1\notin Q`$, so $`v-1\notin Y`$. Likewise the position $`N-(u-1)=v`$ is occupied, so $`u-1\notin X`$.

Hence $`X,Y`$ and their sum are progressions starting at zero, of a common difference $`m`$ dividing $`u,v`$.

Suppose $`m\ge2`$. Every nongap $`h\lt N`$ is a multiple of $`m`$. Indeed $`t+h\in S`$, so $`h\in T`$, and the only increment missed by the progression is $`N`$. In particular $`m\mid t`$, since $`t`$ is a matching sum in the interior. Also $`N\equiv\pm1\pmod m`$.

Discard the mark at $`(N,0)`$. The remaining $`e-1`$ marks give at least $`e`$ distinct matching scores, all multiples of $`m`$. This leaves room for at most one nongap through $`n`$ outside those multiples. Both $`N`$ and $`t+N`$ are such nongaps, so $`t=0`$. The interior has only $`\epsilon`$ cells. This gives the two shapes and the indicated nongaps.

### Excluding step one

Use induction on $`n`$ in the equality theorem. If $`m=1`$, then $`\epsilon=0`$ by the missing gain $`v-1`$ in the other case. All integers from $`t=r`$ through $`n`$ are nongaps. Hence all exterior hooks are marked, by subtracting the interior count $`s(t)`$ from $`s(n)`$. There can be no corner in the first row or first column, so the two longest rows are equal and every row has length at least two. In particular $`L\ge d\ge3`$.

Delete the first column. This preserves nonrectangularity and gives equality at size $`t+u`$. If $`L\ge4`$, this size and its three immediate predecessors are nongaps. Neither description for the smaller size permits four consecutive final nongaps, a contradiction. If $`L=3`$ the only possibility is $`(3,3,2)`$, for which $`t=3`$ and the exterior hook $`2`$ is marked. Then the only gap through $`n`$ is one, yet there are two corners. This finishes the induction.

## From equality to the sharp coefficient bound

Apply the equality theorem to the complement $`S`$ of a nonempty finite gap set with largest gap at most $`n-2`$. In the first type $`n-2`$ is a gap. In the second type $`n-2`$ is a gap unless $`m=2`$, in which case $`n`$ is even and $`n-3`$ is a gap. Thus for the stated cutoffs we have strictly more hooks in the gap set than there are gaps. The [regular sequence and coefficient argument](HOOK-GAPS.md#from-the-counts-to-a-regular-sequence) applies unchanged after deleting one weight one, giving the theorem.

For sharpness use the [two-cell cases](THIN.md) of the normalized hook formula. For even $`n`$ and shape $`(n-2,2)`$ the difference series $`(1-q)\sum_j f_jq^j`$ is

```math
 \frac{(1-q^{n-3})(1-q^n)}{1-q^2}.
```

For odd $`n`$ and shape $`(n-2,1,1)`$ it is

```math
 \frac{(1-q^{n-2})(1-q^{n-1})}{1-q^2}.
```

The coefficient one step past the respective bound is $`-1`$ in each case.

## Checks and scope

From `lean/` with the repository [toolchain](../../lean/lean-toolchain) and [pinned Mathlib](../../lean/lake-manifest.json), run

```bash
lake env bash ../research/bks-tableau-unimodality/verify_hook_gaps.sh
```

The [script](verify_hook_gaps.sh) builds in a fresh temporary directory. The same [cache requirements](HOOK-GAPS.md#reproducing-the-lean-check) apply as for the earlier proof. The additional Lean results, all for $`n\ge7`$, include

* [the sharp uniform interval](HookAdvance.lean) for cardinalities of actual major-index fibres and [one-step drops](HookAdvanceSharp.lean) at every size,
* [the equality criterion in both directions](HookAdvanceIff.lean) for a nonempty finite gap set in $`[1,n-2]`$,
* [the extension](HookAdvanceRefined.lean) through degree $`n-2`$ under the two coprimality conditions above.

The first local check built 55 modules with warnings as errors. It checked eight statement restatements, audited 151 public theorems in the 26 earlier gap modules and 18 new modules and replayed all 55 modules with `leanchecker`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The [extended check](DROPS.md#checks) includes all these modules. Neither finite test below is used by the Lean proof.

From this directory run the optional tests with Python 3.12 and GCC supporting C++20 and 128-bit integers.

```bash
python3 -B check_hook_equality.py
work=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all check_hook_equality.cpp -o "$work/check-hook-equality"
"$work/check-hook-equality"
```

The [Python check](check_hook_equality.py) uses the earlier gap-set and partition generators. It tested the equality criterion on 7,852,680 shape and gap-set pairs through size 22, including 192 equalities. It also counted tableaux by the row containing the last label and major index, adding a descent when the new label lies strictly below the preceding one. This checked 74,618 comparisons on all 4,418 nonrectangles of sizes 7 through 22, including 16 examples of sharpness.

The [C++ check](check_hook_equality.cpp) generates nongaps in increasing order, disallowing a gap whenever two earlier positive nongaps sum to it. It reads hook multiplicities from the pivot positions and uses the logarithmic derivative of the normalized hook product multiplied by $`1-q`$ to recover differences. It reproduces the pair, equality, comparison and sharpness counts at 22 and continues through 32. The cumulative totals are 2,608,077,493 pairs, 457 equalities, 1,138,696 comparisons and 26 examples of sharpness. Both programs start testing the equality criterion at size three and comparisons at size seven.

This verifies an initial interval. For the status of comparisons beyond it see the [full proposed classification](README.md) and the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1709). This work has no independent human review.

## Credit

The starting points are Cinna Davis’s project, its [initial interval argument](EARLY.md), the [rook bound and regular sequence proof](HOOK-GAPS.md) from [#3971](https://github.com/1337isnot1337/solved-conjectures/pull/3971) and the [hook formula verification](HOOK-AUDIT.md) from [#3959](https://github.com/1337isnot1337/solved-conjectures/pull/3959). The [overview](README.md#source-and-status) credits OpenAI Codex and Claude for the proposed classification. The [earlier source notes](HOOK-GAPS.md#sources-and-scope) discuss the generic forms criterion, Mathlib, Tau Ceti and PaperLib. The sharpness examples use the [two-cell formulas](THIN.md). Clear1nsight used OpenAI Codex for this extension. No priority claim is intended.

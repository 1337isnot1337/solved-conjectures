# Extending the four-thirds range for triangle-free graphs

This is a partial result for [issue 1919](https://github.com/1337isnot1337/solved-conjectures/issues/1919). [Davies, Jenssen, Perkins and Roberts, Conjecture 1](https://arxiv.org/pdf/1606.01043#page=10) asks for $\alpha\ge 4m/3$, where $\alpha$ is the independence number and $m$ is the mean size of a uniformly chosen independent set, including the empty set. The [published repository argument](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/triangle-free-independence-ratio/PROOF.md) gives $289m<n+208\alpha$. Its sufficient range is $\alpha/n\ge4/35$.

**Theorem.** In every nonempty finite simple triangle-free graph on $n$ vertices,

```math
1480m < 7n + 1040\alpha.
```

Thus $m<3\alpha/4$ if $n\le10\alpha$. This includes every graph in the class with maximum degree at most 26 or order at most 270. The new linear bound improves the earlier one for $543n<7280\alpha$. Keep the earlier bound at lower independence densities.

The [residual degree argument](RESIDUAL-DEGREES.md) uses the same thinning estimate to extend the maximum degree range to 28 and the order range to 309. It also treats all average degrees through 27.1.

## Removing a random part of the sample

For an independent set $I$, let $H(I)$ be the subgraph induced by vertices outside $I$ with no neighbour in $I$. Sample $I$ uniformly and write $H=H(I)$. If $v\in H$, let $d_v$ be its degree in $H$. The two identities in the repository proof are

```math
\mathbb E |H|=m,\qquad \mathbb E\sum_{v\in H}2^{d_v}=n-m.
```

Inserting one marked available vertex counts the members of independent sets. Inserting an arbitrary subset of its available neighbours counts independent sets avoiding that vertex. Triangle-freeness ensures these neighbours form an independent set. In each case the inserted vertices can be recovered and removed.

Now delete each member of $I$ independently with probability $x=19/200$, calling the surviving set $J$. Put $z=1+x$ and $R=H(J)$. For any fixed set $T$, group samples according to $K=I\setminus N[T]$, where $N[T]$ is the closed neighbourhood. Then $T\subseteq H(K)$. Given such a $K$, the set $B=I\cap N[T]$ can be any independent subset of $H(K)\cap N[T]$. The probability that $T$ is available after thinning is $x^{|B|}$ for this choice. Deletions outside $N[T]$ do not matter. Dividing the sum over $K,B$ by the total number of independent sets gives an expectation over a uniform $K$, with zero contribution unless $T\subseteq H(K)$.

For $`T=\{v\}`$ the choices are the singleton $v$ or any subset of its available neighbours. Consequently

```math
\mathbb E |R|=xm+\mathbb E\sum_{v\in H} z^{d_v}.
```

For an edge $uv$ of $H$, the other neighbours of $u,v$ form disjoint sets, since there is no triangle. Ignoring edges between these two sets only increases the weighted count. According as neither endpoint, just $u$, or just $v$ is chosen, the three upper bounds are

```math
z^{d_u+d_v-2},\quad xz^{d_v-1},\quad xz^{d_u-1}.
```

Use $2ab\le a^2+b^2$ on the first term and sum over edges to get

```math
\mathbb E e(R)\le\mathbb E\sum_{v\in H}
\frac{d_v}{2}\left(z^{2d_v-2}+2xz^{d_v-1}\right).
```

## The scalar estimate

The [Radziszowski–Kreher edge bound](https://cs.rit.edu/~spr/PUBL/paper18.pdf#page=1) gives $13\alpha(R)\ge6|R|-e(R)$. Since any independent set in $R$ extends $J$, taking expectations gives

```math
13(\alpha-m)\ge\mathbb E\sum_{v\in H}F(d_v),\qquad
F(d)=6z^d-7x-\frac d2\left(z^{2d-2}+2xz^{d-1}\right).
```

For every integer $d\ge0$,

```math
F(d)>\frac{433}{80}-\frac7{80}2^d.
```

For $0\le d\le7$ direct substitution gives minimum slack $6018237/3200000000$, attained at $d=3$. At $d=8$ the inequality holds even after omitting $6z^d$. For $d\ge8$, the positive terms in $433/80+7x+(d/2)(z^{2d-2}+2xz^{d-1})$ grow by a factor at most $(9/8)z^2<2$ per step, proving that stronger estimate by induction.

The mean number of summands is $m>0$. The availability identities therefore give

```math
1040(\alpha-m)>433m-7(n-m),
```

as required. For $n\le10\alpha$, the right side of the proposed bound on $1480m$ is at most $1110\alpha$.

## Degree and order

For the original maximum degree bound of 26 we use a finite version of [Shearer’s degree-sequence bound](https://research.ibm.com/publications/a-note-on-the-independence-number-of-triangle-free-graphs-ii). The updated table scales the weights by 1,000,000, rounding down at every step through 42. Use $f(0)=10^6$ and, for $1\le d\le42$,

```math
f(d)=\left\lfloor\frac{10^6+d(d-1)f(d-1)}{1+d^2}\right\rfloor,\qquad
g(d)=f(d-1)-f(d).
```

The [integer table](TriangleDegreeWeights.lean) satisfies $f(d)\ge101777$ through 26, with $g$ nonincreasing on the positive degrees. Direct checks also give $(d+1)f(d)\le10^6+d(d-1)g(d)$, taking $g(0)=0$.

Let $W$ be the sum of $f(d_v)$ over vertices. Delete a vertex $v$ with its neighbours. Each path $v,u,y$ with $y\ne v$ ends outside the deleted set by triangle-freeness. It accounts for one unit of degree lost at $y$, which increases the weight there by at least $g(d_y)$. Over all choices of $v$, the [total gain](TriangleDegreeSum.lean) is at least

```math
\sum_{u\to y}(d_u-1)g(d_y)\ge\sum_y d_y(d_y-1)g(d_y).
```

Here each edge contributes both orientations. Pairing them proves the inequality since $(d_u-d_y)(g(d_y)-g(d_u))\ge0$. The deleted vertices cost $\sum_v(d_v+1)f(d_v)$ in total. Thus some closed-neighbourhood deletion costs at most 1,000,000 net. Induction from the empty graph, adjoining the chosen vertex to an independent set in the remainder, gives $101777n\le W\le10^6\alpha$. In particular $n\le10\alpha$.

For $n\le270$ it remains to consider a vertex of degree at least 27. Its neighbours form an independent set, so $\alpha\ge27$ suffices.

## Check and limits

Run `python3 -I -B check_thinning.py` from this directory. The [checker](check_thinning.py) verifies the rational estimates, regenerates the integer weights and tests the edge and weight bounds. It checks the starting identities, the exact vertex identity, the edge inequality and the final bound by summing over all pairs $J\subseteq I$ on 6,228 labelled triangle-free graphs of orders one through six, with 139,728 independent sets. A separate test on the circulant of order 13 with steps $\pm1,\pm5$ finds 183 independent sets, $\alpha=4$ and 26 edges. This attains the minimum-edge bound. The conjecture at arbitrary independence density remains outside this result. Independent mathematical review is pending.

## Lean verification

The proof extends the [published module](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/lean/Conjectures/TriangleFreeIndependenceRatio.lean) with its definitions unchanged. The [edge proof](EDGE-BOUND.md) supplies the published `RadziszowskiKreherBound` through [`Edge.radziszowskiKreher`](TriangleEdgeBound.lean). The main statements require no additional mathematical hypothesis.

1. [TriangleFreeThinning](TriangleFreeThinning.lean) sums over independent sets without normalising the outer sum. It weights each surviving subset $J$ of $I$ by $(19/200)^{|I|}(181/19)^{|J|}$. The lemma `group_disjoint` proves the regrouping identity for arbitrary excluded sets.
2. [TriangleFreeResidual](TriangleFreeResidual.lean) counts the possible insertions for one vertex exactly and bounds them at an edge by ignoring cross edges.
3. [TriangleFreeCounts](TriangleFreeCounts.lean) sums the vertex and edge estimates. It counts each edge in both directions, consistently with the published `rk_residual`.
4. [TriangleFreeTenth](TriangleFreeTenth.lean) proves the pointwise inequality and applies the edge theorem directly. The results in `TriangleFreeIndependenceRatio.Thinning` are `linear_bound`, its cleared-denominator form `linear_bound_nat` and `four_thirds_of_density`. The scalar proof uses the natural predecessor $d-1$ in the degree cost. At $d=0$ the cost is multiplied by zero.
5. [TriangleFreeDegrees](TriangleFreeDegrees.lean) proves `four_thirds_of_degree` and `four_thirds_of_order` from the finite degree argument above.

### Reproduction

The [verifier](verify_thinning.py) extracts the unchanged upstream module from commit `771568fb6027580e55cb890dc08eb4b76682cced` using Git. If that object is missing from a shallow checkout, first run `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced`. From the repository root, with the pinned toolchain and Python 3.10 or later, use the following commands. The cache step is optional when the dependencies are already built.

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Copy Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.IntervalCases Mathlib.Tactic.Positivity
lake env python3 -I -B ../research/davies-jenssen-high-degree-padding/verify_thinning.py
```

The updated local run used Lean 4.35.0 and [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The verifier checks the toolchain and Mathlib revision and compiles the published module and 20 extension modules in a fresh directory with warnings as errors. It checks the full edge statement, compares three signatures with their published versions after changing the constants and removing the edge premise, checks the two corollaries separately and checks the ten additional [residual degree and order statements](RESIDUAL-DEGREES.md). All 16 axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay with `leanchecker` passed for all 21 modules.

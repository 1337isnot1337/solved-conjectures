# A doubly exponential bound for deletions failing at order 2h − 1

**Theorem.** Let $`h\ge3`$, $`m=h-1`$ and let $`T`$ be an infinite subset of an abelian group $`H`$ with $`(T+g)\mathbin{\triangle}T`$ finite for every $`g\in H`$. If $`A\subseteq H`$ and $`T\setminus hA`$ is finite, then

```math
\#\{c\in A:T\setminus(2h-1)(A\setminus\{c\})\text{ is infinite}\}
\ \lt\ 2\big(16(h-1)^2\big)^{2^h}.
```

The iterated base-two logarithm of the bound is

```math
h+\log_2\!\left(4+2\log_2(h-1)+2^{-h}\right)
=h+O(\log\log h).
```

The [refinement using short representations](short-representations.md) lowers the additive term to $`O(\log\log\log h)`$ by inserting several terms at once. The [segment proof](segments.md) lowers the coefficient of $`h`$ to $`(\log_2 3)/3`$ with an additive $`O(\log\log h)`$ term. All three proofs use the same finite box and comparison of densities.

Sums use exactly the stated number of terms with repetitions allowed. This includes translatable semigroups as in the [uniform extension](extension.md). We count both deletions that destroy the basis and those that raise the order past $`2h-1`$.

The [uniform argument](extension.md) gives a finite bound by iterating finite product Ramsey bounds. We keep the [original proof's](upper.md) two uses of an omission and the final line argument. We replace complete subproducts by a count of pairs differing in one coordinate. An [earlier quantitative proof](https://github.com/Clear1nsight/solved-conjectures/blob/62833e5ea1b8e7a3e6f14f84bde6ff79b3f719ec/research/grekos-exact-order/density.md) matched the sets of surviving grid points before pairing and bounded the total number of missing points. Its inner exponent was $`6m^5`$.

The [first cubic bound](https://github.com/Clear1nsight/solved-conjectures/blob/2fb8f91979d5a53eccdd9d0d9d6b7e255791ae47/research/grekos-exact-order/density.md) used grid expansion to reduce that exponent to $`23m^3`$. A [refinement](https://github.com/Clear1nsight/solved-conjectures/blob/553e4e766aeea73dbb68e6063b0387c8642e1d01/research/grekos-exact-order/density.md) counted present points on mixed lines and gave $`10m^3`$. The [centered construction](https://github.com/Clear1nsight/solved-conjectures/blob/be65193003fbaadcf98b758d9b985b02dd9aba82/research/grekos-exact-order/density.md) reached half the grid from its middle and gave $`m^3/4+O(m^{8/3})`$.

The [previous offset-table proof](https://github.com/Clear1nsight/solved-conjectures/blob/2fd7a874244f0ef07b9fc321ea48c6d313bd6aa0/research/grekos-exact-order/density.md) used the basis hypothesis to insert arbitrary offsets in $`h`$ steps up to translation. It still matched whole sets of labels, giving an iterated logarithm of $`2m^2\log_2(64h)`$. Here we count individual pairs of labels and tuples. This gives a density guarantee independent of the number of labels. We apply it to a large finite box and compare it with an upper bound obtained from a single direction in a maximal set of represented labels.

[Bienvenu, Girard and Lê, Theorem 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) give much smaller bounds for orders **strictly greater than** $`2h`$. Here deletions of order exactly $`2h`$ also count. The paragraph preceding that theorem mentions $`h^2`$ for orders above $`S_G(h)`$ in a group, citing [Lambert, Lê and Plagne, proof of Theorem 7](https://arxiv.org/pdf/1508.02662#page=21). The cited argument obtains $`2h-i`$ with $`i=0`$ allowed, so that step only gives the threshold $`2h`$.

At $`h=3`$ an [earlier argument](https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/upper.md#scope-beyond-the-integers) already bounds the count by two under the same hypotheses. The interest here is the dependence on $`h`$ in general. This refinement for [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) leaves the possible values of $`S(h)`$ unchanged.

## Parameters and omissions

Put

```math
D_0=4,\qquad D_{j+1}=4m^2 D_j^2,\qquad N=D_h,\qquad d=6m^2 N.
```

We prove the stronger bound of at most $`d`$ exceptions. Since $`4m^2D_j=(16m^2)^{2^j}`$ by induction, this gives the displayed estimate. Suppose for a contradiction that we have a set $`C`$ of $`d+1`$ exceptional elements. For $`c\in C`$ write $`B_c=A\setminus\{c\}`$. There are infinitely many **omissions** $`n\in T\setminus (2m+1)B_c`$.

For any finite list of inputs $`y\in H`$ we can require $`n-y\in hA`$ throughout the list. For each input we may exclude the finitely many $`n\in T`$ with $`n-y\notin T`$ and the translate $`y+(T\setminus hA)`$. We can simultaneously exclude any prescribed finite set of values of $`n`$. This argument uses only the one-sided translation condition that $`\{n\in T:n-g\notin T\}`$ is finite for each $`g\in H`$.

Here are two uses of an omission. Every list is finite and may contain repeated entries.

* **Reflection.** Given entries $`y\in mA`$, fix one representation of each. Each uses at most $`m`$ elements of $`C`$, so some $`c\in C`$ is absent from at least half the representations since $`|C|\ge 2m`$. Retain those entries. Choose one omission $`n`$ at $`c`$ with $`n-y\in hA`$ and $`n-c-y\notin mC`$ for every retained entry. Each representation of $`n-y`$ in $`hA`$ must use $`c`$, since otherwise it would combine with $`y\in mB_c`$ to represent $`n`$ in $`(2m+1)B_c`$. Thus $`n-c-y\in mA\setminus mC`$.
* **Inserting a term.** Suppose for a fixed $`c\in C`$ each entry satisfies $`y\in mB_c`$ and $`y+c\in(m+1)B_c`$. Choose one omission $`n`$ at $`c`$ with $`n-y\in hA`$ for all entries. A representation of $`n-y`$ uses $`c`$ at least once by the preceding argument. If it uses $`c`$ just once, the remaining $`m`$ terms combine with $`y+c`$ to represent $`n`$ without $`c`$. Removing two copies shows that, for $`t=n-2c`$, we have
  $`t-y+v\in mA`$ at every entry and for **every** $`v\in A`$.

## One translation for a fraction of any finite table

We claim that for any finite nonempty set of labels $`\Lambda`$ and any function $`u:\Lambda\to H`$ there is a $`z`$ with

```math
|\{w\in\Lambda:z+u_w\in mA\}|\ \ge\ |\Lambda|/N.
```

The denominator is independent of the table size. Equal values at different labels count separately.

Choose $`m`$ disjoint subsets of $`C`$ of size $`N`$. A row consists of a label $`w`$ and a tuple $`x=(x_1,\dots,x_m)`$ with one entry from each subset in order. Write $`R=|\Lambda|N^m`$ for the number of rows. Fix one $`b\in T`$ and representations

```math
b-u_w=v_{1,w}+\cdots+v_{h,w},\qquad v_{j,w}\in A.
```

This is possible by the finite-exclusion argument above and the infinitude of $`T`$.

At stage $`j`$ we retain at least $`R/D_j`$ rows with

```math
y(w,x)=s+\sum_{i=1}^m x_i-\sum_{\ell=1}^j v_{\ell,w}\ \in\ mA\setminus mC
```

for one common $`s`$. For stage zero, start with the $`m`$-term sums of the tuple coordinates and reflect twice. At least a quarter of all rows remain, with the original sign restored.

For $`j\lt h`$ put $`k=D_j`$. Choose an $`m`$-term representation of each retained value. It omits at least one of the $`m`$ distinct coordinates of its tuple, since otherwise the value would lie in $`mC`$. Some index $`i`$ therefore gives a set $`S`$ of at least $`R/(mk)`$ rows whose representations omit their own $`x_i`$.

Partition $`S`$ by the label and all coordinates except $`i`$. There are at most $`R/N`$ classes. By Cauchy–Schwarz, they contain at least $`N|S|^2/R`$ ordered pairs within classes, counting the diagonal. For each first row discard the partners whose $`i`$-th coordinate $`c`$ equals $`x_i`$ or occurs in the first row's chosen representation. At most $`m+1`$ partners per first row are discarded. Since

```math
N\ge D_{j+1}=4m^2 k^2\ge 2(m+1)mk,
```

at least half the pair lower bound remains. One fixed choice of $`c`$ works for at least $`|S|^2/(2R)\ge R/(2m^2k^2)`$ distinct first rows, because $`c`$ and a first row determine its partner.

For such a pair with values $`y,y'`$, we have $`y\in mB_c`$, and the partner avoids its own coordinate $`c`$. Thus $`y+c=y'+x_i\in(m+1)B_c`$. Insert $`v_{j+1,w}`$ by the second operation above and reflect once. The resulting entries have the form $`y-v_{j+1,w}`$ plus a common constant. At least $`R/(4m^2k^2)=R/D_{j+1}`$ rows remain, proving the induction.

At stage $`h`$ some fixed tuple has at least $`|\Lambda|/N`$ retained labels by averaging. The common translation $`s+\sum_i x_i-b`$ proves the claim.

## A maximal set of represented labels

Choose distinct $`a_1,\ldots,a_d,e\in C`$. Take the label set $`\Lambda=\{0,\ldots,d-1\}^d`$ of size $`M=d^d`$. Call a table $`u`$ admissible if for each $`i`$ there is a permutation $`p_i`$ of the labels and an exceptional set $`F_i`$ of size at most $`M/d`$ with

```math
u_{p_i w}=u_w+a_i-e \qquad(w\notin F_i).
```

For example $`u_w=\sum_i w_i(a_i-e)`$ works by cyclically increasing coordinate $`i`$, with the top face as $`F_i`$. Also $`-u`$ is admissible whenever $`u`$ is, using $`p_i^{-1}`$ and $`p_i F_i`$.

Maximize $`|W|`$ over $`W\subseteq\Lambda`$ for which some admissible table $`u`$ and some $`z\in H`$ satisfy $`y_w=z+u_w\in mA`$ throughout $`W`$. There are finitely many possible subsets. The preceding claim and the example give $`|W|\ge M/N`$.

### Choosing one direction by averaging

For each direction $`i`$, remove from $`W`$ all labels in $`F_i`$ and those failing either condition

```math
y_w\in mB_{a_i},\qquad y_w+a_i\in(m+1)B_{a_i}.
```

Over all directions, the face removals total at most $`M`$. For the first condition there are at most $`mM`$ failures, since each $`w\in W`$ has one representation using at most $`m`$ marks. For the second condition outside the face, put $`v=p_iw`$. Then $`y_w+a_i=y_v+e`$ has an $`(m+1)`$-term representation by appending $`a_i`$ to the one for $`y_w`$. For each target $`v`$ where $`y_v+e\in(m+1)A`$, fix one such representation. At most $`m+1`$ marks occur in it, and for each direction there is just one possible preimage of $`v`$. Thus the second condition adds at most $`(m+1)M`$ failures, even though $`v`$ need not belong to $`W`$.

Some direction leaves a set $`V\subseteq W`$ satisfying both conditions and

```math
d(|W|-|V|)\le(2m+2)M.
```

Fix it and write $`c=a_i`$, $`p=p_i`$ and $`F=F_i`$. By insertion, one $`t`$ works for all $`w\in V`$ and all $`v\in A`$ in $`t-y_w+v\in mA`$.

### Exits and short runs

Let $`X=\{w\in V:w\notin F,\ pw\notin V\}`$. Using $`v=c`$ at all of $`V`$ and $`v=e`$ at $`X`$ gives

```math
(t-z+c)-u_w\in mA\quad(w\in V),\qquad
(t-z+c)-u_{pw}\in mA\quad(w\in X).
```

The sets $`V`$ and $`pX`$ are disjoint and $`|pX|=|X|`$. Since $`-u`$ is admissible, maximality gives $`|V|+|X|\le |W|`$.

Every $`w\in V`$ must satisfy $`p^j w\in F\cup X`$ for some $`0\le j\lt m`$. Otherwise the first $`m`$ steps stay in $`V`$ and obey the shift equation. For $`s=y_w`$ we would have

```math
s+jc=y_{p^j w}+je\in(m+j)B_c\qquad (0\le j\le m),
```

since $`e\ne c`$. Choose an omission $`n`$ at $`c`$ with $`n-s\in hA`$ and $`n\ne s+hc`$. The number $`j`$ of copies of $`c`$ in an $`h`$-term representation of $`n-s`$ is then at most $`m`$. Combine the remaining $`h-j`$ terms with the representation of $`s+jc`$ to get $`n\in(2m+1)B_c`$, a contradiction.

The time $`j`$ and the label $`p^j w`$ recover the start since $`p`$ is a permutation. Hence $`|V|\le m(|F|+|X|)`$. Putting the estimates together,

```math
\begin{aligned}
d|W|
&\le (2m+2)M+m\big(M+d(|W|-|V|)\big)
\\ &\le (2m^2+5m+2)M\le 5m^2 M.
\end{aligned}
```

But $`d=6m^2N`$ and $`|W|\ge M/N`$. This contradiction proves the bound.

## Verification and scope

The [earlier Lean proof](../../lean/Conjectures/GrekosUniformBound.lean) gives an existential bound. The proof here reuses the definitions and finite-exclusion lemmas of [GrekosGrowthUniform](../../lean/Conjectures/GrekosGrowthUniform.lean), together with the [translatable-semigroup lemma](../../lean/Conjectures/GrekosGrowthTranslatable.lean).

* [GrekosScalarParams](GrekosScalarParams.lean) proves the closed form, the parameter inequalities and `compare_rates`. The last theorem verifies that the new bound implies the earlier offset-table and cubic bounds at every order.
* [GrekosScalarSeed](GrekosScalarSeed.lean) proves the arbitrary-table statement `seed` via the [pair count](GrekosScalarPairs.lean) and [reflections](GrekosScalarReflect.lean). The pair count computes the first two moments by swapping a coordinate with a proposed replacement.
* [GrekosScalarBox](GrekosScalarBox.lean) constructs the box and maximizes over admissible tables. It uses the [exclusion count](GrekosScalarRepair.lean) and the [run bound](GrekosScalarRun.lean). The latter works for arbitrary [coordinate permutations](GrekosScalarAxes.lean) satisfying the stated shift and face bounds.
* [GrekosScalarBound](GrekosScalarBound.lean) proves the bound of at most $`d`$ under one-sided translation (`relative_bound`) and the displayed bound for translation invariance up to finite differences (`uniform_rate`) and translatable semigroups (`semigroup_rate`).
* [GrekosScalarNat](GrekosScalarNat.lean) transfers the entire exceptional set to the nonnegative integers in $`\mathbb Z`$. The theorem `nat_rate` assumes only $`h\ge3`$, $`A\subseteq\mathbb N`$ and cofiniteness of $`hA`$.

From the repository root with the pinned Lean and Mathlib dependencies built, run

```sh
cd lean
lake env bash ../research/grekos-exact-order/verify_density.sh
```

The [script](verify_density.sh) compiles three existing modules and the 32 modules for these three bounds from source with warnings treated as errors. Its 31 statement checks cover nineteen deletion estimates, nine parameter estimates and three arbitrary-table bounds. It audits 84 public theorems for axioms and replays all 35 modules with `leanchecker`. The run on Lean 4.35.0 reported only subsets of `propext`, `Classical.choice` and `Quot.sound`. The asymptotic descriptions interpret the verified integer formulas. The [short-representation proof](GrekosShortLog.lean) and the [segment proof](GrekosSegmentBound.lean) also verify their iterated ceiling-logarithm inequalities directly.

OpenAI Codex developed this refinement for Clear1nsight. Earlier Codex reviews checked the fifth-power estimate, the first cubic argument and the stated thresholds in the primary sources. The general exact-order question remains open.

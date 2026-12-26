# A doubly exponential bound for deletions failing at order 2h − 1

**Theorem.** Let $`h\ge3`$, $`m=h-1`$ and let $`T`$ be an infinite subset of an abelian group $`H`$ with $`(T+g)\mathbin{\triangle}T`$ finite for every $`g\in H`$. If $`A\subseteq H`$ and $`T\setminus hA`$ is finite, then

```math
\#\{c\in A:T\setminus(2h-1)(A\setminus\{c\})\text{ is infinite}\}
\ \lt\ 2^{2^{23m^3}}.
```

Sums use exactly the stated number of terms with repetitions allowed. This includes translatable semigroups as in the [uniform extension](extension.md). We count both deletions that destroy the basis and those that raise the order past $`2h-1`$.

The [uniform argument](extension.md) gives a finite bound by iterating finite product Ramsey bounds. We keep the [original proof's](upper.md) two uses of an omission and the final line argument. We replace complete subproducts by a count of pairs differing in one coordinate. The [previous quantitative proof](https://github.com/Clear1nsight/solved-conjectures/blob/62833e5ea1b8e7a3e6f14f84bde6ff79b3f719ec/research/grekos-exact-order/density.md) matched the sets of surviving grid points before pairing and bounded the total number of missing points. Its inner exponent was $`6m^5`$. Here every surviving set must expand into its grid neighbors, which reduces that exponent to $`23m^3`$. Since $`m\ge2`$, this improves the bound throughout the stated range.

[Bienvenu, Girard and Lê, Theorem 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) give much smaller bounds for orders **strictly greater than** $`2h`$. Here deletions of order exactly $`2h`$ also count. The paragraph preceding that theorem mentions $`h^2`$ for orders above $`S_G(h)`$ in a group, citing [Lambert, Lê and Plagne, proof of Theorem 7](https://arxiv.org/pdf/1508.02662#page=21). The cited argument obtains $`2h-i`$ with $`i=0`$ allowed, so that step only gives the threshold $`2h`$.

At $`h=3`$ an [earlier argument](https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/upper.md#scope-beyond-the-integers) already bounds the count by two under the same hypotheses. The interest here is the dependence on $`h`$ in general. This refinement for [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) leaves the possible values of $`S(h)`$ unchanged.

## Parameters and omissions

Set

```math
\begin{gathered}
d=2m^2,\qquad L=md,\qquad P=8m^2,\qquad G=(m+1)^d,
\\ J=2P+1+6L,\qquad B=2^{4G},\qquad N=B^{2^{J+1}}.
\end{gathered}
```

Suppose there is a set $`C`$ of $`2PN`$ deletions counted on the left. Split $`C`$ into $`2P`$ disjoint sides of size $`N`$. We use these sides for independent variables and may always choose omissions from the whole pool $`C`$.

Write $`B_c=A\setminus\{c\}`$. An omission at $`c\in C`$ is $`n\in T\setminus(h+m)B_c`$. We can require $`n-y\in hA`$ for finitely many prescribed inputs $`y\in H`$, since each excludes only finitely many choices in $`T`$. At the same time any finitely many outputs of the form $`n+g`$ can be put outside $`mC`$. When in $`mA`$, such outputs have at most $`m-1`$ terms from $`C`$ in any representation.

## Reflection and adding one term

In our arrays a tuple carries up to $`G`$ entries, indexed by labels. Each retained entry has a chosen representation in $`mA`$.

* **Ordinary reflection.** Choose $`c\in C`$ so that at least half the retained tuples avoid $`c`$ in all their chosen representations. Indeed each tuple excludes at most $`mG`$ choices and $`|C|\ge 2mG`$. Drop other tuples. Pick one omission $`n`$ at $`c`$ so that $`n-y\in hA`$ and $`n-c-y\notin mC`$ at all remaining entries $`y`$. Every representation of $`n-y`$ in $`hA`$ must use $`c`$, so $`n-c-y\in mA\setminus mC`$. This negates all entries and adds a common constant, losing no labels at tuples kept.
* **Adding one term.** Suppose a fixed $`c\in C`$ and a finite list satisfy $`y\in mB_c`$ and $`y+c\in(m+1)B_c`$ at each entry. Pick an omission $`n`$ at $`c`$ with $`n-y\in hA`$ throughout the list. Every representation of $`n-y`$ in $`hA`$ uses $`c`$ at least twice. With just one copy, replacing that copy together with $`y`$ by the second representation gives a forbidden sum. Hence $`n-2c-y\in(m-1)A`$. Add any $`v\in A`$ at each entry, allowing different choices at different labels and tuples. Apply ordinary reflection to this new array. Its retained entries have the form $`z'+y-v`$ with a common $`z'`$, and lie in $`mA\setminus mC`$.

Each omission is chosen after fixing the finite input list for that operation.

## Counting pairs on a side

Consider all $`r=2P`$ sides, of which $`p`$ have positive sign, $`1\le p\le P`$. At least $`\rho N^r`$ tuples are retained. Each retained tuple $`t`$ has a nonempty subset $`M_t`$ of a common label set of size at most $`G`$. For $`w\in M_t`$ the entries are

```math
y(t,w)=z+\sum_{i=1}^p x_i-\sum_{i=p+1}^{p+b} x_i+u_w
\ \in\ mA\setminus mC,\qquad t=(x_1,\ldots,x_r).
```

Here $`b`$ counts the negative positions. After reordering the coordinates, the last $`r-p-b`$ are unused. The offset $`u_w`$ depends only on the label. Indices count separately even when values coincide.

Choose for each retained $`t`$ a positive position $`i(t)`$ such that at most $`(m-1)|M_t|/p`$ labels use $`x_{i(t)}`$ in the chosen representations. This follows by summing over the $`p`$ distinct inputs. Partition the retained tuples by $`i(t)`$, $`M_t`$ and all coordinates except $`i(t)`$. There are at most $`p\,2^G N^{r-1}`$ classes. Cauchy–Schwarz on their sizes gives at least

```math
\frac{\rho^2 N^{r+1}}{p\,2^G}
```

ordered pairs $`(t,t')`$ in the same class. Delete pairs for which $`c=x'_{i(t)}`$ equals $`x_{i(t)}`$ or occurs in any chosen representation at $`t`$. This removes at most $`(1+mG)N^r`$ pairs, since $`t`$ and $`c`$ determine $`t'`$. Assume for now

```math
\rho^2 N\ \ge\ 2P\,2^G(1+mG).
```

At least half the lower bound on ordered pairs remains. There are at most $`pN`$ candidates for $`c`$, so one of them works for at least $`\rho^2 N^r/(2p^2 2^G)`$ distinct first tuples.

At each such $`t`$ keep the labels where the representation at $`t'`$ avoids $`c`$. At most $`(m-1)|M_t|/p`$ labels are lost since $`i(t')=i(t)`$ and $`M_{t'}=M_t`$. For a surviving label $`w`$ we have

```math
y(t,w)\in mB_c,\qquad
y(t,w)+c=y(t',w)+x_{i(t)}\in(m+1)B_c.
```

Thus the second operation gives the entries with $`-v`$ added, up to a common translation. We can take $`v`$ to be a previously unused coordinate of the tuple or prescribe one value $`v_w\in A`$ for each label. In either case the output density is at least

```math
\frac{\rho^2}{4p^2 2^G}\ \ge\ \frac{\rho^2}{B}.
```

We use this step only with $`p\ge m`$, so each remaining tuple still has a label.

## Filling a grid of labels

Set

```math
\epsilon=(m-1)/P,\qquad q=1-\epsilon.
```

Start with sums from $`m`$ sides and a single label. Reflect twice. A translate of these sums lies in $`mA\setminus mC`$ on at least a quarter of the tuples. Then make the following insertions and sign change.

1. Insert $`P`$ negative coordinates, one per step. Throughout, $`p=m`$ and the unique label cannot be lost at any retained tuple.
2. Reflect once. There are now $`P`$ positive positions and $`m`$ negative positions. Insert the remaining $`P-m`$ negative coordinates. From here on, even after a reflection interchanges the signs, there are $`P`$ positions of each sign. Each insertion therefore keeps at least a fraction $`q`$ of the labels at a retained tuple.
3. Copy each surviving entry to all $`G`$ labels $`w\in\{0,\ldots,m\}^d`$. Fix distinct $`a_1,\ldots,a_d,e\in C`$. For each $`i=1,\ldots,d`$ take $`m`$ steps indexed by $`k=1,\ldots,m`$. At label $`w`$ subtract $`a_i`$ if $`k\le w_i`$ and $`e`$ otherwise. After these $`L`$ insertions each retained tuple still has at least $`q^L G`$ labels. The offset at every surviving label is

```math
u_w=-\sum_{i=1}^d\big(w_i a_i+(m-w_i)e\big).
```

## Why the surviving sets must expand

Fix any retained tuple with these offsets. Write $`W`$ for its set of surviving labels. For some $`z_0`$ the entries $`s(w)=z_0+u_w`$ lie in $`mA\setminus mC`$ for $`w\in W`$.

Every axis-parallel line entirely in $`W`$ must have a point whose chosen representation uses its own mark. Otherwise, in direction $`i`$, let $`s`$ be the entry at $`w_i=m`$. At $`w_i=m-j`$ the value is $`s+ja_i-je`$. Appending $`j`$ copies of $`e`$ gives

```math
s+ja_i\in(m+j)B_{a_i}\qquad(0\le j\le m).
```

Choose an omission $`n`$ at $`a_i`$ with $`n-s\in hA`$ and $`n-s\ne ha_i`$. A representation of $`n-s`$ has some $`j\le m`$ copies of $`a_i`$. Keep its other terms and append the representation of $`s+ja_i`$. This contradicts the omission.

Each present point can account for at most $`m-1`$ complete lines, one per distinct mark in its representation. At least $`d|W|/(m+1)`$ lines meet $`W`$, so at least $`(d/(m+1)-(m-1))|W|`$ meet both $`W`$ and its complement. On each of these mixed lines there is an absent point one unit from a present point. Each absent point lies on at most $`d`$ lines. Thus the closed neighborhood $`W^+`$, including $`W`$ and all grid points one unit away along a single axis, satisfies

```math
|W^+|\ \ge\ \left(1+\frac1{m+1}-\frac{m-1}{d}\right)|W|
\ \ge\ (1+4\epsilon)|W|.
```

The last inequality uses $`1/(m+1)\ge(m-1)/m^2`$. This estimate applies even when very few labels survive.

## A round of expansion

There are at most $`2^G`$ possible label sets. Keep only tuples with the most frequent set $`W`$. This is one density step. For every $`w'\in W^+`$ choose a predecessor $`w\in W`$ and elements $`v_{w'},v'_{w'}\in A`$ with

```math
u_{w'}=u_w-v_{w'}+v'_{w'}.
```

For an increase in coordinate $`i`$ take $`a_i,e`$ in that order, and for a decrease reverse them. At an unchanged point take $`e,e`$. Relabel every retained tuple by $`W^+`$, copying the entry of the chosen predecessor to each new label. Several labels may copy the same entry. The choices depend only on the new label, so the replacement identity in the pair count still holds.

Subtract $`v`$, reflect, subtract $`v'`$, then reflect back. The signed coordinate part returns to its original value. Up to a common translation, each remaining entry now has the required offset $`u_{w'}`$. These four steps leave at least $`q^2|W^+|`$ labels per retained tuple. Including the first step of this round, the minimum guaranteed number of labels has increased by a factor at least $`q^2(1+4\epsilon)`$.

Repeat for $`L`$ rounds. The total number of steps after the initial double reflection is

```math
P+1+(P-m)+L+5L\ \le\ J.
```

## Checking the two counts

For the tuple count, $`m\le P\le G`$ since $`G\ge m^8`$ and $`m\ge2`$. Both $`4P^2 2^G`$ and $`2P\,2^G(1+mG)`$ are at most $`4G^3 2^G\le B`$ by $`2G\le2^G`$. Also $`N\ge2mG`$. After $`j`$ steps we may use the density

```math
\rho_j=B^{1-2^{j+1}}.
```

Indeed $`\rho_0\le 1/4`$ and $`\rho_{j+1}=\rho_j^2/B\le \rho_j/2^G`$, which accounts for both reflection and the choice of a common label set. For $`0\le j\lt J`$ we have $`\rho_j^2 N\ge B^2`$, verifying the pair count at every use. Thus at least one tuple survives.

For the label count this tuple has at least

```math
q^L G\,\big(q^2(1+4\epsilon)\big)^L
=G\big(q^3(1+4\epsilon)\big)^L\ \gt\ G
```

labels. Indeed $`0\lt\epsilon\le1/32`$ since $`4(m-1)\le m^2`$, so $`q^3(1+4\epsilon)\ge(1-3\epsilon)(1+4\epsilon)\gt 1`$. This is impossible. Hence there are fewer than $`2PN`$ bad deletions.

Finally, $`2P\le2^G`$ and $`\log_2 G=2m^2\log_2(m+1)\le2m^3`$. Thus

```math
\log_2(2PN)
\le 2^{J+4}G
\le 2^{14m^3+16m^2+5}
\le 2^{23m^3}.
```

The last inequality uses $`m\ge2`$. No sharpness is claimed.

## Verification and scope

The [earlier Lean proof](../../lean/Conjectures/GrekosUniformBound.lean) gives an existential constant. Here the bound is explicit. The new proof reuses the earlier definitions, reflection facts, repair argument and translatable-semigroup lemma.

- [GrekosDensityBound.lean](GrekosDensityBound.lean) proves the sharper count `(2 * P m) * N m` under the condition that for every $`g\in H`$ only finitely many $`n\in T`$ have $`n-g\notin T`$ (`relative_bound`). It deduces the displayed doubly exponential bound in the group and semigroup settings (`uniform_bound` and `semigroup_bound`).
- [GrekosDensityNat.lean](GrekosDensityNat.lean) transports the statement to $`\mathbb N`$, including finite complements and exact sumsets. The theorem `nat_bound` takes only $`h\ge3`$, $`A\subseteq\mathbb N`$ and cofiniteness of $`hA`$.

The [pair count](GrekosDensityPairs.lean) and [choice of an insertion](GrekosDensityCandidate.lean) use [the numerical estimates](GrekosDensity.lean) with $`Q=p\,2^G N^{r-1}`$, $`R=pN`$ and $`b_{\mathrm{drop}}=(1+mG)N^r`$. The function `D` gives $`1/\rho_j`$. In [the construction](GrekosDensityMoves.lean) all $`2P`$ sides are present from the start. An unused coordinate has coefficient zero. Initially the entries repeat the same value across the grid. One surviving label per tuple suffices until the [grid shifts](GrekosDensityShifts.lean) start, at which point we copy that entry to every label. The [line argument](GrekosDensityGrid.lean) now forces expansion. The [common label set](GrekosDensityThin.lean), [two insertions with opposite signs](GrekosDensityExpand.lean) and [strict gain](GrekosDensityGain.lean) combine in the [iteration](GrekosDensityRounds.lean).

From the repository root with the pinned Lean and Mathlib dependencies built, run

```sh
cd lean
lake env bash ../research/grekos-exact-order/verify_density.sh
```

The [script](verify_density.sh) compiles five existing modules and the sixteen density modules from source with warnings treated as errors. It checks all four conclusions against their stated hypotheses, audits 35 public theorems for axioms and replays the modules with `leanchecker`. The run on Lean 4.35.0 reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

OpenAI Codex developed this refinement for Clear1nsight. Separate Codex reviews checked the preceding fifth-power estimate, the new cubic argument, the stated thresholds in the primary sources and the correspondence with the Lean modules. The general exact-order question remains open.

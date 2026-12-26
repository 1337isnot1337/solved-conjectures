# A doubly exponential bound for deletions failing at order 2h − 1

**Theorem.** Let $`h\ge3`$, $`m=h-1`$ and let $`T`$ be an infinite subset of an abelian group $`H`$ with $`(T+g)\mathbin{\triangle}T`$ finite for every $`g\in H`$. If $`A\subseteq H`$ and $`T\setminus hA`$ is finite, then

```math
\#\{c\in A:T\setminus(2h-1)(A\setminus\{c\})\text{ is infinite}\}
\ \lt\ 2^{(64h)^{2(h-1)^2}}.
```

The iterated base-two logarithm of this upper bound is $`2(h-1)^2\log_2(64h)`$. We also give a more precise finite bound $`2PN`$ below.

Sums use exactly the stated number of terms with repetitions allowed. This includes translatable semigroups as in the [uniform extension](extension.md). We count both deletions that destroy the basis and those that raise the order past $`2h-1`$.

The [uniform argument](extension.md) gives a finite bound by iterating finite product Ramsey bounds. We keep the [original proof's](upper.md) two uses of an omission and the final line argument. We replace complete subproducts by a count of pairs differing in one coordinate. An [earlier quantitative proof](https://github.com/Clear1nsight/solved-conjectures/blob/62833e5ea1b8e7a3e6f14f84bde6ff79b3f719ec/research/grekos-exact-order/density.md) matched the sets of surviving grid points before pairing and bounded the total number of missing points. Its inner exponent was $`6m^5`$.

The [first cubic bound](https://github.com/Clear1nsight/solved-conjectures/blob/2fb8f91979d5a53eccdd9d0d9d6b7e255791ae47/research/grekos-exact-order/density.md) used grid expansion to reduce that exponent to $`23m^3`$. A [refinement](https://github.com/Clear1nsight/solved-conjectures/blob/553e4e766aeea73dbb68e6063b0387c8642e1d01/research/grekos-exact-order/density.md) counted present points on mixed lines and gave $`10m^3`$. The [centered construction](https://github.com/Clear1nsight/solved-conjectures/blob/be65193003fbaadcf98b758d9b985b02dd9aba82/research/grekos-exact-order/density.md) reached half the grid from its middle and gave $`m^3/4+O(m^{8/3})`$.

The key change here is that the terms inserted into the array can come from all of $`A`$. For any finite table of offsets $`u_w`$, the basis hypothesis gives a single $`z`$ such that $`z-u_w\in hA`$ for every label $`w`$. We can therefore realize the entire table up to translation in $`h`$ steps, independently of its dimension. The final line argument still uses the prescribed marks from the set of bad deletions.

[Bienvenu, Girard and Lê, Theorem 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) give much smaller bounds for orders **strictly greater than** $`2h`$. Here deletions of order exactly $`2h`$ also count. The paragraph preceding that theorem mentions $`h^2`$ for orders above $`S_G(h)`$ in a group, citing [Lambert, Lê and Plagne, proof of Theorem 7](https://arxiv.org/pdf/1508.02662#page=21). The cited argument obtains $`2h-i`$ with $`i=0`$ allowed, so that step only gives the threshold $`2h`$.

At $`h=3`$ an [earlier argument](https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/upper.md#scope-beyond-the-integers) already bounds the count by two under the same hypotheses. The interest here is the dependence on $`h`$ in general. This refinement for [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) leaves the possible values of $`S(h)`$ unchanged.

## Parameters and omissions

Set

```math
\begin{gathered}
d=(2m+1)(m-1),\qquad P=3d,\qquad G=(m+1)^d,\qquad L=m+1,
\\ J=2P-m+5L,\qquad B=2^{7G},\qquad N=B^{2^{J+1}}.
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
y(t,w)=z+\sum_{i=1}^p x_i-\sum_{i=p+1}^{p+p'} x_i+u_w
\ \in\ mA\setminus mC,\qquad t=(x_1,\ldots,x_r).
```

Here $`p'`$ counts the negative positions. After reordering the coordinates, the last $`r-p-p'`$ are unused. The offset $`u_w`$ depends only on the label. Indices count separately even when values coincide.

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

Thus the second operation gives the entries with $`-v`$ added, up to a common translation. We can take $`v`$ to be a previously unused coordinate of the tuple or prescribe one value $`v_w\in A`$ for each label. After this insertion we may reflect once more to negate the resulting entries, again up to a common translation. Either choice of sign now has output density at least

```math
\frac{\rho^2}{8p^2 2^G}.
```

The optional reflection preserves the labels at retained tuples. We use the insertion only with $`p\ge m`$, so every retained tuple still has a label.

## Filling a grid of labels

Set

```math
\epsilon=(m-1)/P,\qquad q=1-\epsilon.
```

Start with sums from $`m`$ sides and a single label. Reflect twice. A translate of these sums lies in $`mA\setminus mC`$ on at least a quarter of the tuples. Then proceed as follows.

1. Insert $`P`$ negative coordinates, one per step. Throughout, $`p=m`$ and the unique label cannot be lost at any retained tuple. Choose the reversed sign on the last insertion.
2. There are now $`P`$ positive positions and $`m`$ negative positions. Insert the remaining $`P-m`$ negative coordinates. From here on, even after a reflection interchanges the signs, there are $`P`$ positions of each sign. Each insertion therefore keeps at least a fraction $`q`$ of the labels at a retained tuple.
3. Copy each surviving entry to all $`G`$ labels in $`\mathcal G=\{0,\ldots,m\}^d`$. Choose distinct $`a_1,\ldots,a_d,e\in C`$. This is possible since $`d+1\le2P\le|C|`$. We want the offsets

```math
u_w=-\sum_{i=1}^d\big(w_i a_i+(m-w_i)e\big).
```

### Any finite table of offsets in one batch

For each $`w`$ the set of $`z\in T`$ with $`z-u_w\notin hA`$ is finite. Indeed we may exclude the finitely many $`z`$ with $`z-u_w\notin T`$ and the translate $`\{u_w\}+(T\setminus hA)`$. Exclude these sets simultaneously for all labels. Since $`T`$ is infinite, we can choose a single remaining $`z`$ and fix representations

```math
z-u_w=v_{1,w}+\cdots+v_{L,w},\qquad v_{j,w}\in A,\qquad L=h.
```

At step $`j`$ subtract $`v_{j,w}`$ at every surviving label $`w`$ and keep the original signs. These terms are fixed independently of the tuple, so each positive position still satisfies the replacement identity in the pair count. A term may equal the candidate chosen for that step. It enters only after the two copies of the candidate have been removed.

After $`L`$ insertions each surviving tuple retains at least $`q^L G`$ labels. At each retained label the total offset is $`u_w-z`$. Absorb $`-z`$ into the common translation. The resulting array has precisely the required offsets on its surviving labels. Different labels may give equal group values.

## Why the surviving sets must expand

Fix any retained tuple with these offsets. Write $`W`$ for its set of surviving labels. For some $`z_0`$ the entries $`s(w)=z_0+u_w`$ lie in $`mA\setminus mC`$ for $`w\in W`$.

Every axis-parallel line entirely in $`W`$ must have a point whose chosen representation uses its own mark. Otherwise, in direction $`i`$, let $`s`$ be the entry at $`w_i=m`$. At $`w_i=m-j`$ the value is $`s+ja_i-je`$. Appending $`j`$ copies of $`e`$ gives

```math
s+ja_i\in(m+j)B_{a_i}\qquad(0\le j\le m).
```

Choose an omission $`n`$ at $`a_i`$ with $`n-s\in hA`$ and $`n-s\ne ha_i`$. A representation of $`n-s`$ has some $`j\le m`$ copies of $`a_i`$. Keep its other terms and append the representation of $`s+ja_i`$. This contradicts the omission.

Write $`W^+`$ for the closed neighborhood of $`W`$, including all grid points one unit away along a single axis. Let $`\partial W=W^+\setminus W`$. Each present point can account for at most $`m-1`$ complete lines, one per distinct mark in its representation. Every mixed line, meaning one that meets both $`W`$ and its complement, contains a point of $`\partial W`$. Each such boundary point lies on at most $`d`$ lines.

Count incidences of present points with lines. A complete line contributes $`m+1`$ incidences. A mixed line contributes at most $`m`$. Hence

```math
d|W|\ \le\ (m+1)(m-1)|W|+md|\partial W|.
```

Since $`d-(m+1)(m-1)=m(m-1)`$, this gives

```math
|W^+|\ \ge\ \left(1+\frac{m-1}{d}\right)|W|
=(1+3\epsilon)|W|.
```

The estimate applies even when very few labels survive.

## A round of expansion

There are at most $`2^G`$ possible label sets. Keep only tuples with the most frequent set $`W`$. This costs a factor of at most $`2^G`$ in density, which we include in the next insertion. For every $`w'\in W^+`$ choose a predecessor $`w\in W`$ and elements $`v_{w'},v'_{w'}\in A`$ with

```math
u_{w'}=u_w-v_{w'}+v'_{w'}.
```

For an increase in coordinate $`i`$ take $`a_i,e`$ in that order, and for a decrease reverse them. At an unchanged point take $`e,e`$. Relabel every retained tuple by $`W^+`$, copying the entry of the chosen predecessor to each new label. Several labels may copy the same entry. The choices depend only on the new label, so the replacement identity in the pair count still holds.

Subtract $`v`$ and negate, then subtract $`v'`$ and negate again. The signed coordinate part returns to its original value. Up to a common translation, each remaining entry now has the required offset $`u_{w'}`$. These two insertions leave at least $`q^2|W^+|`$ labels per retained tuple. The minimum guaranteed number of labels has thus increased by a factor of at least $`q^2(1+3\epsilon)`$.

Repeat for $`2L`$ rounds. There are $`P+(P-m)+L+2(2L)=J`$ insertions in all.

## Checking the two counts

For the tuple count we have $`m\le d\le P\le6(m+1)^2\le (m+1)^5\le G`$, since $`m\ge2`$ and $`d\ge5`$. Put

```math
C_1=2P\,2^G(1+mG),\qquad C_2=4P^2 2^G.
```

Both are at most $`4G^3 2^G\le 2^{4G}`$ by $`2G\le 2^G`$. Thus $`2\cdot 2^{2G} C_i\le B`$ for both costs. Also $`N\ge B\ge C_1\ge 2mG`$.

After $`j`$ insertions we may use the density

```math
\rho_j=B^{1-2^{j+1}}.
```

Indeed $`\rho_0\le 1/4`$. Before the next insertion we may choose a common label set, leaving density $`\rho\ge\rho_j/2^G`$. For $`0\le j\lt J`$ we have $`\rho_j^2N\ge B^2`$, so $`\rho^2N\ge C_1`$ as required for pairing. Even with the extra reflection, the output density is at least

```math
\frac{\rho^2}{2C_2}\ \ge\ \frac{\rho_j^2}{B}=\rho_{j+1}.
```

Thus at least one tuple survives. For the label count this tuple has at least

```math
q^L G\,\big(q^2(1+3\epsilon)\big)^{2L}
=G\big(q^5(1+3\epsilon)^2\big)^L
```

labels. Here $`0\lt\epsilon=1/(3(2m+1))\le1/15`$. Consequently

```math
q^2(1+3\epsilon)=1+\epsilon-5\epsilon^2+3\epsilon^3
\ge 1+\frac{2\epsilon}{3}
```

and

```math
q^5(1+3\epsilon)^2
\ge q\left(1+\frac{2\epsilon}{3}\right)^2
=1+\frac{\epsilon}{9}(3-8\epsilon-4\epsilon^2)\gt1.
```

The tuple would have more than $`G`$ labels. Hence there are fewer than $`2PN`$ bad deletions.

Finally $`2P\le 2^G`$, $`J=12m^2-2m-1`$, and $`d\le2m^2`$, so

```math
\log_2(2PN)\le G+7G\,2^{J+1}
\le 2^{J+4}G
\le 2^{12m^2}(m+1)^{2m^2}
=(64h)^{2m^2}.
```

This proves the stated estimate. It implies the earlier uniform bound $`2^{2^{10m^3}}`$ at every order since $`h=m+1\le2^m`$ and $`2m^2(6+m)\le10m^3`$.

## Verification and scope

The [earlier Lean proof](../../lean/Conjectures/GrekosUniformBound.lean) gives an existential constant. Here the bound is explicit. The new proof reuses the earlier definitions, reflection facts, repair argument and translatable-semigroup lemma.

- [GrekosDensityBound.lean](GrekosDensityBound.lean) proves the sharper count $`2PN`$ under the condition that for every $`g\in H`$ only finitely many $`n\in T`$ have $`n-g\notin T`$ (`relative_bound`). The theorems `uniform_rate` and `semigroup_rate` give the displayed bound for the group and translatable semigroup settings.
- [GrekosDensityNat.lean](GrekosDensityNat.lean) transports the statement to $`\mathbb N`$, including finite complements and exact sumsets. The theorem `nat_rate` takes only $`h\ge3`$, $`A\subseteq\mathbb N`$ and cofiniteness of $`hA`$.
- [GrekosDensity.lean](GrekosDensity.lean) verifies the numerical inequalities `pool_rate` and `pool_size`. All three earlier conclusions with inner exponent $`10m^3`$ remain available.

The [pair count](GrekosDensityPairs.lean) and [choice of an insertion](GrekosDensityCandidate.lean) use [the numerical estimates](GrekosDensity.lean) with $`Q=p\,2^G N^{r-1}`$, $`R=pN`$ and $`b_{\mathrm{drop}}=(1+mG)N^r`$. The function `D` gives $`1/\rho_j`$. In [the construction](GrekosDensityMoves.lean) all $`2P`$ sides are present from the start. An unused coordinate has coefficient zero. Initially the entries repeat the same value across the grid. One surviving label per tuple suffices until the [grid shifts](GrekosDensityShifts.lean) start, at which point we copy that entry to every label. The theorem `attach_offsets` realizes any prescribed offset function on the label set in $`m+1`$ insertions. The [line argument](GrekosDensityGrid.lean) forces expansion. Its count includes the boundary itself on the left, which gives the same mixed-line estimate after subtraction. The [common label set](GrekosDensityThin.lean), [two insertions with sign changes](GrekosDensityExpand.lean) and [strict gain](GrekosDensityGain.lean) combine in the [iteration](GrekosDensityRounds.lean).

From the repository root with the pinned Lean and Mathlib dependencies built, run

```sh
cd lean
lake env bash ../research/grekos-exact-order/verify_density.sh
```

The [script](verify_density.sh) compiles five existing modules and the sixteen density modules from source with warnings treated as errors. It checks seven deletion bounds and one parameter estimate against their stated hypotheses, audits 42 public theorems for axioms and replays the modules with `leanchecker`. The run on Lean 4.35.0 reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

OpenAI Codex developed this refinement for Clear1nsight. Earlier Codex reviews checked the fifth-power estimate, the first cubic argument and the stated thresholds in the primary sources. The general exact-order question remains open.

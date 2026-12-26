# A doubly exponential bound for deletions failing at order 2h − 1

**Theorem.** Let $`h\ge3`$, $`m=h-1`$ and let $`T`$ be an infinite subset of an abelian group $`H`$ with $`(T+g)\mathbin{\triangle}T`$ finite for every $`g\in H`$. If $`A\subseteq H`$ and $`T\setminus hA`$ is finite, then

```math
\#\{c\in A:T\setminus(2h-1)(A\setminus\{c\})\text{ is infinite}\}
\ \lt\ 2^{2^{6m^5}}.
```

Sums use exactly the stated number of terms with repetitions allowed. This includes translatable semigroups as in the [uniform extension](extension.md). We count both deletions that destroy the basis and those that raise the order past $`2h-1`$.

The [uniform argument](extension.md) gives a finite bound by iterating finite product Ramsey bounds. We keep the [original proof's](upper.md) two uses of an omission and the final line argument. We replace complete subproducts by a count of pairs differing in one coordinate. In the final steps we track the set of surviving grid points at each tuple. Matching these sets before pairing makes the losses add.

[Bienvenu, Girard and Lê, Theorem 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) give much smaller bounds for orders **strictly greater than** $`2h`$. Here deletions of order exactly $`2h`$ also count. The paragraph preceding that theorem mentions $`h^2`$ for orders above $`S_G(h)`$ in a group, citing [Lambert, Lê and Plagne, proof of Theorem 7](https://arxiv.org/pdf/1508.02662#page=21). The cited argument obtains $`2h-i`$ with $`i=0`$ allowed, so that step only gives the threshold $`2h`$.

At $`h=3`$ an [earlier argument](https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/upper.md#scope-beyond-the-integers) already bounds the count by two under the same hypotheses. The interest here is the dependence on $`h`$ in general. This refinement for [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) leaves the possible values of $`S(h)`$ unchanged.

## Parameters and omissions

Set

```math
\begin{gathered}
d=2m^2,\qquad L=md,\qquad P=4m^5,\qquad G=(m+1)^d,
\\ J=P+1+L,\qquad B=2^{4G},\qquad N=B^{2^{J+1}}.
\end{gathered}
```

Suppose there is a set $`C`$ of $`(P+m)N`$ deletions counted on the left. Split $`C`$ into $`P+m`$ disjoint sides of size $`N`$. We use these sides for independent variables and may always choose omissions from the whole pool $`C`$.

Write $`B_c=A\setminus\{c\}`$. An omission at $`c\in C`$ is $`n\in T\setminus(h+m)B_c`$. We can require $`n-y\in hA`$ for finitely many prescribed inputs $`y\in H`$, since each excludes only finitely many choices in $`T`$. At the same time any finitely many outputs of the form $`n+g`$ can be put outside $`mC`$. When in $`mA`$, such outputs have at most $`m-1`$ terms from $`C`$ in any representation.

## Reflection and adding one term

In our arrays a tuple carries up to $`G`$ entries, indexed by labels. Each retained entry has a chosen representation in $`mA`$.

* **Ordinary reflection.** Choose $`c\in C`$ so that at least half the retained tuples avoid $`c`$ in all their chosen representations. Indeed each tuple excludes at most $`mG`$ choices and $`|C|\ge 2mG`$. Drop other tuples. Pick one omission $`n`$ at $`c`$ so that $`n-y\in hA`$ and $`n-c-y\notin mC`$ at all remaining entries $`y`$. Every representation of $`n-y`$ in $`hA`$ must use $`c`$, so $`n-c-y\in mA\setminus mC`$. This negates all entries and adds a common constant, losing no labels at tuples kept.
* **Adding one term.** Suppose a fixed $`c\in C`$ and a finite list satisfy $`y\in mB_c`$ and $`y+c\in(m+1)B_c`$ at each entry. Pick an omission $`n`$ at $`c`$ with $`n-y\in hA`$ throughout the list. Every representation of $`n-y`$ in $`hA`$ uses $`c`$ at least twice. With just one copy, replacing that copy together with $`y`$ by the second representation gives a forbidden sum. Hence $`n-2c-y\in(m-1)A`$. Add any $`v\in A`$ at each entry, allowing different choices at different labels or making new tuples for different choices. Apply ordinary reflection to this new array. Its retained entries have the form $`z'+y-v`$ with a common $`z'`$, and lie in $`mA\setminus mC`$.

Each omission is chosen after fixing the finite input list for that operation.

## Counting pairs on a side

Consider a product of $`r`$ sides, of which $`p`$ have positive sign, $`1\le p\le P`$. At least $`\rho N^r`$ tuples are retained. Each retained tuple $`t`$ has a nonempty subset $`M_t`$ of a common label set of size at most $`G`$. For $`w\in M_t`$ the entries are

```math
y(t,w)=z+\sum_{i=1}^p x_i-\sum_{i=p+1}^r x_i+u_w
\ \in\ mA\setminus mC,\qquad t=(x_1,\ldots,x_r).
```

Here $`u_w`$ depends only on the label. Indices count separately even when values coincide.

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

Thus the second operation gives the entries with $`-v`$ added, up to a common translation. We can append a negative variable $`v`$ ranging over a fresh side or prescribe a value $`v_w\in A`$ for each label. In the first case the tuple count before ordinary reflection is multiplied by $`N`$, as is the size of the ambient product. In either case the output density is at least

```math
\frac{\rho^2}{4p^2 2^G}\ \ge\ \frac{\rho^2}{B}.
```

We use this step only with $`p\ge m`$, so each remaining tuple still has a label.

## Growing the array

Start with sums from $`m`$ sides and a single label. Reflect twice, so a translate of these sums lies in $`mA\setminus mC`$ on at least a quarter of the tuples. Perform the following $`J`$ steps.

1. Append $`P`$ negative variables on fresh sides, one per step. Throughout, $`p=m`$ and the unique label cannot be lost.
2. Reflect once and reorder the coordinates. There are now $`P`$ positive positions and $`m`$ negative positions.
3. Give each retained tuple the $`G`$ labels $`w\in\{0,\ldots,m\}^d`$, all initially copies of its entry. Fix distinct $`a_1,\ldots,a_d\in C`$ and $`e\in A`$ different from them. For each $`i=1,\ldots,d`$ take $`m`$ steps indexed by $`b=1,\ldots,m`$. At label $`w`$ use $`v_w=a_i`$ if $`b\le w_i`$ and $`v_w=e`$ otherwise. This gives $`L`$ steps with $`p=P`$. Each loses at most $`(m-1)G/P`$ labels per retained tuple.

For the density check, $`m\le P\le G`$ since $`G\ge m^8`$ and $`m\ge2`$. Both $`4P^2 2^G`$ and $`2P\,2^G(1+mG)`$ are at most $`4G^3 2^G\le B`$ by $`2G\le2^G`$. Also $`N\ge2mG`$. After $`j`$ steps we may use

```math
\rho_j=B^{1-2^{j+1}}.
```

Indeed $`\rho_0\le 1/4`$ and $`\rho_{j+1}=\rho_j^2/B\le\rho_j/2`$, so this also covers the single reflection. For $`0\le j\lt J`$ we have $`\rho_j^2 N\ge B^2`$, verifying the pair count at each use. At least one tuple survives.

## Recovering a line

Fix a surviving tuple. For some $`z_0`$ the entries

```math
s(w)=z_0-\sum_{i=1}^d\big(w_i a_i+(m-w_i)e\big)
```

lie in $`mA\setminus mC`$ except possibly at $`L(m-1)G/P`$ missing labels. Among the $`dG/(m+1)`$ axis-parallel lines, a missing label spoils at most $`d`$ lines. At a present label mark a line in direction $`i`$ spoiled if the chosen representation uses $`a_i`$. This spoils at most $`m-1`$ lines per present label. The number spoiled divided by $`G`$ is at most

```math
dL(m-1)/P+(m-1)=2m-2\ \lt\ d/(m+1).
```

On an unspoiled line in direction $`i`$ let $`s`$ be the entry at $`w_i=m`$. At $`w_i=m-j`$ the value is $`s+ja_i-je`$. Appending $`j`$ copies of $`e`$ gives $`s+ja_i\in(m+j)B_{a_i}`$ for every $`0\le j\le m`$.

Choose an omission $`n`$ at $`a_i`$ with $`n-s\in hA`$ and $`n-s\ne ha_i`$. A representation of $`n-s`$ has some $`j\le m`$ copies of $`a_i`$. Keep its other terms and append the representation of $`s+ja_i`$. This contradicts the omission, proving the count is less than $`(P+m)N`$.

Finally, $`\log_2 G=2m^2\log_2(m+1)\le2m^3`$. Hence

```math
\log_2((P+m)N)
\le 2^{J+4}G
\le 2^{4m^5+4m^3+5}
\le 2^{6m^5}.
```

The last inequality uses $`m\ge2`$. No sharpness is claimed.

## Verification and scope

This is a written proof by OpenAI Codex for Clear1nsight. A separate Codex reviewer checked the argument and read the nine public Lean statements. There has been no external refereeing.

[GrekosDensity.lean](GrekosDensity.lean) proves the pair inequality from the class sizes and discard bound, the accumulation of missing labels, the numerical line inequality and the parameter estimates for every $`m\ge2`$. In `pair_selection` take $`Q=p\,2^G N^{r-1}`$, $`R=pN`$ and $`b=(1+mG)N^r`$. The function `D` gives $`1/\rho_j`$. The array construction, interpretation of the pairs, incidence count and deduction of the deletion theorem remain written.

The existing [Lean uniform bound](../../lean/Conjectures/GrekosUniformBound.lean) gives an existential constant. The new estimates use Mathlib's `Finset.sum_mul_sq_le_sq_mul_sq` and `Finset.exists_le_of_sum_le` with the repository's pinned Lean and Mathlib. To reproduce the [checks](verify_density.sh) from the repository root with the Lean dependencies built, run

```sh
cd lean
lake env bash ../research/grekos-exact-order/verify_density.sh
```

The module compiled with warnings treated as errors on Lean 4.35.0. The nine axiom checks reported only subsets of `propext`, `Classical.choice` and `Quot.sound`. The module replayed with `leanchecker`.

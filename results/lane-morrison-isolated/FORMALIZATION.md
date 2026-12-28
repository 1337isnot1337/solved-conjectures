# Lean formalization of the isolated-edge theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3740) with Claude Opus 5.6.

The Lean module proves every theorem of the written note, including the extension theorem, the coloring lemma behind it and the sharpness of its order. No published theorem is assumed.

[Lean source](../../lean/Conjectures/LaneMorrisonIsolated.lean). The supporting files are in [the folder of the same name](../../lean/Conjectures/LaneMorrisonIsolated).

## What the definitions model

The definitions are in [Defs.lean](../../lean/Conjectures/LaneMorrisonIsolated/Defs.lean).

- `IsProper G c`: the coloring $`c`$ gives different colors to different edges of $`G`$ at a common vertex. Colorings are functions on `Sym2 V`, and only their values on edges matter.
- `IsRainbowCopy G c H φ`: the map $`\varphi`$ is injective, sends edges of $`H`$ to edges of $`G`$, and gives different colors to the images of different edges. Copies need not be induced.
- `Forces G H`: every proper coloring of $`G`$ with natural numbers as colors contains a rainbow copy of $`H`$. For finite $`G`$, `Forces.exists_copy` extends this to every palette.
- `IsSaturated G H`: $`G`$ does not force $`H`$, but every graph obtained by adding one missing edge does. This is the definition of Lane and Morrison.
- `satNumber n H`: the least number of edges of a saturated graph on $`n`$ vertices, that is $`\mathrm{sat}^*(n,H)`$. As a natural-number infimum it would be zero if there were no saturated graph. For $`H=K_k`$ with $`k\ge 2`$, `saturatedSizes_nonempty` shows that one always exists.

The graph $`K_k`$ is `(⊤ : SimpleGraph (Fin k))`, and disjoint union is Mathlib's `⊕g`.

## Isolated edges

Each statement holds for all sufficiently large $`k`$.

- `isolated_edge`: a finite graph forces $`K_k`$ if and only if it forces $`K_k\sqcup K_2`$. The two targets have the same saturated graphs, and $`\mathrm{sat}^*(n,K_k\sqcup K_2)=\mathrm{sat}^*(n,K_k)`$ for every $`n`$.
- `exists_disjoint_edge`: if $`G`$ forces $`K_k`$, then in every proper coloring of $`G`$, every rainbow $`K_k`$ has a disjoint edge of $`G`$ whose color is not used on the clique.
- `satNumber_linear`: for every $`n\ge k`$, twice the number $`\mathrm{sat}^*(n,K_k\sqcup K_2)`$ is at least $`(k-2)n`$. There is also a constant $`C`$, depending on $`k`$, such that $`\mathrm{sat}^*(n,K_k\sqcup K_2)\le Cn`$ for every $`n`$.

The theorem `lane_morrison_question_5_7` is the negative answer to Question 5.7. It states that not every finite graph $`H`$ with a component consisting of a single edge has $`\mathrm{sat}^*(n,H)`$ bounded in $`n`$.

## The extension theorem

`extension_theorem` fixes an integer $`h\ge 2`$ and gives a constant $`b\gt 0`$ depending only on $`h`$. For all sufficiently large $`k`$, let $`F`$ be any graph whose components have at most $`h`$ vertices and whose order satisfies

```math
|V(F)|\le \frac{b k^3}{\log k}.
```

If a finite graph $`G`$ forces $`K_k`$, then in every proper coloring of $`G`$, with any palette, every rainbow $`K_k`$ extends to a rainbow $`K_k\sqcup F`$ with the same clique. Hence $`K_k`$ and $`K_k\sqcup F`$ have the same finite forcing hosts, the same saturated graphs and the same saturation numbers.

Two steps of the proof are theorems of their own.

- `exists_coloring` is the coloring lemma. For $`0\lt\eta\lt 1/2`$ there is $`a\gt 0`$ such that, for large $`k`$, every finite graph of maximum degree at most $`ak^3/\log k`$ has a proper coloring in which no connected induced subgraph on at most $`k`$ vertices with at least $`\eta k^2`$ edges is rainbow.
- `exists_clique_after_deletion` is the deletion claim. For $`s\ge 2`$ there is $`a\gt 0`$ such that, for large $`k`$, a graph forcing $`K_k`$ still contains a $`K_s`$ after deleting at most $`ak^3/\log k`$ vertices and then the edges of a subgraph of maximum degree at most $`ak^3/\log k`$.

The case $`s=2`$ is `exists_not_forces_of_degree_le`: for large $`k`$, a finite graph of maximum degree at most $`ak^3/\log k`$ does not force $`K_k`$. This is Alon's theorem, which the short written proof cites.

## Sharpness

- `forcingOrder_bounds`: let $`N(k)`$ be the least $`n`$ such that every proper coloring of $`K_n`$ contains a rainbow $`K_k`$. There are constants $`a,C\gt 0`$ such that, for all large $`k`$,

```math
\frac{a k^3}{\log k}\le N(k)\le \frac{C k^3}{\log k}.
```

- `matching_threshold`: there are constants $`b,C\gt 0`$ such that the following holds for all large $`k`$. Adding a matching of at most $`bk^3/\log k`$ edges to $`K_k`$ does not change the finite forcing hosts. Some complete graph forces $`K_k`$ but does not force $`K_k`$ together with a matching of $`m`$ edges for any $`m\ge Ck^3/\log k`$.
- `not_forces_matching`: if $`n\lt k+2m`$, then $`K_n`$ does not force $`K_k`$ together with a matching of $`m`$ edges.

## Differences from the written proof

- The written proof cites theorems of Alon, of Babai, and of Alon, Lefmann and Rödl. The Lean proof does not use them as hypotheses. The isolated-edge case is the extension theorem with $`h=2`$. The lower bound for $`N(k)`$ follows from the deletion claim.
- The upper bound for $`N(k)`$ is `exists_forces_top`. Its proof chooses vertices one at a time with random weights and controls the process by an exponential potential.
- The coloring lemma uses an averaging bound in place of the bounded differences and Chernoff inequalities. It reuses the [lopsided local lemma](https://github.com/1337isnot1337/solved-conjectures/blob/b99d8078cd62c20d8b3573d0ee5d0e3b8c098a29/lean/Conjectures/YanPengSparsePerfection/LLL.lean#L55-L63) that [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed with Claude Opus 5.5 in [the Yan–Peng formalization](https://github.com/1337isnot1337/solved-conjectures/pull/2635).
- The linear upper bound for the saturation numbers is proved directly instead of being cited from Lane and Morrison.

The constants are not optimized. The comparison of $`K_k`$ with $`K_k\sqcup F`$ is proved only for sufficiently large $`k`$, with no explicit threshold. The module does not treat the variant in which a coloring is fixed before the missing edge is added.

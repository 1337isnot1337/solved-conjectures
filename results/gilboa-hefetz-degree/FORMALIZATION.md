# Lean formalization of the Gilboa–Hefetz comparison

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3371) with Claude Sonnet 5.6.

The [Lean source](../../lean/Conjectures/GilboaHefetzDegree.lean), namespace `GilboaHefetzDegree`, formalizes the theorem of the written proof, the two exact thresholds and the strict comparison. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

Graphs are Mathlib's `SimpleGraph`.

* `IsProperColoring G c`: the map $`c`$ on unordered pairs gives different colors to different edges of $`G`$ at a common vertex.
* `HasRainbowCopy G H c`: there is an injective graph homomorphism from $`H`$ to $`G`$ whose edge images have different colors. The copy need not be induced.
* `Forces G H`: every proper coloring of $`G`$ with natural-number colors has a rainbow copy of $`H`$. For finite $`G`$ this implies the same for colors of any type (`Forces.hasRainbowCopy`).
* `biclique s t` is $`K_{s,t}`$.
* `AR H`, `ARd H` and `f s t` are the infima of the sets `localForcing H` (orders of forcing complete graphs), `degreeForcing H` (maximum degrees of forcing graphs on vertex sets `Fin m`) and `balancedForcing (biclique s t)` (part sizes of forcing balanced complete bipartite graphs). By `maxDegree_mem_degreeForcing`, a forcing graph on any finite vertex type counts towards `ARd`.

## Statements

* `exists_rainbow_of_card`: for every $`t\ge3`$, every proper edge-coloring of the complete graph on a set of $`3t-2`$ vertices, with colors of any type, contains a rainbow $`K_{2,t}`$.
* `mem_degreeForcing`, `ARd_le`, `AR_le`: for every $`t\ge3`$, $`AR_d(K_{2,t})\le3t-3`$ and $`AR(K_{2,t})\le3t-2`$.
* `forces_balanced`, `f_le`: for every $`t\ge2`$, $`K_{3t-2,3t-2}`$ forces a rainbow $`K_{2,t}`$.
* `ternary_no_rainbow`, `not_forces_complete`, `not_forces_balanced`: the sum coloring over $`\mathbb F_3^{r+1}`$. No complete graph of order at most $`3^{r+1}`$, and no $`K_{n,n}`$ with $`n\le3^{r+1}`$, forces a rainbow $`K_{2,3^r+1}`$.
* `isLeast_localForcing`: for $`t=3^r+1`$ with $`r\ge1`$, the least order of a forcing complete graph is $`3t-2`$.
* `isLeast_balancedForcing`: for $`t=3^r+1`$ with any $`r\ge0`$, the least forcing part size is $`3t-2`$.
* `comparison`: for $`t=3^r+1`$ with $`r\ge1`$,

```math
AR_d(K_{2,t})\le 3t-3\lt 3t-2=AR(K_{2,t})=f(2,t).
```

* `infinite_strict`: $`AR_d(K_{2,t})\lt f(2,t)`$ for infinitely many $`t`$.
* `example_K24`: $`K_{10}`$ forces a rainbow $`K_{2,4}`$, $`K_{9,9}`$ does not, and both have maximum degree nine.

**Lean excerpt**

```lean
theorem exists_rainbow_of_card {V C : Type*} [Fintype V] {t : ℕ} (ht : 3 ≤ t)
    (hV : Fintype.card V = 3 * t - 2) (c : Sym2 V → C)
    (hc : IsProperColoring (⊤ : SimpleGraph V) c) :
    HasRainbowCopy ⊤ (biclique 2 t) c
```

## Relation to the written proof

The proof follows the written one: palette reduction, completion to a symmetric Latin square, cycle structure and signs of the relative row permutations, and the two counts of long paths. Two steps are shorter.

* The two-row test is proved by induction on digraphs with in-degree and out-degree at most one (`exists_indep`), without listing path and cycle components.
* In the upper bound for the number of long paths, each long path with its center on an outside three-cycle is sent injectively to a reverse five-cycle record (inside `Latin.impossible`, using `Latin.reverse`). The configuration with two reversed three-cycles therefore needs no separate argument. The written $`K_{3,3}`$ step is stated separately as `reversed_pair_k33`.

## Further statements

- `ARd_le_AR_sub_one`: $`AR_d(H)\le AR(H)-1`$ for every $`H`$ that some complete graph forces.
- `reversed_pair_k33`: the $`K_{3,3}`$ step for any symmetric table with injective rows.
- `Latin.reverse_five`: the written claim with its explicit five-cycle.

## Not covered

The exact value of $`AR_d(K_{2,t})`$ is not determined, as in the written result. The inequalities of Gilboa and Hefetz between $`AR_d`$, $`f`$ and $`g`$ and the threshold $`g`$ are not formalized. The script `check.py` is not reproduced; its conclusion for $`K_{10}`$ is the case $`t=4`$ of `exists_rainbow_of_card`.

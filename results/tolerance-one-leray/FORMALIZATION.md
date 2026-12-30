# Lean formalization of Leray numbers of tolerance complexes

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3919) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

[Lean source](../../lean/Conjectures/ToleranceOneLeray.lean) · [Main proof](PROOF.md) · [Collapsibility](COLLAPSE.md)

All theorems, propositions and stated consequences of the two written proofs are proved in Lean, in the namespace `ToleranceOneLeray`. Lemmas 4 and 5 of the main proof, which are auxiliary statements on modules, are replaced by other arguments and are not formalized in their generality. No published theorem is assumed. The theorem of Wegner on collapsible complexes, the case of the theorem of Kalai and Meshulam that is used, the nerve theorem for convex sets in the form that is needed, the theorem of Dirac on chordal graphs and the formula of Hochster for the regularity are proved in the modules.

The section on the method below explains how the Lean proof works directly with chains.

## What the definitions model

The ground set is a finite type `V`. A complex is a set `K` of finite subsets of `V` with `Down K`, that is, closed under taking subsets. It may be void, and points of `V` need not be vertices. The field `k` is arbitrary.

* `IsLeray k K d`: for every $`W\subseteq V`$ and every $`i\ge d`$, each reduced simplicial $`i`$-cycle of $`K[W]`$ over $`k`$ is a boundary. A chain is a function on the finite subsets, and the dimension $`i`$ belongs to the faces with $`i+1`$ elements. The definition asks for this for every order of the points. `isLeray_iff` shows that one order is enough.
* `lerayNumber k K`: the least $`d\ge0`$ such that $`K`$ is $`d`$-Leray. It is 0 for the void complex.
* `tolerance K t`: the complex $`T_t(K)`$, the sets $`\sigma`$ that contain a face $`\eta`$ of $`K`$ with $`|\sigma\setminus\eta|\le t`$.
* `linkIntersection Λ T`: the complex $`R`$ of Theorem 1, the sets $`F`$ outside $`T`$ such that $`F\cup(T\setminus v)`$ is in $`\Lambda`$ for every $`v\in T`$.
* `missing K Y`: the family $`\mathcal E_Y`$ of Section 3.
* `RegLE ε A m`: the family $`\mathcal A`$ has regularity at most $`m`$. For every $`W`$ the relative homology of the members of $`\mathcal A`$ inside $`W`$ vanishes at the sets with more than $`m`$ elements. Here `ε` is a system of signs for the boundary map. The written proof uses the dual cochain complex. Over a field the two conditions are equivalent, and `RelExact.dual` proves the direction needed for the upper bounds. `RegLE.exists_cobd` and `proposition_six_cochains` state the bounds in the cochain form.
* `ElemCollapse e K K'`, `Collapses e K K'`, `IsCollapsible e K`: an elementary $`e`$-collapse, a sequence of them, and a sequence that ends at the void complex.
* `nerve A`: the finite sets of indices whose members of the family `A` have a common point.

## The bound for tolerance one

**Lean excerpt**

```lean
theorem theorem_one {Λ : Set (Finset V)} (hΛ : Down Λ) {e : ℕ} (h : IsLeray k Λ e)
    {T : Finset V} (hT : 1 ≤ #T) (hTΛ : T ∉ Λ) (hR : (linkIntersection Λ T).Nonempty) :
    #T ≤ e + 1 ∧ lerayNumber k (linkIntersection Λ T) ≤ #T * (e + 1 - #T)

theorem theorem_two {K : Set (Finset V)} (hK : Down K) {d : ℕ} (h : IsLeray k K d) :
    lerayNumber k (tolerance K 1) ≤ (d + 3) ^ 2 / 4 - 1
```

`theorem_one` is Theorem 1, the positive answer to Question 6.2 of Selvaraja. `theorem_two` is Theorem 2, Conjecture 1.3 of Kim and Lew for tolerance one:

```math
L(T_1(K))\le\left\lfloor\frac{(d+3)^2}{4}\right\rfloor-1 .
```

The division in Lean is the division of natural numbers, which rounds down. The Erdős–Gallai number $`\eta(d+1,2)`$ is not defined in Lean. The bound is stated with its known value.

`proposition_six` is Proposition 6. If $`K`$ is $`d`$-Leray, $`Y`$ is a nonempty set with $`r`$ points and $`\mathcal E_Y`$ is not empty, then $`r\le d+1`$ and the regularity of $`\mathcal E_Y`$ is at most $`r(d+1-r)`$.

`IsCollapsible.isLeray` is the theorem of Wegner that a $`d`$-collapsible complex is $`d`$-Leray over every field. `conjecture_5_2_tolerance_one` is the case $`t=1`$ of Conjecture 5.2 of Kim and Lew.

## The bounds are attained

`theorem_three` is Theorem 3. For all $`1\le r\le d+1`$ there are a complex $`K`$ on $`r(d+3-r)`$ points and a set $`T\notin K`$ of $`r`$ points such that

* $`K`$ is $`d`$-collapsible, and $`d`$-Leray over every field,
* $`T_1(K)`$ is the boundary of the full simplex, with Leray number $`r(d+3-r)-1`$ over every field,
* the complex $`R`$ of Theorem 1 is not void and has Leray number $`r(d+1-r)`$ over every field.

The written proof shows only that $`K`$ is $`d`$-Leray. `theorem_two_sharp` takes the best $`r`$ and gives equality in Theorem 2 for every $`d`$.

## All tolerances

`proposition_seven` and `proposition_seven_sum` are the two statements of Proposition 7:

```math
L(T_t(K))\le L(T_{t-1}(K))+(d+1)^t(d+t+1)\quad(t\ge1),\qquad
L(T_t(K))\le d+\sum_{j=1}^{t}(d+1)^j(d+j+1).
```

They hold for void complexes as well. The conjectured bound for $`t\ge2`$ is open, and nothing is claimed about it.

## Squarefree symbolic squares

**Lean excerpt**

```lean
theorem regularity_symbolicSquare_le (𝓕 : Set (Finset V)) :
    regularity (symbolicSquare (facetIdeal k 𝓕)) ≤
      (regularity (facetIdeal k 𝓕) + 3) ^ 2 / 4 - 1
```

Here `facetIdeal k 𝓕` is the ideal $`I`$ generated by the squarefree monomials of the sets in `𝓕`, so it is an arbitrary squarefree monomial ideal. `symbolicSquare I` is the ideal $`I^{\{2\}}`$ generated by the squarefree monomials in the second symbolic power of $`I`$. The symbolic power is defined by localization at the minimal primes.

Mathlib has no Castelnuovo–Mumford regularity. In these modules `regularity J` is the least $`m\ge0`$ such that the Koszul homology of $`S/J`$ in homological degree $`i`$ vanishes in all total degrees larger than $`i+m`$. This homology is $`\mathrm{Tor}_i(S/J,k)`$, but the Lean definition is the explicit Koszul complex and is not compared with the functor `Tor` of Mathlib. For the unit ideal, which the written statement excludes, the value is 0.

`regularity_eq_lerayNumber` proves that the regularity of the quotient by the ideal of a complex is the Leray number of the complex. `idealComplex_symbolicSquare` proves that the complex of $`I^{\{2\}}`$ is $`T_1`$ of the complex of $`I`$.

## The colourful Helly theorem

**Lean excerpt**

```lean
theorem colourful_helly [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hι : Fintype.card ι = (Module.finrank ℝ E + 3) ^ 2 / 4) (𝓕 : ∀ i, κ i → Set E)
    (hconv : ∀ i a, Convex ℝ (𝓕 i a))
    (h : ∀ s : ∀ i, κ i, ∃ j, ∃ x, ∀ i ≠ j, x ∈ 𝓕 i (s i)) :
    ∃ i x, ∀ a b, x ∉ 𝓕 i a → x ∉ 𝓕 i b → a = b
```

The families are indexed by `i : ι`, and the members of the family `i` by the finite type `κ i`. The conclusion says that some point lies in all members of one family except at most one. The sets need not be nonempty. `colourful_helly_of_isLeray` is the same statement for all families of sets whose nerve is $`d`$-Leray over some field.

`isLeray_nerve` proves that the nerve of a finite family of convex sets in a real vector space of dimension at most $`d`$ is $`d`$-Leray. `kalai_meshulam_partition` is the theorem of Kalai and Meshulam for partition matroids, the only case that the written proof uses. Their theorem for general matroids is not formalized. That good covers have $`d`$-Leray nerves is not formalized either.

## Collapsibility

**Lean excerpt**

```lean
theorem theorem_A {K : Set (Finset V)} (hK : Down K) (h : IsCollapsible 1 K) (t : ℕ) :
    IsCollapsible (2 * t + 1) (tolerance K t)

theorem theorem_B {K : Set (Finset V)} (hK : Down K) (h : IsCollapsible 2 K) :
    IsCollapsible 5 (tolerance K 1)
```

These are Theorems A and B. `theorem_A_sharp` gives for every $`t`$ a 1-collapsible complex $`K`$ for which $`T_t(K)`$ is not $`2t`$-collapsible. `theorem_B_sharp` gives a 2-collapsible complex $`K`$ for which $`T_1(K)`$ is not 4-collapsible.

A chordal graph is given by a graph `G` on `V` and the set `S` of its vertices. `IsChordalOn G S` says that the induced graph on `S` has no induced cycle of length at least 4, and `cliqueComplex G S` is the complex of its cliques.

* `fact_F1`: a nonvoid complex is 1-collapsible if and only if it is 1-Leray, and if and only if it is the clique complex of a chordal graph on its vertices.
* `exists_simplicial_of_isChordalOn` and `IsChordalOn.mono`: the two statements of fact (F2).
* `lemma_chordal`: the Lemma before Theorem B. The full simplex can be reduced to the clique complex of a chordal graph by elementary 2-collapses.
* `theorem_A_chordal`: Theorem A for the clique complex of a chordal graph.

## The method of the main proof

Lemma 4 and Lemma 5 of the written proof concern complexes of modules on the lattice of subsets. They are not stated in Lean in that generality. Their place is taken by a direct argument with chains.

* The facts (b) and (c) on extensions and quotients are `RelExact.extension` and `RelExact.quotient`. Fact (e) is `RegLE.shift_points`, as an upper bound.
* In place of Lemma 5 there is `RegLE.inter`: the Leray number of $`X\cap Y`$ is at most the sum of the Leray numbers of $`X`$ and $`Y`$. The proof takes the join of the two complexes on two copies of the points and identifies the two copies of one point after the other.
* The main step of Proposition 6 is `relExact_missing`. In place of the tensor power it uses the intersection of $`r`$ copies of $`K`$. The copies share the points outside $`Y`$, and each has its own copy of $`Y`$.
* The exact sequences over all $`Y`$ in Section 4 and over all $`\mathcal M`$ in Section 6 are replaced by an induction on unions of families, `relExact_biUnion`.

Theorem B is proved with 1-Leray complexes in place of chordal graphs. The complexes $`Z_z`$ are shown to be 1-Leray (`regLE_stepComplex`), and `collapses_simplex_to` is the Lemma for these complexes.

## Modules

The modules are in [the folder of the formalization](../../lean/Conjectures/ToleranceOneLeray/). The statements above are in these files:

* [Bounds.lean](../../lean/Conjectures/ToleranceOneLeray/Bounds.lean): Proposition 6, Theorems 1 and 2.
* [Sharp.lean](../../lean/Conjectures/ToleranceOneLeray/Sharp.lean): Theorem 3 and the examples for Theorems A and B.
* [Collapse.lean](../../lean/Conjectures/ToleranceOneLeray/Collapse.lean): collapsible complexes, the theorem of Wegner and Conjecture 5.2 for t = 1.
* [Tolerances.lean](../../lean/Conjectures/ToleranceOneLeray/Tolerances.lean): Proposition 7.
* [Regularity.lean](../../lean/Conjectures/ToleranceOneLeray/Regularity.lean): symbolic squares.
* [Partition.lean](../../lean/Conjectures/ToleranceOneLeray/Partition.lean) and [Nerve.lean](../../lean/Conjectures/ToleranceOneLeray/Nerve.lean): the colourful Helly theorem.
* [CollapseOne.lean](../../lean/Conjectures/ToleranceOneLeray/CollapseOne.lean) and [CollapseTwo.lean](../../lean/Conjectures/ToleranceOneLeray/CollapseTwo.lean): Theorems A and B.
* [ChordalGraph.lean](../../lean/Conjectures/ToleranceOneLeray/ChordalGraph.lean): chordal graphs.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

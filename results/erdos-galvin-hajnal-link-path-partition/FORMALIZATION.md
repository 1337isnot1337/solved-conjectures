# Lean formalization of the link-path pair-coloring lemma

The module `EGHLinkPathPartition` formalizes the ZFC part of the [written proof](PROOF.md). It proves the pair-coloring lemma completely, on an arbitrary vertex type. It also derives the positive arrow relation $`\aleph_1\to(\aleph_1,\mathcal T_4)^3`$ from the rainbow statement R, which enters as an explicit hypothesis. The consistency statements are not formalized. No `sorry`, custom axiom or `native_decide` is used. Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/EGHLinkPathPartition.lean)

## Definitions

- `IsThreeGraph H`: `H : Set (Finset V)` is a set of 3-element subsets of `V`.
- `ContainsT4 H`: there are five distinct vertices $`x,a,b,c,d`$ with $`\{x,a,b\},\{x,b,c\},\{x,c,d\}\in H`$. This is Erdős–Galvin–Hajnal Definition 10.3 and Diagram 4. A copy may have additional edges.
- Pairs are off-diagonal elements of Mathlib's `Sym2 V`. `ThreeBounded c` says that every finite family of distinct pairs with one color has at most three members. `threeBounded_iff_encard` proves that this is equivalent to each color class having `Set.encard` at most 3. `FiniteToOne c` says that every color class is finite.
- `Rainbow c S`: distinct pairs inside `S` receive distinct colors. `Independent H S`: `S` contains no edge of `H`. `CountablyColorable H`: some `f : V → ℕ` has every fiber independent.
- `RainbowR W`: every finite-to-one coloring of $`[W]^2`$, with colors in any type of the same universe, admits `f : W → ℕ` with every fiber rainbow. This is the statement R of the proof. `RainbowR3 W` is the same statement for three-bounded colorings, the only case the argument uses.
- `Omega1` is `(Cardinal.aleph 1).ord.ToType`, the first uncountable ordinal as a type. `Aleph1ArrowT4` says that every 3-graph on `Omega1` either satisfies `ContainsT4` or has an independent set of cardinality $`\aleph_1`$.

## Main theorems

**Lean excerpt**

```lean
theorem pair_coloring_lemma (H : Set (Finset V)) (h3 : IsThreeGraph H)
    (hT : ¬ ContainsT4 H) :
    ∃ c : Sym2 V → Sym2 V ⊕ (Finset V × Bool), ThreeBounded c ∧
      ∀ e ∈ H, ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = {x, y, z} ∧ c s(x, y) = c s(x, z)

theorem countablyColorable_of_rainbowR3 {W : Type u} [DecidableEq W] (hR : RainbowR3 W)
    (H : Set (Finset W)) (h3 : IsThreeGraph H) (hT : ¬ ContainsT4 H) : CountablyColorable H

theorem arrow_T4_of_rainbowR3 {W : Type u} [DecidableEq W] (hW : #W = ℵ_ 1)
    (hR : RainbowR3 W) (H : Set (Finset W)) (h3 : IsThreeGraph H) :
    ContainsT4 H ∨ ∃ S : Set W, #S = ℵ_ 1 ∧ Independent H S

theorem aleph1_arrow_T4_of_rainbowR3 (hR : RainbowR3 Omega1) : Aleph1ArrowT4
theorem aleph1_arrow_T4_of_rainbowR (hR : RainbowR Omega1) : Aleph1ArrowT4
theorem omega1_countablyColorable_of_rainbowR (hR : RainbowR Omega1)
    (H : Set (Finset Omega1)) (h3 : IsThreeGraph H) (hT : ¬ ContainsT4 H) :
    CountablyColorable H
```

`pair_coloring_lemma` is the lemma of the proof, for every vertex type, finite or infinite. The coloring uses the same structural cases as the written proof. For an isolated triple it gives all three pairs one color. The written proof groups two pairs and gives the third a fresh color. Call a quadruple rich when it has a vertex $`a`$ such that the three triples through $`a`$ are edges. A pair inside a rich quadruple $`Q`$ gets the color $`(Q,t)`$. Here $`t`$ records whether the pair contains a fixed chosen vertex of $`Q`$. A pair that lies in exactly one edge $`e`$ and in no rich quadruple gets the color $`(e,\mathrm{false})`$. Every other pair gets its own color. The forbidden-path arguments of the proof appear as the lemmas `core1`, `core2`, `rich_no_ext`, `rich_subset`, `rich_unique` and `two_heavy`. They show that:

- an edge meeting a rich quadruple in a pair lies inside it, and two rich quadruples through one edge coincide;
- an edge with two heavy pairs lies in a rich quadruple;
- every edge therefore has two pairs of the same color;
- each color class has at most three pairs (`color_threeBounded`).

`independent_of_rainbow` proves that every rainbow set is independent. `countablyColorable_of_rainbowR3` combines this with the hypothesis. `arrow_T4_of_rainbowR3` takes a fiber that is uncountable, since $`W`$ is a countable union of the fibers. That fiber has cardinality exactly $`\aleph_1`$. `rainbowR3_of_rainbowR` proves that R implies its three-bounded case.

## Scope

Formalized: the ZFC pair-coloring lemma in full, and the implication from R, or from its three-bounded case, to countable colorability and the positive arrow relation on $`\omega_1`$.

Not formalized: the consistency of R relative to ZFC (Todorčević 1983, §1 Remark (4); Abraham–Cummings–Smyth under PFA), the negative arrow under CH (Erdős–Galvin–Hajnal Corollary 10.6), the consistency of CH, and the resulting independence statement. These are metatheoretic results about models of ZFC and are not stated in Lean. R appears only as the explicit hypothesis `RainbowR` or `RainbowR3`. The finite-shadow transfer and the companion density theorem are not covered.

## Status

This is a partial Lean formalization (🟡). The ZFC lemma and the conditional implication from R are checked in Lean. The consistency and independence conclusions are not. The colorings in `RainbowR` take values in a type of the same universe as the vertex type. Any coloring of $`[\omega_1]^2`$ factors through its image, so this loses nothing. Colorings are also defined on diagonal elements of `Sym2`, but every predicate excludes them.

Axiom check: `#print axioms` for `pair_coloring_lemma`, `aleph1_arrow_T4_of_rainbowR3`, `aleph1_arrow_T4_of_rainbowR`, `omega1_countablyColorable_of_rainbowR` and `threeBounded_iff_encard` reports only `propext`, `Classical.choice` and `Quot.sound`.

# Lean formalization of the four-configuration witness

The module `EGHFourConfiguration` formalizes the theorem of [the direct proof](CH-WITNESS.md). In ZFC there is an $`\aleph_1`$-chromatic triple system on $`\mathfrak c`$ vertices that omits $`T_1,T_3,T_4,T_9`$ simultaneously. If $`\mathfrak c=\aleph_1`$, there is such a system on $`\omega_1`$, which is the positive half of the answer to [Problem 9/C](https://www.renyi.hu/~p_erdos/1975-24.pdf#page=58). The module also proves the elementary part of the other direction, which reduces the negative half to a rainbow partition principle.

The relative consistency statements are not formalized, so the independence of Problem 9/C from ZFC is only partly checked. See [Scope](#scope).

[Lean source](../../lean/Conjectures/EGHFourConfiguration.lean)

## The witness

**Lean excerpt**

```lean
theorem exists_system_of_card_continuum (V : Type u) (hV : #V = 𝔠) :
    ∃ H : Set (Finset V), IsTripleSystem H ∧
      (∀ c : V → ℕ, ∃ t ∈ H, ∃ k, ∀ x ∈ t, c x = k) ∧
      (∃ c : V → Omega1, IsProper H c) ∧
      chromaticNumber H = ℵ₁ ∧
      ¬ Contains T₁ H ∧ ¬ Contains T₃ H ∧ ¬ Contains T₄ H ∧ ¬ Contains T₉ H

theorem exists_system_on_omega1_of_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ H : Set (Finset Omega1), IsTripleSystem H ∧
      (∀ c : Omega1 → ℕ, ∃ t ∈ H, ∃ k, ∀ x ∈ t, c x = k) ∧
      (∃ c : Omega1 → Omega1, IsProper H c) ∧
      chromaticNumber H = ℵ₁ ∧
      ¬ Contains T₁ H ∧ ¬ Contains T₃ H ∧ ¬ Contains T₄ H ∧ ¬ Contains T₉ H
```

`exists_system_of_card_continuum` holds for every set $`V`$ of cardinality $`\mathfrak c`$ and has no other hypothesis. Every colouring of $`V`$ with countably many colours has a triple of $`H`$ in one colour. Some colouring with colours in $`\omega_1`$ has no such triple. Hence the chromatic number is exactly $`\aleph_1`$. `exists_system_on_omega1_of_CH` is the case $`V=\omega_1`$, and the continuum hypothesis is its only hypothesis.

## The other direction

**Lean excerpt**

```lean
theorem exists_twoBounded_coloring (hH : IsTripleSystem H) (h₃ : ¬ Contains T₃ H)
    (h₄ : ¬ Contains T₄ H) :
    ∃ χ : Sym2 V → Sym2 V ⊕ Finset V, TwoBounded χ ∧ ∀ t ∈ H, ¬ IsRainbow χ (t : Set V)

theorem no_system_on_omega1_of_rainbowPartition (hR : RainbowPartition Omega1) :
    ¬ ∃ H : Set (Finset Omega1), IsTripleSystem H ∧ chromaticNumber H = ℵ₁ ∧
      ¬ Contains T₃ H ∧ ¬ Contains T₄ H
```

`exists_twoBounded_coloring` holds for a triple system `H` on any vertex set. If `H` omits $`T_3`$ and $`T_4`$, then the pairs of vertices have a colouring that uses every colour at most twice and leaves no triple of `H` rainbow. `exists_isProper_of_rainbowPartition` deduces that `H` has a proper colouring with countably many colours if its vertex set satisfies `RainbowPartition`. If $`\omega_1`$ satisfies `RainbowPartition`, then no $`\aleph_1`$-chromatic triple system on $`\omega_1`$ omits $`T_3`$ and $`T_4`$ (`no_system_on_omega1_of_rainbowPartition`), and so none omits all four configurations.

## What the definitions model

- `IsTripleSystem H` says that `H : Set (Finset V)` consists of three-element subsets of `V`.
- `T₁`, `T₃`, `T₄` and `T₉` are the configurations below, where digits are point names. They have 6, 4, 5 and 5 points.

```math
T_1=\{012,034,135\},\quad T_3=\{012,013,023\},\quad T_4=\{012,123,234\},\quad T_9=\{012,013,234\}
```

- `Contains P H` says that some injection of the points of `P` into `V` maps every triple of `P` to a member of `H`. The image points may span further members of `H`, so `¬ Contains P H` excludes induced and non-induced copies.
- `IsProper H c` says that no member of `H` has all its vertices in one colour. `chromaticNumber H` is the least cardinality of a set of colours with a proper colouring.
- `Omega1` is `(Cardinal.aleph 1).ord.ToType`, the canonical well-order of type $`\omega_1`$.
- Pairs are the off-diagonal elements of Mathlib's `Sym2 V`. `TwoBounded χ` says that every colour is used on at most two pairs. `IsRainbow χ S` says that distinct pairs from `S` have distinct colours. `RainbowPartition V` says that for every two-bounded colouring of the pairs from `V`, the set `V` splits into countably many rainbow sets.
- In `chromaticNumber` and `RainbowPartition` the colours come from types in the universe of `V`. This loses nothing, because the image of a colouring always has a copy there.

## Steps of the proof

As in the written proof, the vertices are the functions from countable ordinals to $`\mathbb N`$, and a triple consists of a selected top edge and its designated base edge.

- `exists_isThreshold` gives a function $`h`$ on $`\omega_1`$ with $`h(\beta)\le\beta`$ such that, for every $`\mu`$, the set of all $`\beta`$ with $`\mu\lt h(\beta)\lt\beta`$ is stationary. It replaces the splitting into $`\aleph_1`$ stationary sets and the ladders of the written proof. The proof is the first step of Ulam's matrix argument and uses no limit ordinals, club filter or splitting theorem.
- `exists_good` and `exists_good_good` are the stationary lemma and its two-step form for such an $`h`$.
- `sel` is the recursive selection of lower neighbours. At each stage it takes any eligible neighbour, where the written proof takes the least one.
- `sel_unique` is the unique-path argument. It gives `system_not_contains_T₁`, `system_not_contains_T₉` and `system_hasPrivateApex`. The last statement says that every triple has a vertex whose two pairs in the triple lie in no other triple. For triple systems this is equivalent to omitting $`T_3`$ and $`T_4`$ (`hasPrivateApex_iff`).
- `exists_monochromatic` is the colouring argument along a branch.
- `mk_node` shows that the tree has exactly $`\mathfrak c`$ nodes, and `pull` transfers the system to any other set of that size.

The basic facts about countable ordinals follow the module `EGHShelahGraphAvoidance`. The definition of a rainbow set and the case distinction in `not_two_shared` follow `EGHLinkPathPartition`, which treats systems that omit $`T_4`$ alone.

## Scope

Formalized: the ZFC theorem of [CH-WITNESS.md](CH-WITNESS.md), its consequence for $`\omega_1`$ under CH, and the implication from the rainbow partition principle to the nonexistence of a witness on $`\omega_1`$.

Not formalized:

- the consistency of CH and of the rainbow partition principle relative to ZFC, and hence the independence statement. Todorčević's model appears only through the explicit hypothesis `RainbowPartition Omega1`, which is the two-bounded case of his principle for finite-to-one colourings;
- the forcing constructions in [PROOF.md](PROOF.md), [ONE-COHEN.md](ONE-COHEN.md) and [COHEN-PRODUCT.md](COHEN-PRODUCT.md), and the preservation under σ-linked forcing;
- the sketch for wider finite uniformity at the end of [CH-WITNESS.md](CH-WITNESS.md).

## Checks

`lake build Conjectures.EGHFourConfiguration` and `lake env lean -DwarningAsError=true` succeed with Lean 4.35.0 and Mathlib v4.35.0. The module contains no `sorry`, custom axiom or `native_decide`. Every declaration in it depends only on `propext`, `Classical.choice` and `Quot.sound`:

```text
'EGHFourConfiguration.exists_system_of_card_continuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGHFourConfiguration.exists_system_on_omega1_of_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGHFourConfiguration.no_system_on_omega1_of_rainbowPartition' depends on axioms: [propext, Classical.choice, Quot.sound]
```

import Conjectures.GeneralPositionNordhausGaddum.Orientation
import Conjectures.GeneralPositionNordhausGaddum.Matching
import Conjectures.GeneralPositionNordhausGaddum.Gallai

/-!
# Nordhaus–Gaddum bounds for the independent general-position chromatic number

For every finite simple graph `G` on `n` vertices,

* `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1` (inequality (1) of `PROOF.md`),
* `χ_{gp,i}(G) + χ_{gp,i}(Ḡ) ≤ n + 1`,
* `χ_{gp,i}(G) · χ_{gp,i}(Ḡ) ≤ ((n + 1) / 2)²`.

Here `χ_{gp,i}` is `igpChromaticNumber`: the least number of colour classes that are independent
and in general position, where a set is in general position when no shortest walk (geodesic,
measured by `SimpleGraph.dist`) contains three of its vertices. Disconnected graphs are covered:
vertices in different components are joined by no walk, so they impose no condition.

The proof is the repository's argument. The matching lemma is derived from Gallai's theorem on
critical graphs with connected complement, which is itself proved in
`GeneralPositionNordhausGaddum/Gallai.lean`.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

variable {V : Type*} [DecidableEq V]

/-- The matching lemma holds for every vertex-critical induced subgraph with connected
complement. -/
theorem matchingLemma [Fintype V] : MatchingLemma V :=
  fun _ _ hcrit hcoc => matchingProperty_of_order hcrit hcoc (gallai hcrit hcoc)

/-- Inequality (1): `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1`, with `χ(Ḡ)` as the chromatic number of the
complement computed on all vertices. -/
theorem igp_add_chiOn_compl_le [Fintype V] (G : SimpleGraph V) :
    igpChromaticNumber G + chiOn Gᶜ univ ≤ Fintype.card V + 1 :=
  igp_add_chiOn_compl_le_of_matching G (fun C => matchingLemma Gᶜ C)

/-- Inequality (1) with Mathlib's chromatic number: `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1`. -/
theorem igp_add_chromaticNumber_compl_le [Fintype V] (G : SimpleGraph V) :
    (igpChromaticNumber G : ℕ∞) + Gᶜ.chromaticNumber ≤ Fintype.card V + 1 := by
  have h1 := igp_add_chiOn_compl_le G
  have h2 := chromaticNumber_le_chiOn Gᶜ
  calc (igpChromaticNumber G : ℕ∞) + Gᶜ.chromaticNumber
      ≤ (igpChromaticNumber G : ℕ∞) + (chiOn Gᶜ univ : ℕ∞) := add_le_add_right h2 _
    _ = ((igpChromaticNumber G + chiOn Gᶜ univ : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((Fintype.card V + 1 : ℕ) : ℕ∞) := by exact_mod_cast h1
    _ = Fintype.card V + 1 := by push_cast; rfl

/-- **Sum bound.** `χ_{gp,i}(G) + χ_{gp,i}(Ḡ) ≤ n + 1`. -/
theorem igp_add_igp_compl_le [Fintype V] (G : SimpleGraph V) :
    igpChromaticNumber G + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1 :=
  igp_add_igp_compl_le_of_matching matchingLemma G

/-- **Product bound.** `χ_{gp,i}(G) · χ_{gp,i}(Ḡ) ≤ ((n + 1) / 2)²`. -/
theorem igp_mul_igp_compl_le [Fintype V] (G : SimpleGraph V) :
    (igpChromaticNumber G * igpChromaticNumber Gᶜ : ℝ) ≤ ((Fintype.card V + 1) / 2) ^ 2 :=
  igp_mul_igp_compl_le_of_matching matchingLemma G

end

end GeneralPositionNordhausGaddum


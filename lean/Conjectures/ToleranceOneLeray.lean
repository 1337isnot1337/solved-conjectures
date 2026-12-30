import Conjectures.ToleranceOneLeray.ChordalGraph
import Conjectures.ToleranceOneLeray.Nerve
import Conjectures.ToleranceOneLeray.Regularity
import Conjectures.ToleranceOneLeray.Sharp
import Conjectures.ToleranceOneLeray.Tolerances

/-!
# Leray numbers of tolerance complexes

This module collects the formal proofs of the statements in `results/tolerance-one-leray`. If `K` is
a `d`-Leray complex over a field `k`, then `L(T_1(K)) ≤ ⌊(d + 3)² / 4⌋ - 1`. This is Conjecture 1.3
of Kim and Lew for tolerance one.

* `theorem_one`: the answer to Question 6.2 of Selvaraja on intersections of links.
* `theorem_two`: the bound for `T_1(K)`.
* `theorem_three`, `theorem_two_sharp`: both bounds are attained.
* `proposition_six`: the main lemma on the families `E_Y`.
* `proposition_seven`, `proposition_seven_sum`: the weaker bound for all tolerances.
* `regularity_symbolicSquare_le`: the bound for squarefree symbolic squares.
* `colourful_helly`: the colourful Helly theorem with tolerance one.
* `theorem_A`, `theorem_B`: two cases of the collapsibility conjecture.
* `fact_F1`, `exists_simplicial_of_isChordalOn`, `lemma_chordal`: the facts on chordal graphs.

The proof does not use modules on the lattice of subsets. A chain is a function on the finite
subsets of the ground set, and `RegLE` states the regularity bound for a convex family of subsets by
the vanishing of relative homology. The bound for the product in Lemma 5 is replaced by
`RegLE.inter` for the intersection of two complexes.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

section Cochains

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

/-- `RegLE ε A m` gives the bound `reg k_A ≤ m` of the written proof: in the Koszul complex of the
module `k_A` on `W`, every cocycle on the sets with `s > m` elements is a coboundary. -/
theorem RegLE.exists_cobd {A : Set (Finset V)} {m : ℕ} (h : RegLE ε A m) (W : Finset V) {t : ℕ}
    (ht : m < t + 1) {c : Finset V → k}
    (hc : IsChainOn (ToleranceOneLeray.res A W) (t + 1) c)
    (hc0 : ∀ σ ∈ ToleranceOneLeray.res A W, cobd ε c σ = 0) :
    ∃ b, IsChainOn (ToleranceOneLeray.res A W) t b ∧
      ∀ σ ∈ ToleranceOneLeray.res A W, #σ = t + 1 → cobd ε b σ = c σ :=
  (h W (t + 1) ht).dual hc hc0

/-- Proposition 6 for cochains, the form of the written statement. -/
theorem proposition_six_cochains (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) {d : ℕ}
    (h : IsLeray k K d) {Y : Finset V} (hY : Y.Nonempty) (hE : (missing K Y).Nonempty) :
    #Y ≤ d + 1 ∧ ∀ (W : Finset V) (t : ℕ), #Y * (d + 1 - #Y) < t + 1 → ∀ c : Finset V → k,
      IsChainOn (res (missing K Y) W) (t + 1) c →
      (∀ σ ∈ res (missing K Y) W, cobd ε c σ = 0) →
      ∃ b, IsChainOn (res (missing K Y) W) t b ∧
        ∀ σ ∈ res (missing K Y) W, #σ = t + 1 → cobd ε b σ = c σ := by
  obtain ⟨h1, h2⟩ := proposition_six hε hK h hY hE
  exact ⟨h1, fun W t ht c hc hc0 => h2.exists_cobd W ht hc hc0⟩

/-- The Leray number of the void complex is 0. -/
theorem lerayNumber_empty : lerayNumber k (∅ : Set (Finset V)) = 0 := by
  refine Nat.le_zero.mp (isLeray_iff_lerayNumber_le.mp fun W i _ o f hf _ => ?_)
  have h0 : f = 0 := funext fun s => by
    by_contra h
    exact (hf s h).1.1
  exact ⟨0, fun s hs => absurd rfl hs, by rw [h0, map_zero]⟩

end Cochains

end ToleranceOneLeray

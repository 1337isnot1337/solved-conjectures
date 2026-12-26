import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Mathlib.Tactic

/-!
# Exchanging the positions `0` and `3`

`Stage.swapLabel` exchanges the positions `0` and `3` of a stage with four positions (the label
position `0`, the active plane `1`, a position `2` for the secondary label, and a further position
`3`): the principal labels move to position `3` and the choice position `3` moves to `0`. It puts
the labels of a stage into the position where the preceding stage keeps a secondary label (the step
after the stage with two labels, positions.md), so that both labels are read in the same position.

Lemmas: `digit_swapLabel_jL`, `digit_swapLabel_zero` give the digits of the exchanged stage.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- **Exchanging the positions `0` and `3`** of a stage with four positions: the principal label
moves to position `3`. -/
def swapLabel (s : Stage) (hT : s.T = 4) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2) :
    Stage :=
  let σ : ℕ → ℕ := Equiv.swap 0 3
  have hσ0 : σ 0 = 3 := Equiv.swap_apply_left _ _
  have hσ1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : σ 3 = 0 := Equiv.swap_apply_right _ _
  have hprod : ∀ f : ℕ → ℝ, ∏ k ∈ range s.T, f (σ k) = ∏ k ∈ range s.T, f k := by
    intro f
    rw [hT]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, hσ2, hσ3]
    ring
  have hother : ∀ k < s.T, k ≠ 3 → k ≠ s.jA → k ≠ s.jS → k = 0 := by omega
  { s with
    jL := 3
    rad := fun k => s.rad (σ k)
    b := fun k => s.b (σ k)
    dg := fun k => s.dg (σ k)
    hjL := by omega
    hLA := by omega
    hLS := by omega
    hU := by
      rw [s.hU, hT]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, hσ2, hσ3]
      ring
    hlab := fun i hi => by
      have := s.hlab i hi
      rw [hL] at this
      show 2 * s.labDig i < s.rad (σ 3)
      rwa [hσ3]
    hsec := fun i hi => by
      show 2 * s.secDig i < s.rad (σ s.jS)
      rw [show σ s.jS = s.jS by rw [hS, hσ2]]
      exact s.hsec i hi
    hradA := by
      show s.rad (σ s.jA) = 4 * s.P ^ 2
      rw [show σ s.jA = s.jA by rw [hA, hσ1]]
      exact s.hradA
    hb := fun k => s.hb _
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · show s.b (σ 3) = 1
        have := s.hb_spec.1
        rw [hL] at this
        rwa [hσ3]
      · show s.b (σ s.jA) = 1
        rw [show σ s.jA = s.jA by rw [hA, hσ1]]
        exact s.hb_spec.2.1
      · show s.b (σ s.jS) = 1
        rw [show σ s.jS = s.jS by rw [hS, hσ2]]
        exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c hc => by
      obtain rfl := hother k hk h1 h2 h3
      simp only [hσ0] at hc ⊢
      exact s.hdg 3 (by omega) (by omega) (by omega) (by omega) i hi c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h => by
      obtain rfl := hother k hk h1 h2 h3
      simp only [hσ0] at hc hc' h
      exact s.hdg_inj 3 (by omega) (by omega) (by omega) (by omega) i hi c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans (le_of_eq ?_) (s.hincompat i hi)
      refine congrArg (fun q : ℕ → Prop => (Nat.card {j : ℕ // j < s.n ∧ q j} : ℝ)) ?_
      funext j
      refine congrArg Not (propext ⟨fun h k hk h1 h2 h3 => ?_, fun h k hk h1 h2 h3 => ?_⟩)
      · obtain rfl : k = 3 := by omega
        have := h 0 (by omega) (by omega) (by omega) (by omega)
        simp only [hσ0] at this
        exact this
      · obtain rfl := hother k hk h1 h2 h3
        simp only [hσ0]
        exact h 3 (by omega) (by omega) (by omega) (by omega)
    hvol_ge := by
      rw [hprod fun k => (s.b k : ℝ)]
      exact s.hvol_ge
    hvol_le := by
      rw [hprod fun k => (s.b k : ℝ)]
      exact s.hvol_le }

variable (s : Stage) (hT : s.T = 4) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)

/-- The principal label of the exchanged stage is in position `3`. -/
lemma digit_swapLabel_jL (m : (s.swapLabel hT hL hA hS).Mk) :
    (s.swapLabel hT hL hA hS).digit m 3 = s.labDig m.1.1 :=
  (s.swapLabel hT hL hA hS).digit_jL m

/-- The choice position of the exchanged stage is at `0`. -/
lemma digit_swapLabel_zero (m : (s.swapLabel hT hL hA hS).Mk) :
    (s.swapLabel hT hL hA hS).digit m 0 = s.dg 3 m.1.1 (m.2.2.2.2 ⟨0, by
      show 0 < (s.swapLabel hT hL hA hS).T; rw [show (s.swapLabel hT hL hA hS).T = 4 from hT]; omega⟩) := by
  have h4 : (0 : ℕ) < (s.swapLabel hT hL hA hS).T := by
    show 0 < s.T; omega
  rw [(s.swapLabel hT hL hA hS).digit_other m h4 (by show 0 ≠ 3; omega) (by show 0 ≠ s.jA; omega)
    (by show 0 ≠ s.jS; omega)]
  rfl

end Stage

end CillerueloQuasiSidon

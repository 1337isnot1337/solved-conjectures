import Conjectures.EightCycleBoundaryTrial

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {C t D K : ℕ}

/-- Expose the two endpoint rows. All tests for potential middles
then use independent fresh rows, each needing a pair of successes. -/
theorem one_middle (ha : Fintype.card A = t^192) (ht : 400 ≤ t)
    (hc : C ≤ t) (hk : 8*D^2*C^2 ≤ K) (x y : A) :
    prob (fun u : Block A B t => Degrees (rows C t u) t D ∧
      K*t^64 < (univ.filter (middle (rows C t u) x y)).card) ≤ (1/2:ℝ)^(K*t^64) := by
  have hp : 0 < t := by omega
  let _ : NeZero t := ⟨hp.ne'⟩
  let W := (univ.erase x).erase y
  have hx : x ∉ W := by simp [W]
  have hy : y ∉ W := by simp [W]
  let event (u : Block A B t) := Degrees (rows C t u) t D ∧
      K*t^64 < (univ.filter (middle (rows C t u) x y)).card
  have cond (u : Block A B t) : prob (fun v => event (mix W u v)) ≤ (1/2:ℝ)^(K*t^64) := by
    let X := links (rows C t u) x
    let Y := links (rows C t u) y
    by_cases h : ∃ v, event (mix W u v)
    · obtain ⟨v,deg,_⟩ := h
      have hX : X.card ≤ D*t^64 := by
        have he : links (rows C t (mix W u v)) x = X := by
          ext b
          simp [X,rows,mix,hx]
        rw [← he]
        exact deg x
      have hY : Y.card ≤ D*t^64 := by
        have he : links (rows C t (mix W u v)) y = Y := by
          ext b
          simp [Y,rows,mix,hy]
        rw [← he]
        exact deg y
      have budget : 3*t^192*X.card*Y.card*C^2*2 ≤ K*t^64*t^256 := by
        calc
          _ ≤ 3*t^192*(D*t^64)*(D*t^64)*C^2*2 := by gcongr
          _ = 6*D^2*C^2*t^64*t^256 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 8))).trans hk))
      have test := hits_fixed ha (room hp hc) X Y (by decide : 0 < 2) budget
      rw [Nat.cast_ofNat] at test
      refine (prob_mono ?_).trans test
      intro v ev
      refine ev.2.trans_le (card_le_card ?_)
      intro z hz
      obtain ⟨nx,ny,b,c,ne,h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hz).2
      have hw : z ∈ W := mem_erase.mpr ⟨ny,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
      simp only [rows,mix,ite_eq_right hx,ite_eq_right hy,ite_eq_left hw] at h₁ h₂ h₃ h₄
      exact mem_filter.mpr ⟨mem_univ _,b,link_iff.mpr h₁,c,link_iff.mpr h₄,ne,h₂,h₃⟩
    push Not at h
    simp only [prob,h,ite_false,avg_const]
    positivity
  rw [show (fun u : Block A B t => Degrees (rows C t u) t D ∧
      K*t^64 < (univ.filter (middle (rows C t u) x y)).card) = event from rfl,
    ← prob_mix W,prob_bind]
  exact (avg_mono cond).trans (avg_const _).le

end
end EightCycle.Boundary.Random

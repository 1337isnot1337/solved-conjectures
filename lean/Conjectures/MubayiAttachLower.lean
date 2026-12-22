import Conjectures.MubayiEight

/-! Every feasible tree weighting can be used in the cone with equal
singleton masses. -/
namespace LiuMubayiNonjump.Canopy
open Finset
noncomputable section

theorem eight_lower {n : ℕ} {T : Tree} {R : Rooted} {z x t p : ℝ}
    (hn : 0 < n) (h : Realizes T R)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hs : z+x ≤ 1) (f : Feasible T t p) :
    ∃ y w, Valid (eight n R) z y w ∧ attached n z x t p ≤ Objective (eight n R) z y w := by
  obtain ⟨a,ha,ea,pa⟩ := h.attain _ _ f
  obtain ⟨b,hb⟩ := simp_nonempty single.V single.top
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let y : Option (Fin n) → ℝ
    | none => x
    | some _ => (1-z-x)/n
  let w : ∀ i, (eight n R i).V → ℝ
    | none => a
    | some _ => b
  have q : Valid (eight n R) z y w := by
    refine ⟨hz, ?_, ?_, ?_⟩
    · rintro (_|_)
      · exact hx
      exact div_nonneg (by linarith) hn'.le
    · rw [Fintype.sum_option]
      simp [y]
      field_simp
      ring
    · rintro (_|_)
      · exact ha
      exact hb
  refine ⟨y,w,q,(attached_mono hx pa).trans_eq ?_⟩
  rw [objective_eight q, ← ea]
  simp [attached, y, w]
  field_simp
  ring

end
end LiuMubayiNonjump.Canopy

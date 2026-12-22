import Conjectures.OddEquationWave

/-! Away from a knot the truncated power is a polynomial. At a symmetric
knot the opposite halves add to that polynomial. -/
namespace OddEquation
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {d k : ℕ}

theorem cutPow_flip (hd : Even d) (hp : 0 < d) (x : ℝ) :
    cutPow d (-x) + cutPow d x = x^d := by
  rcases le_total 0 x with hx|hx
  · simp [cutPow,max_eq_left (neg_nonpos.mpr hx),max_eq_right hx,hp.ne']
  · simp [cutPow,max_eq_left hx,max_eq_right (neg_nonneg.mpr hx),hp.ne',hd.neg_pow]

variable (a : I → ℤ) {s : Finset I} (hs : s.Nonempty)
  (hd : Even d) (hp : 0 < d) (hk : d < k)

include hd hp hk hs in
theorem reverse_cut (ρ y : ℝ) :
    signed k d a s ρ y =
      -(∑ x : I → Arm k, phase s x * cutPow d (y + ρ*wave a s x)) := by
  apply eq_neg_iff_add_eq_zero.mpr
  unfold signed
  rw [← sum_add_distrib]
  simp_rw [← mul_add,cutPow_flip hd hp]
  exact wave_moment a hs hk _ _

include hd hp hk hs in
theorem symmetric_cut (ho : Odd k) (he : Even s.card) (ρ : ℝ) :
    signed k d a s ρ 0 = 0 := by
  have h₁ (x : I → Arm k) : wave a s (fun i => reflect k (x i)) = -wave a s x := by
    simp [wave,mul_neg,sum_neg_distrib]
  have h₂ (x : I → Arm k) : phase s (fun i => reflect k (x i)) = phase s x := by
    unfold phase
    simp_rw [alt_reflect ho,← neg_one_mul (alt _)]
    rw [prod_mul_distrib,prod_const,he.neg_one_pow,one_mul]
  have h := (Equiv.piCongrRight fun _ : I => reflect k).sum_comp
    (fun x : I → Arm k => phase s x * cutPow d (-(0 + ρ*wave a s x)))
  change (∑ x : I → Arm k, phase s (fun i => reflect k (x i)) *
    cutPow d (-(0 + ρ*wave a s (fun i => reflect k (x i))))) = signed k d a s ρ 0 at h
  simp only [h₁,h₂,mul_neg,zero_add,neg_neg] at h
  have h' := reverse_cut a hs hd hp hk ρ 0
  simp only [zero_add] at h'
  linarith

include hd hp hk hs in
theorem away_cut {ρ y : ℝ} (h :
    (∀ x : I → Arm k, 0 ≤ y+ρ*wave a s x) ∨ (∀ x : I → Arm k, y+ρ*wave a s x ≤ 0)) :
    signed k d a s ρ y = 0 := by
  rcases h with h|h
  · exact sum_eq_zero fun x _ => by
      rw [cutPow,max_eq_left (neg_nonpos.mpr (h x)), zero_pow hp.ne',mul_zero]
  · rw [reverse_cut a hs hd hp hk,neg_eq_zero]
    exact sum_eq_zero fun x _ => by rw [cutPow,max_eq_left (h x),zero_pow hp.ne',mul_zero]

end
end OddEquation

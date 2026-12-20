import Conjectures.FourierNoiseError

/-! The list of substitute labels from a single step is nearly uniform. -/

namespace FourierDim.Info
open Finset Filter Real
noncomputable section

theorem substitute_error (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y] {q : ℕ},
    Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q →
    ∀ {E : Type} [Fintype E] {p : E → ℝ}, Law p → ∀ a : E → Y,
    (∀ j, push p a j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
    ∀ f : (Fin q → Y) → ℝ, (∀ w, |f w| ≤ 1) →
    |av p (fun e => av (K q (a e)) f) - av (flat (Fin q → Y)) f| ≤
      2 * √((n:ℝ)^(-0.00025:ℝ)) := by
  filter_upwards [hidden_list C] with n h Y fy ny dy q card hq hs E fe p hp a cap f hf
  let P := push p a
  have m : Law P := hp.push_law a
  have z : KL P P = 0 := by
    unfold KL
    apply sum_eq_zero
    intro y _
    by_cases hy : P y = 0
    · simp [hy]
    rw [div_self hy,log_one,mul_zero]
  have b := h card hq hs P P m.nn m.mass m.nn m.mass (fun _ => id) cap
  rw [z,mul_zero,add_zero] at b
  have c := (pinsker (m.mix_law (K_law hq)) (uniform_law (X:=Fin q → Y))
    (fun _ _ => uniform_pos (X:=Fin q → Y))).trans b
  have d : tv (mix P (K q)) (flat (Fin q → Y)) ≤ √((n:ℝ)^(-0.00025:ℝ)) :=
    (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt c))
  have he : av (mix P (K q)) f = av p (fun e => av (K q (a e)) f) :=
    (mix_avg P (K q) f).trans (push_avg p a (fun y => av (K q y) f))
  rw [← he]
  exact (av_bound _ _ hf).trans (mul_le_mul_of_nonneg_left d (by norm_num))

end
end FourierDim.Info

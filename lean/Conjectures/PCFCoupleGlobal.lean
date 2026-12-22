import Conjectures.PCFCoupleBound

/-! If each conditional rate is controlled by the preceding
mismatch count and the prefix deviations are small, every rate
is at most one in a thousand. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}

omit [Nonempty W] in
theorem Forecast.rare (P : Forecast r W) (inj : Function.Injective r) {a : ℝ} {Q : ℕ}
    (ha : 0 < a) (pos : 0 < Q) (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000)
    (sz : S.card ≤ 2*Q) (u : V → W) (good : ¬ P.excess S (a*Q) u)
    (step : ∀ x ∈ S, P.rate x u * Q ≤
      1000000*(a*Q + ((P.hits (priorSet r S x) u).card:ℝ))) :
    ∀ x ∈ S, P.rate x u ≤ 1/1000 := by
  let c : ℝ := 1000000/Q
  let w (y : V) := P.rate y u
  have qp : (0:ℝ) < Q := by exact_mod_cast pos
  have cp : 0 ≤ c := by unfold c; positivity
  have eq : c*Q = 1000000 := div_mul_cancel₀ _ qp.ne'
  have recu (x : V) (hx : x ∈ S) :
      w x ≤ c*(2*a*Q + ∑ y ∈ priorSet r S x, w y) := by
    have b : ((P.hits (priorSet r S x) u).card:ℝ) ≤
        (∑ y ∈ priorSet r S x, w y) + a*Q :=
      le_of_not_gt (fun e => good ⟨x,hx,e⟩)
    apply le_of_mul_le_mul_right _ qp
    rw [mul_right_comm,eq]
    exact (step x hx).trans
      (mul_le_mul_of_nonneg_left (by linarith only [b]) (by norm_num))
  have acc := prefix_growth inj w S cp recu
  have power : (1+c)^S.card ≤ exp 2000000 := by
    have h : (S.card:ℝ) ≤ 2*Q := by exact_mod_cast sz
    have up : 1+c ≤ exp c := by rw [add_comm]; exact add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) up _).trans ?_
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right h cp,eq]
  intro x hx
  have sub : priorSet r S x ⊆ S := filter_subset _ _
  have b := sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => prob_nonneg _)
  refine (recu x hx).trans ((mul_le_mul_of_nonneg_left
    ((add_le_add_right b _).trans acc) cp).trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left power (show 0 ≤ 2*a*Q by positivity)) cp).trans ?_
  rw [show c * (2*a*Q*exp 2000000) = c*Q*(2*a*exp 2000000) by ring,eq]
  linarith only [tiny,ha]

end
end PCF

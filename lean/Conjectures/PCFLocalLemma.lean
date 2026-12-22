import Conjectures.PCFLocal

/-! A logarithmic minimum test size absorbs both the polynomial
prefactor in each failure estimate and the dependency degree. -/

namespace PCF
open Finset Real
noncomputable section

theorem local_scale {q s c d : ℝ} {m k : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hq : 1 ≤ q) (hbig : 8*d ≤ q)
    (hs : ((m+k+1:ℕ):ℝ)/c * log q ≤ s) :
    4*(q^m+1)*(d*q^k*exp (-c*s)) ≤ 1 := by
  have hp : 0 < q := by linarith
  have he : exp (-c*s) ≤ (q^(m+k+1))⁻¹ := by
    rw [neg_mul,exp_neg,← exp_log (pow_pos hp (m+k+1)),log_pow]
    apply (inv_le_inv₀ (exp_pos _) (exp_pos _)).mpr
    rw [exp_le_exp]
    rwa [div_mul_eq_mul_div,div_le_iff₀' hc] at hs
  calc
    _ = (4*(q^m+1)*d*q^k)*exp (-c*s) := by ring
    _ ≤ (4*(2*q^m)*d*q^k)*(q^(m+k+1))⁻¹ := by
      have hm : q^m + 1 ≤ 2*q^m := by linarith [one_le_pow₀ hq (n:=m)]
      gcongr
    _ = (8*d)*q^m*q^k*(q^(m+k+1))⁻¹ := by ring
    _ ≤ q*q^m*q^k*(q^(m+k+1))⁻¹ := by gcongr
    _ = 1 := by
      rw [mul_assoc q,pow_succ',pow_add,mul_inv_cancel₀]
      positivity

theorem simultaneous (r : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ Q₀ : ℕ,
    ∀ {V C W : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
      {T B : Finset (Finset V)} {Q L M : ℕ} {ξ : ℝ},
    Q₀ ≤ Q → Data N A T B Q L M K ξ →
    ∀ bad : Finset V → (V → W) → Prop,
      (∀ S ∈ T, Reads (reach N B r S) (bad S)) →
      (∀ S ∈ T, prob (bad S) ≤ d*(Q:ℝ)^k*exp (-c*S.card)) →
      ∃ ω, ∀ S ∈ T, ¬ bad S ω := by
  obtain ⟨n,hn⟩ := exists_nat_ge (8*d)
  refine ⟨((6*r+2+k+1:ℕ):ℝ)/c,by positivity,max 2 n,?_⟩
  intro V C W _ _ _ _ _ _ N A T B Q L M ξ hQ h bad loc p
  have hq := (le_max_left 2 n).trans hQ
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have he : 8*d ≤ Q := hn.trans (Nat.cast_le.mpr ((le_max_right 2 n).trans hQ))
  apply h.simultaneous hq r bad loc
  intro S hS
  exact (mul_le_mul_of_nonneg_left (p S hS) (by positivity)).trans
    (local_scale hc hd hq' he (h.tests S hS).1)

end
end PCF

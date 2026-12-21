import Conjectures.OddEquationRepair
import Conjectures.OddEquationDenominator
import Conjectures.OddEquationDiscrepancy

namespace OddEquation
open Finset
noncomputable section

variable {B : Type} [Fintype B] (E : B → Law) {r n : ℕ}

def budget (r : ℕ) (b : B) :=
  scale E r + r*(scale E r+2)*(E b).loss r + (E b).slack r

theorem budget_nonneg (r : ℕ) (b : B) : 0 ≤ budget E r b := by
  have := (E b).loss_nonneg r
  have := (E b).slack_nonneg r
  unfold budget scale
  positivity

theorem sqrt_one_le (hn : 1 ≤ n) : 1 ≤ Real.sqrt n := by
  simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)

theorem round_stat (hr : 0 < r) (hn : 1 ≤ n) {p : Paint r n} (hp : Distribution p)
    (hb : ExpectedBalanced p) :
    ∃ ψ : Fin n → Fin r, Balanced ψ ∧ ∀ b,
      ((E b).stat (indicate ψ) - (E b).stat p) + (E b).slack r ≤
        budget E r b * Real.sqrt n := by
  obtain ⟨χ,hstat,hc⟩ := discrepancy E hp
  have hd := debt_le hr hb (by unfold scale;positivity) hc
  obtain ⟨ψ,hψ,h⟩ := repair hr χ
  refine ⟨ψ,hψ,fun b => ?_⟩
  have hs := sqrt_one_le hn
  have h1 : (debt χ:ℝ) ≤ r*((scale E r+2)*Real.sqrt n) :=
    hd.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h2 := mul_le_mul_of_nonneg_right h1 ((E b).loss_nonneg r)
  have h3 := mul_le_mul_of_nonneg_left hs ((E b).slack_nonneg r)
  unfold budget
  linarith [(h (E b)),(abs_le.mp (hstat b)).2]

theorem round_colors (hr : 0 < r) (hn : 1 ≤ n) {p : Paint r n} (hp : Distribution p)
    (hb : ExpectedBalanced p) {m : ℝ} (hm : 0 < m) (hd : ∀ b, m ≤ (E b).density n) :
    ∃ ψ : Fin n → Fin r, Balanced ψ ∧ ∀ b,
      (E b).colorFreq (indicate ψ) ≤ (E b).colorFreq p +
        (budget E r b / m) / Real.sqrt n := by
  obtain ⟨ψ,hψ,h⟩ := round_stat E hr hn hp hb
  refine ⟨ψ,hψ,fun b => ?_⟩
  have hpos := hm.trans_le (hd b)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.mpr hn'
  have hh : 0 < (E b).sizeCount n := by
    simpa only [Law.density,lt_div_iff₀ (pow_pos hn' (E b).d),zero_mul] using hpos
  have h0 := ((E b).scaled_diff hn hh hp (indicate_dist ψ)).trans (h b)
  have h1 := (le_div_iff₀ (mul_pos hn' hpos)).mpr h0
  have h2 := div_le_div₀ (mul_nonneg (budget_nonneg E r b) hs.le) le_rfl
    (mul_pos hn' hm) (mul_le_mul_of_nonneg_left (hd b) hn'.le)
  have he : budget E r b * Real.sqrt n / (n*m) = budget E r b / m / Real.sqrt n := by
    field_simp
    rw [Real.sq_sqrt hn'.le]
  rw [he] at h2
  linarith [h1.trans h2]

end
end OddEquation

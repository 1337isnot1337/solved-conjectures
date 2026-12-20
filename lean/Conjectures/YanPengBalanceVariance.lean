import Conjectures.YanPengGapAverage

/-! Quantitative stability for nearly extremal weightings of a clique. -/

namespace YanPengSparsePerfection.Turan
open Finset

variable {r q : ℕ} {x : Fin q → ℝ} {δ : ℝ}

theorem weights_centered (hx : x ∈ simplex (Fin q)) (hd : 0 < δ)
    (pair : ∀ i j, (x i - x j)^2 ≤ δ^2) (i : Fin q) :
    1/(q:ℝ) - δ ≤ x i ∧ x i ≤ 1/(q:ℝ) + δ := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have cmp (j k : Fin q) : x j - δ ≤ x k := by
    by_contra! h
    have hlt : δ < x j - x k := by linarith
    nlinarith [pair j k]
  have hl : ∑ j, (x j - δ) ≤ ∑ _ : Fin q, x i := sum_le_sum fun j _ => cmp j i
  have hu : ∑ _ : Fin q, (x i - δ) ≤ ∑ j, x j := sum_le_sum fun j _ => cmp i j
  simp only [sum_sub_distrib,sum_const,hx.2,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hu
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀' hq]
    linarith
  · rw [← sub_le_iff_le_add,le_div_iff₀' hq]
    linarith

theorem centered_of_dense (hr : 3 ≤ r) (hq : r ≤ q) (hd : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ x ∈ simplex (Fin q),
      (r:ℝ) * dval r q - r.factorial * ζ ≤ (r:ℝ) * lagPoly r (complete r q) x →
      ∀ i, 1/(q:ℝ) - δ ≤ x i ∧ x i ≤ 1/(q:ℝ) + δ := by
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hy : 0 < dval r q := by
    have hc := Nat.choose_pos hq
    have hp : 0 < q := by omega
    rw [dval,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    positivity
  let z := (r:ℝ) * dval r q
  have hz : 0 < z := mul_pos hr' hy
  let ζ := min (z/2/(r.factorial:ℝ)) (δ^2*z/32/(r.factorial:ℝ))
  have hl : (r.factorial:ℝ)*ζ ≤ z/2 := (le_div_iff₀' hf).mp (min_le_left _ _)
  have hu : (r.factorial:ℝ)*ζ ≤ δ^2*z/32 := (le_div_iff₀' hf).mp (min_le_right _ _)
  refine ⟨ζ,by unfold ζ; positivity,fun x hx bound => weights_centered hx hd ?_⟩
  intro i j
  have a := mul_le_mul_of_nonneg_left (Gap.average (by omega : 2 ≤ r)
    (by omega) hx i j) hr'.le
  have b : z/2 ≤ (r:ℝ)*lagPoly r (complete r q) x := by
    unfold z at hl ⊢
    linarith only [bound,hl]
  apply le_of_mul_le_mul_right _ hz
  unfold z at hu b ⊢
  linarith only [bound,hu,a,mul_le_mul_of_nonneg_left b (sq_nonneg (x i - x j))]

end YanPengSparsePerfection.Turan

import Conjectures.Asides.Xkcd2529Imbalance

/-! # A finite switching estimate for events with few possible marked times -/

namespace MarbleWalk.Slots
open Finset
open scoped Classical
noncomputable section

variable {p r q n h : ℕ} {F : Finset Path} {D : ℝ}

private def mass (p r q : ℕ) (F : Finset Path) (u : ℕ → Path → Prop) (t : ℕ) :=
  ∑ w ∈ F, degree p r q false w * bit (u t w)

private theorem mass_shift (hs : Stable n p r q F) (sep : p+q+16 ≤ r)
    {u : ℕ → Path → Prop}
    (moves : ∀ t < h, ∀ w ∈ F, ∀ v ∈ F, Move p r q w v → (u t w ↔ u (t+1) v))
    {t : ℕ} (ht : t ≤ h) :
    mass p r q F u 0 ≤ mass p r q F u t + (t:ℝ) * ∑ w ∈ F, |delta p r q w| := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : mass p r q F u t ≤ ∑ w ∈ F, degree p r q true w * bit (u (t+1) w) := by
      apply transport hs sep
      intro w hw v hv hm
      exact le_of_eq (congrArg bit (propext (moves t ht w hw v hv hm)))
    have e' : mass p r q F u t ≤ mass p r q F u (t+1) + ∑ w ∈ F, |delta p r q w| := by
      apply e.trans
      rw [mass,← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      by_cases hw : u (t+1) w
      · rw [bit_true hw,mul_one,mul_one,delta]
        linarith [neg_le_abs (degree p r q false w - degree p r q true w)]
      · rw [bit_false hw,mul_zero,mul_zero,zero_add]
        exact abs_nonneg _
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [ih (by omega)]

private theorem mass_sum (p r q : ℕ) (F : Finset Path)
    {u : ℕ → Path → Prop}
    (few : ∀ w ∈ F, D * (∑ t ∈ range h, bit (u t w)) ≤ 2*h) :
    D * (∑ t ∈ range h, mass p r q F u t) ≤ 2*h*(q:ℝ)^2 * F.card := by
  unfold mass
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ _ ∈ F, 2*h*(q:ℝ)^2 := by
      refine sum_le_sum fun w hw => ?_
      rw [← mul_sum,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (few w hw) (degree_nonneg _ _ _ _ _)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (degree_le _ _ _ _ _) (by positivity))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

private theorem mass_zero (hs : Stable n p r q F) (sep : p+q+16 ≤ r)
    (hq : 0 < q) (hh : 0 < h) (hD : 0 ≤ D) (hz : (D * h)^2 ≤ q)
    {u : ℕ → Path → Prop}
    (moves : ∀ t < h, ∀ w ∈ F, ∀ v ∈ F, Move p r q w v → (u t w ↔ u (t+1) v))
    (few : ∀ w ∈ F, D * (∑ t ∈ range h, bit (u t w)) ≤ 2*h) :
    D * mass p r q F u 0 ≤ 1003 * (q:ℝ)^2 * F.card := by
  let E := ∑ w ∈ F, |delta p r q w|
  have e : 0 ≤ E := sum_nonneg fun _ _ => abs_nonneg _
  have e' : (h:ℝ) * mass p r q F u 0 ≤
      (∑ t ∈ range h, mass p r q F u t) + h * (h * E) := by
    have he := sum_le_sum (s := range h) (fun t ht =>
      (mass_shift hs sep moves (mem_range.mp ht).le).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp ht).le) e)))
    rw [sum_const, sum_add_distrib, sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at he
    exact he
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hh : (0:ℝ) < h)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left e' hD).trans
  rw [mul_add,show D * (h * (h * E)) = h * ((D * h) * E) by ring]
  have h₁ := mass_sum p r q F few
  have h₂ := mul_le_mul_of_nonneg_left (imbalance hs sep hq hz) (Nat.cast_nonneg h)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Under a stable conditioning, an event at time zero has probability at most
η if it supplies enough outgoing switches and has few possible shifted times. -/
theorem thin (hs : Stable n p r q F) (sep : p+q+16 ≤ r)
    (hq : 0 < q) (hh : 0 < h) (hD : 0 < D) (hz : (D * h)^2 ≤ q)
    {α η : ℝ} (ha : 0 < α) (hη : 1003 ≤ D * α * η)
    {A : Path → Prop} [DecidablePred A] {u : ℕ → Path → Prop}
    (start : ∀ w ∈ F, A w → u 0 w ∧ α * (q:ℝ)^2 ≤ degree p r q false w)
    (moves : ∀ t < h, ∀ w ∈ F, ∀ v ∈ F, Move p r q w v → (u t w ↔ u (t+1) v))
    (few : ∀ w ∈ F, D * (∑ t ∈ range h, bit (u t w)) ≤ 2*h) :
    ((F.filter A).card : ℝ) ≤ η * F.card := by
  have h₀ : α * (q:ℝ)^2 * ((F.filter A).card : ℝ) ≤ mass p r q F u 0 := by
    rw [← bit_sum,mul_sum]
    refine sum_le_sum fun w hw => ?_
    by_cases he : A w
    · obtain ⟨hu,hg⟩ := start w hw he
      rw [bit_true he,bit_true hu,mul_one,mul_one]
      exact hg
    · rw [bit_false he,mul_zero]
      exact mul_nonneg (degree_nonneg _ _ _ _ _) (bit_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D * (α * (q:ℝ)^2) by positivity)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₀ hD.le).trans
  refine (mass_zero hs sep hq hh hD.le hz moves few).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (sq_nonneg (q:ℝ)))
    (Nat.cast_nonneg F.card)).trans_eq (by ring)

end
end MarbleWalk.Slots

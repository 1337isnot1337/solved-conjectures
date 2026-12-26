import Mathlib.Tactic

/-!
# The upper part of a pair inside one stage (README, "Same stage")

Inside one stage the upper part of a mark is `Q_A(w, x) = A_q w + a x + c_w`, with `A_q = ⌊A^2⌋`,
the step `a` and the shifts `c` of its principal label. For a pair with principal labels `i ≠ j`
the upper sum is `A_q (w + v) + a x + b y + c_w + c'_v`.

* `word_sum_decode`: when the non-word parts of both pairs are below `A_q`, the upper sum gives
  `w + v` by division.
* `index_decode`: once the words are known (from the plane, `stage_pair_decode`), the remaining
  integer `a x + b y` gives `x` and `y` when `a, b` are coprime and `x, x' < b`, `y, y' < a`.
-/

namespace CillerueloQuasiSidon

/-- **The word sum by division.** -/
theorem word_sum_decode (Aq s t s' t' e e' : ℕ) (he : e < Aq) (he' : e' < Aq)
    (h : Aq * (s + t) + e = Aq * (s' + t') + e') : s + t = s' + t' := by
  have hA : 0 < Aq := lt_of_le_of_lt (Nat.zero_le _) he
  have d1 : (Aq * (s + t) + e) / Aq = s + t := by
    rw [add_comm, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt he, zero_add]
  have d2 : (Aq * (s' + t') + e') / Aq = s' + t' := by
    rw [add_comm, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt he', zero_add]
  rw [← d1, ← d2, h]

/-- **The progression indices from coprime steps.** -/
theorem index_decode (a b x y x' y' : ℕ) (hab : Nat.Coprime a b) (hx : x < b) (hx' : x' < b)
    (hy : y < a) (hy' : y' < a) (h : a * x + b * y = a * x' + b * y') : x = x' ∧ y = y' := by
  -- reduce to `x ≤ x'` by symmetry
  wlog hle : x ≤ x' generalizing x y x' y'
  · obtain ⟨h1, h2⟩ := this x' y' x y hx' hx hy' hy h.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  have hyy : y' ≤ y := by
    by_contra hlt; push Not at hlt
    have : a * x + b * y < a * x' + b * y' := by
      have := Nat.mul_le_mul_left a hle
      have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < b by omega)
      omega
    omega
  have e : a * (x' - x) = b * (y - y') := by
    rw [Nat.mul_sub, Nat.mul_sub]
    have := Nat.mul_le_mul_left a hle
    have := Nat.mul_le_mul_left b hyy
    omega
  have hdvd : b ∣ a * (x' - x) := ⟨y - y', e⟩
  have hb : b ∣ x' - x := hab.symm.dvd_of_dvd_mul_left hdvd
  have hx0 : x' - x = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega) hb
    omega
  have hxx : x = x' := by omega
  subst hxx
  refine ⟨rfl, ?_⟩
  have hb0 : 0 < b := by omega
  have : b * y = b * y' := by omega
  exact Nat.eq_of_mul_eq_mul_left hb0 this

end CillerueloQuasiSidon

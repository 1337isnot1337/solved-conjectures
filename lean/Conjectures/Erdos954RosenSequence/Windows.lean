import Conjectures.Erdos954RosenSequence.Weighted
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Windows away from zero

`Weight S` is the weighted inequality `(4)` for `s ≤ S`. It gives the window bound `(5)` for
widths up to `S` and the count bound `(6)` up to `2 S`, and `(6)` up to `2 S` gives back `(4)` up
to `2 S` once `S ≥ 10 ^ 6`. The doubling replaces the direct estimate of the written proof, which
starts from a finite check up to `16 000 000`.
-/

namespace Erdos954RosenSequence

open Finset

/-- The inequality `J s ≥ s / L - √s` with `L = 13 / 10`, for `0 ≤ s ≤ S`. -/
def Weight (S : ℝ) : Prop := ∀ s : ℝ, 0 ≤ s → s ≤ S → 10 / 13 * s - √s ≤ J s

/-! ### Counting new pairs by rows -/

theorem A_sub {p n : ℕ} (h : p ≤ n) : A n - A p = #(T n \ T p) := by
  rw [card_sdiff_of_subset (T_subset h)]; rfl

/-- The pairs with one member above `p` and the other at most `h`, counted by either member. -/
theorem rows_swap {p h y : ℕ} (hh : h ≤ y) :
    ∑ z ∈ T h, (A (y - z) - A p) ≤ ∑ c ∈ T y \ T p, A (y - c) := by
  have h1 : ∀ z ∈ T h, A (y - z) - A p ≤ #{c ∈ T y \ T p | c + z ≤ y} := fun z hz => by
    have hz := (T_bounds hz).2
    rcases Nat.lt_or_ge (y - z) p with h | h
    · rw [Nat.sub_eq_zero_of_le (A_mono h.le)]; exact Nat.zero_le _
    · rw [A_sub h]
      refine card_le_card fun c hc => ?_
      rw [mem_sdiff] at hc
      have h2 := (T_bounds hc.1).2
      rw [mem_filter, mem_sdiff]
      exact ⟨⟨T_subset (Nat.sub_le y z) hc.1, hc.2⟩, by omega⟩
  have h2 : ∀ c ∈ T y \ T p, #{z ∈ T h | c + z ≤ y} ≤ A (y - c) := fun c hc => by
    refine card_le_card fun z hz => ?_
    rw [mem_filter] at hz
    obtain ⟨k, hk, e, _⟩ := mem_T.mp hz.1
    exact mem_T.mpr ⟨k, hk, e, by omega⟩
  refine (sum_le_sum h1).trans (le_trans (le_of_eq ?_) (sum_le_sum h2))
  simp only [card_filter]
  exact sum_comm

/-- New ordered pairs between `m` and `m + h`, when `h ≤ m`. -/
theorem O_add_le {m h : ℕ} (hm : h ≤ m) :
    O m + 2 * ∑ z ∈ T h, (A (m + h - z) - A m) ≤ O (m + h) := by
  have h1 := rows_swap (p := m) (h := h) (y := m + h) (by omega)
  have h2 : ∑ x ∈ T m, A (m - x) + ∑ z ∈ T h, (A (m + h - z) - A m) ≤
      ∑ x ∈ T m, A (m + h - x) := by
    have h3 : ∑ z ∈ T h, (A (m + h - z) - A m) ≤ ∑ x ∈ T m, (A (m + h - x) - A (m - x)) :=
      (sum_le_sum fun z _ => Nat.sub_le_sub_left (A_mono (Nat.sub_le m z)) _).trans
        (sum_le_sum_of_subset (T_subset hm))
    refine (Nat.add_le_add_left h3 _).trans (le_of_eq ?_)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.add_sub_cancel' (A_mono (by omega))
  rw [O_eq, O_eq, ← sum_sdiff (T_subset (show m ≤ m + h by omega))]
  omega

/-- The count at the term `y = m + h` bounds the terms in `(m, m + h]`. -/
theorem contact_le {k m h : ℕ} (hk : rosen k = m + h) (hm : h ≤ m) :
    (A (m + h) - A m) + ∑ z ∈ T h, (A (m + h - z) - A m) ≤ h := by
  have h1 := O_add_le hm
  have h2 := two_mul_R_eq (m + h)
  have h3 := two_mul_R_eq m
  have h4 := R_rosen k
  have h5 := le_R m
  have h6 : A (m / 2) ≤ A ((m + h) / 2) := A_mono (by omega)
  have h7 : A m ≤ A (m + h) := A_mono (by omega)
  rw [hk] at h4
  omega

/-! ### The window bound -/

/-- `(5)` for windows that end at a term. -/
theorem window_contact {S : ℝ} (hW : Weight S) {k t : ℕ} (ht : 2 * t ≤ rosen k)
    (htS : (t : ℝ) ≤ S) :
    (A (rosen k) : ℝ) - A (rosen k - t) ≤ 13 / 10 * √t := by
  set y := rosen k
  let F : ℕ → ℝ := fun u => (A y : ℝ) - A (y - u) - 13 / 10 * √u
  obtain ⟨h, hh, hmax⟩ := exists_max_image {u ∈ range (y + 1) | 2 * u ≤ y ∧ (u : ℝ) ≤ S} F
    ⟨t, by simp only [mem_filter, mem_range]; exact ⟨by omega, ht, htS⟩⟩
  simp only [mem_filter, mem_range] at hh hmax
  have hF : F h ≤ 0 := by
    have hy : y = y - h + h := by omega
    have h1 := contact_le (k := k) (m := y - h) (h := h) hy (by omega)
    rw [← hy] at h1
    have h2 : (A y : ℝ) - A (y - h) + ∑ z ∈ T h, ((A (y - z) : ℝ) - A (y - h)) ≤ h := by
      have : (((A y - A (y - h)) + ∑ z ∈ T h, (A (y - z) - A (y - h)) : ℕ) : ℝ) ≤ h := by
        exact_mod_cast h1
      push_cast [Nat.cast_sub (A_mono (Nat.sub_le y h))] at this
      refine le_trans (add_le_add_right (sum_le_sum fun z _ => ?_) _) this
      have : (A (y - z) : ℝ) ≤ ((A (y - z) - A (y - h) : ℕ) : ℝ) + A (y - h) := by
        exact_mod_cast (show A (y - z) ≤ A (y - z) - A (y - h) + A (y - h) by omega)
      linarith
    have h3 : 13 / 10 * J h ≤ ∑ z ∈ T h, ((A (y - z) : ℝ) - A (y - h)) := by
      rw [J, Nat.floor_natCast, mul_sum]
      refine sum_le_sum fun z hz => ?_
      have hz := (T_bounds hz).2
      have h4 := hmax z ⟨by omega, by omega, le_trans (by exact_mod_cast hz) hh.2.2⟩
      simp only [F] at h4
      linarith
    have h5 := hW h (Nat.cast_nonneg h) hh.2.2
    simp only [F]
    linarith
  have := hmax t ⟨by omega, ht, htS⟩
  simp only [F] at this hF
  linarith

/-- `(5)` for widths up to `S`. -/
theorem window_of_weight {S : ℝ} (hW : Weight S) {x h : ℕ} (hx : h ≤ x) (hS : (h : ℝ) ≤ S) :
    (A (x + h) : ℝ) - A x ≤ 13 / 10 * √h := by
  have h1 := rosen_A_le (x + h)
  set k := A (x + h) with hk
  rcases Nat.lt_or_ge x (rosen k) with h2 | h2
  · have h3 := window_contact hW (k := k) (t := rosen k - x) (by omega)
      (le_trans (by exact_mod_cast (show rosen k - x ≤ h by omega)) hS)
    rw [show rosen k - (rosen k - x) = x by omega, A_rosen] at h3
    refine h3.trans ?_
    gcongr
    omega
  · have h3 : k ≤ A x := le_A_iff.mpr h2
    have h4 : (k : ℝ) ≤ A x := by exact_mod_cast h3
    have := Real.sqrt_nonneg (h : ℝ)
    linarith

/-! ### The improved count -/

theorem A_bound_contact {S : ℝ} (hW : Weight S) {k : ℕ} (hS : (rosen k : ℝ) ≤ 2 * S) :
    (k : ℝ) ≤ 193 / 100 * √(rosen k) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp
    · rw [rosen_one]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, m = k / 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  set y := rosen k with hy
  set q := rosen m with hq
  have hqy : 2 * q ≤ y := by
    have h1 := rosen_superadd m m
    have h2 := rosen_strictMono.monotone (show m + m ≤ k by omega)
    omega
  have hqS : (q : ℝ) ≤ S := by
    have : (2 * q : ℝ) ≤ y := by exact_mod_cast hqy
    linarith
  -- rows and columns
  have h1 : 2 * ∑ z ∈ T q, A (y - z) ≤ O y + m * m := by
    have h1 := rows_swap (p := q) (h := q) (y := y) (by omega)
    have h2 : ∑ z ∈ T q, A (y - z) ≤ ∑ z ∈ T q, (A (y - z) - A q) + m * m := by
      calc _ ≤ ∑ z ∈ T q, ((A (y - z) - A q) + A q) := sum_le_sum fun z _ => by omega
        _ = _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          change _ + A q * A q = _
          rw [hq, A_rosen]
    rw [O_eq, ← sum_sdiff (T_subset (show q ≤ y by omega))]
    omega
  have h2 : (m : ℝ) * k - 13 / 10 * ∑ z ∈ T q, √z ≤ ((∑ z ∈ T q, A (y - z) : ℕ) : ℝ) := by
    have e : (m : ℝ) * k = ∑ z ∈ T q, (k : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      change _ = ((A q : ℕ) : ℝ) * k
      rw [hq, A_rosen]
    rw [e, mul_sum, ← sum_sub_distrib]
    push_cast
    refine sum_le_sum fun z hz => ?_
    have hz := (T_bounds hz).2
    have h3 := window_of_weight hW (x := y - z) (h := z) (by omega)
      (le_trans (by exact_mod_cast hz) hqS)
    rw [show y - z + z = y by omega, hy, A_rosen] at h3
    linarith
  have h3 : ∑ z ∈ T q, √z = m * √q - J q := by
    rw [J, Nat.floor_natCast, sum_sub_distrib, sum_const, nsmul_eq_mul]
    change _ = _ - (((A q : ℕ) : ℝ) * √q - _)
    rw [hq, A_rosen]; ring
  have h4 := hW q (Nat.cast_nonneg q) hqS
  have h5 : m ≤ A (y / 2) := le_A_iff.mpr (by omega)
  have h6 : ((2 * y : ℕ) : ℝ) = (O y + A (y / 2) + 2 * k : ℕ) := by rw [hy, two_mul_rosen]
  have h1' : (2 : ℝ) * ((∑ z ∈ T q, A (y - z) : ℕ) : ℝ) ≤ O y + m * m := by exact_mod_cast h1
  have h5' : (m : ℝ) ≤ A (y / 2) := by exact_mod_cast h5
  push_cast at h6
  have h7 : (m + 1) * √q - 10 / 13 * q ≤ 13 / 40 * ((m : ℝ) + 1) ^ 2 := by
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
    nlinarith [sq_nonneg (20 * √q - 13 * ((m : ℝ) + 1))]
  have h8 : 2 * (y : ℝ) ≥ 2 * k + m + 2 * m * k - m ^ 2 - 169 / 200 * (m + 1) ^ 2 := by
    nlinarith
  have h9 : 431 / 800 * (k : ℝ) ^ 2 ≤ 2 * y := by
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rcases (show k = 2 * m ∨ k = 2 * m + 1 by omega) with e | e
    · have : (k : ℝ) = 2 * m := by exact_mod_cast e
      rw [this] at h8 ⊢; nlinarith
    · have : (k : ℝ) = 2 * m + 1 := by exact_mod_cast e
      rw [this] at h8 ⊢; nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)]
  nlinarith [Nat.cast_nonneg (α := ℝ) y]

/-- `(6)` up to `2 S`. -/
theorem A_bound_of_weight {S : ℝ} (hW : Weight S) {t : ℝ} (ht : 0 ≤ t) (hS : t ≤ 2 * S) :
    (A ⌊t⌋₊ : ℝ) ≤ 193 / 100 * √t := by
  have h1 : (rosen (A ⌊t⌋₊) : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (rosen_A_le _)
  exact (A_bound_contact hW (h1.trans hS)).trans (by gcongr)

/-- The weighted inequality passes from `S` to `2 S`. -/
theorem Weight.double {S : ℝ} (hS : 1000000 ≤ S) (hW : Weight S) : Weight (2 * S) := by
  intro s h0 hs
  rcases le_total s S with h | h
  · exact hW s h0 h
  have hs0 : 0 < s := by linarith
  have hc := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have c0 : 0 < √2 := by positivity
  have c1 : 1.41421 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have c2 : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1 := J_lower (β := 193 / 100) hs0 (by linarith)
    fun t t0 t1 => A_bound_of_weight hW t0 (t1.trans hs)
  have hr := Real.sq_sqrt h0
  have r0 : 1000 ≤ √s := Real.le_sqrt_of_sq_le (by linarith)
  have hpi := Real.pi_lt_d4
  set r := √s
  set c := √2
  by_contra hJ
  have hJ := not_le.mp hJ
  -- after dividing by `s`
  have h2 : (1 - Real.pi / 4) * s - 2 - 2 * (4 + c) / 3 * r ≤
      (c + 193 / 100) * (J s - c / 2 * s + 3 / 2 * r) := by
    refine le_of_mul_le_mul_left ?_ hs0
    linarith
  have h3 : (c + 193 / 100) * (J s - c / 2 * s + 3 / 2 * r) ≤
      (c + 193 / 100) * ((10 / 13 - c / 2) * s + r / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith
  have h4 : (c + 193 / 100) * (10 / 13 - c / 2) ≤ 0.2079 := by nlinarith
  have h5 : (c + 193 / 100) * (r / 2) + 2 * (4 + c) / 3 * r ≤ 5.3 * r := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h4 h0
  have h7 : 0.2145 * s ≤ (1 - Real.pi / 4) * s := by
    refine mul_le_mul_of_nonneg_right ?_ h0; linarith
  nlinarith

end Erdos954RosenSequence

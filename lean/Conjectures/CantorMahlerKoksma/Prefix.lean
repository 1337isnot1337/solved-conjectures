import Conjectures.CantorMahlerKoksma.StageAlg
import Conjectures.CantorMahlerKoksma.Digits

/-!
# Prefixes of digit expansions
-/

namespace CantorMahlerKoksma

open Finset

noncomputable section

/-- The integer whose base-`b` digits are `D 1, …, D n`. -/
def pre (b : ℕ) (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b * pre b D n + D (n + 1)

theorem pre_lt {b : ℕ} {D : ℕ → ℕ} (hD : ∀ i, D i < b) (n : ℕ) : pre b D n < b ^ n := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    have := hD (n + 1)
    rw [pre, pow_succ']
    calc _ < b * pre b D n + b := by omega
      _ = b * (pre b D n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- The prefix determines the digits. -/
theorem pre_inj {b : ℕ} {D D' : ℕ → ℕ} (hD : ∀ i, D i < b) (hD' : ∀ i, D' i < b) :
    ∀ n, pre b D n = pre b D' n → ∀ i, 1 ≤ i → i ≤ n → D i = D' i
  | 0, _, i, h1, h2 => by omega
  | n + 1, h, i, h1, h2 => by
    simp only [pre] at h
    have a1 := hD (n + 1)
    have a2 := hD' (n + 1)
    have e1 : D (n + 1) = D' (n + 1) := by
      have := congrArg (· % b) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] using this
    have e2 : pre b D n = pre b D' n := by
      rw [e1] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by omega)
    rcases Nat.lt_or_ge i (n + 1) with h3 | h3
    · exact pre_inj hD hD' n e2 i h1 (by omega)
    · rwa [show i = n + 1 by omega]

theorem val_step {b : ℕ} (hb : 2 ≤ b) {e : ℕ → ℝ} {C : ℝ} (he : ∀ i, |e i| ≤ C) :
    val b e = (e 1 + val b fun i => e (i + 1)) / b := by
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  rw [val, (summable_digits hb he).tsum_eq_zero_add, val, add_div, ← tsum_div_const]
  congr 1
  · simp
  · exact tsum_congr fun i => by rw [pow_succ _ (i + 1)]; field_simp

theorem val_eq_pre {b : ℕ} (hb : 2 ≤ b) {D : ℕ → ℕ} (hD : ∀ i, D i < b) (n : ℕ) :
    val b (fun i => (D i : ℝ)) =
      (pre b D n + val b fun i => (D (i + n) : ℝ)) / (b : ℝ) ^ n := by
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [ih, val_step hb (e := fun i => (D (i + n) : ℝ)) (C := b) fun i => by
      rw [Nat.abs_cast]; exact_mod_cast (hD _).le]
    have : ∀ i, i + 1 + n = i + (n + 1) := fun i => by ring
    simp only [this]
    rw [pre, pow_succ, zero_add]
    push_cast; field_simp; ring

theorem val_nonneg {b : ℕ} (D : ℕ → ℕ) : 0 ≤ val b fun i => (D i : ℝ) :=
  tsum_nonneg fun i => by positivity

theorem hasSum_top {b : ℕ} (hb : 2 ≤ b) :
    HasSum (fun i : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (i + 1)) 1 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h := (hasSum_geometric_of_lt_one (r := (b : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (((b : ℝ) - 1) / b)
  have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
  convert h using 1
  · funext i; rw [pow_succ, inv_pow]; field_simp
  · field_simp

theorem abs_val_le {b : ℕ} (hb : 2 ≤ b) {e : ℕ → ℝ} (he : ∀ i, |e i| ≤ b - 1) : |val b e| ≤ 1 := by
  rw [val, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hasSum_top hb) fun i => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ (i + 1))]
  gcongr; exact he _

theorem digit_abs {b : ℕ} {D : ℕ → ℕ} (hD : ∀ i, D i < b) (i : ℕ) : |(D i : ℝ)| ≤ b - 1 := by
  rw [Nat.abs_cast, le_sub_iff_add_le]; exact_mod_cast hD i

theorem val_mem {b : ℕ} (hb : 2 ≤ b) {D : ℕ → ℕ} (hD : ∀ i, D i < b) :
    0 ≤ val b (fun i => (D i : ℝ)) ∧ val b (fun i => (D i : ℝ)) ≤ 1 :=
  ⟨val_nonneg D, (le_abs_self _).trans (abs_val_le hb (digit_abs hD))⟩

theorem val_sub {b : ℕ} (hb : 2 ≤ b) {e f : ℕ → ℝ} {C : ℝ} (he : ∀ i, |e i| ≤ C)
    (hf : ∀ i, |f i| ≤ C) : val b (fun i => e i - f i) = val b e - val b f := by
  rw [val, val, val, ← (summable_digits hb he).tsum_sub (summable_digits hb hf)]
  exact tsum_congr fun i => by rw [sub_div]

/-- The numerator of the rational number with digits `D 1, …, D t` followed by the period of `bg`. -/
def numer (b L : ℕ) (bg : ℕ → ℕ) (t : ℕ) (D : ℕ → ℕ) : ℕ :=
  (b ^ L - 1) * pre b D t + pre b bg L

theorem numer_spec {b c L t : ℕ} {bg D : ℕ → ℕ} (hb : 2 ≤ b) (hc : c.Coprime b) (hL : 0 < L)
    (hbg : ∀ i, bg i < b) (hper : ∀ i, bg (i + L) = bg i) (hD : ∀ i, D i < b) (ht : 0 < t)
    (hLt : L ∣ t) (htop : D t = bg 0 + c) (hafter : ∀ i, t < i → D i = bg i) :
    val b (fun i => (D i : ℝ)) = startRat b (b ^ L - 1) t (numer b L bg t D) ∧
      (numer b L bg t D).Coprime b ∧ numer b L bg t D ≤ (b ^ L - 1) * b ^ t := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hM1 : b ^ L - 1 + 1 = b ^ L := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have hM2 : 0 < b ^ L - 1 := by
    have : 2 ^ 1 ≤ b ^ L := (Nat.pow_le_pow_left hb 1).trans (Nat.pow_le_pow_right (by omega) hL)
    omega
  have hMR : (((b ^ L - 1 : ℕ)) : ℝ) = (b : ℝ) ^ L - 1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hM1
  have hM0 : (0 : ℝ) < (b : ℝ) ^ L - 1 := by rw [← hMR]; exact_mod_cast hM2
  have hpert : ∀ m i, bg (i + L * m) = bg i := by
    intro m; induction m with
    | zero => simp
    | succ m ih => intro i; rw [mul_add, mul_one, ← add_assoc, hper, ih]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := val_eq_pre hb hbg L
    simp only [hper] at h1
    have h2 : val b (fun i => (bg i : ℝ)) = pre b bg L / ((b : ℝ) ^ L - 1) := by
      rw [eq_div_iff (by positivity : (b : ℝ) ^ L ≠ 0)] at h1
      rw [eq_div_iff hM0.ne']; linarith
    have h3 := val_eq_pre hb hD t
    have h4 : (val b fun i => (D (i + t) : ℝ)) = val b fun i => (bg i : ℝ) := by
      rw [val, val]
      refine tsum_congr fun i => ?_
      obtain ⟨m, rfl⟩ := hLt
      rw [hafter _ (by omega), hpert]
    rw [h3, h4, h2, startRat, numer]
    push_cast [hMR]
    field_simp
  · have key : (b : ℤ) ∣ (numer b L bg t D : ℤ) + c := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      have hbL : bg (L' + 1) = bg 0 := by have := hper 0; rwa [zero_add] at this
      rw [numer]
      simp only [Nat.succ_eq_add_one] at *
      rw [pre, pre, htop, hbL]
      have e : ((b ^ (L' + 1) - 1 : ℕ) : ℤ) = (b : ℤ) ^ (L' + 1) - 1 := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast hM1
      push_cast [e]
      refine ⟨(b : ℤ) ^ L' * (b * pre b D t' + (bg 0 + c)) - pre b D t' + pre b bg L', ?_⟩
      ring
    have key' : b ∣ numer b L bg t D + c := by exact_mod_cast key
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp h1 h2 => ?_)
    have h3 : p ∣ c := (Nat.dvd_add_right h2).1 (h1.trans key')
    have h4 := Nat.dvd_gcd h3 h1
    rw [hc.gcd_eq_one] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
  · have h1 := pre_lt hD t
    have h2 := pre_lt hbg L
    rw [numer]
    calc _ ≤ (b ^ L - 1) * pre b D t + (b ^ L - 1) := by omega
      _ = (b ^ L - 1) * (pre b D t + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1

end

end CantorMahlerKoksma

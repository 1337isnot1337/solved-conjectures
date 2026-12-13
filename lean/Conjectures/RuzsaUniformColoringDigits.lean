import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Ruzsa uniform progressions: digits of equal-color pairs are affine

Section 2 of `results/ruzsa-uniform-progressions/coloring.md`.

We work in base `q` with `q` coprime to `H!`. A digit `z ∈ [0, q)` gets the digit color
`(z mod H!, ⌊4 H z / q⌋, ℓ(z + 1) mod P, ℓ(q - z) mod P)`, where `ℓ` is an integer
logarithm to base `γ = 1 + 1/H` (`flog` below; it is the first index `e` with
`x H^e < (H+1)^e`) and `P = 2 H² + 1`. The written proof uses the real floor logarithm
and a smaller modulus; the only property used is that two positive integers with ratio
between `γ` and `1 + 2H` get different values modulo `P` (`flog_mod_ne`).

The main results are `digits_affine_triple` and `digits_affine_pairs`: if the terms of an
integer progression at three positions, or at two disjoint pairs of positions in `[0, H]`,
agree in digit color at every digit place within the triple, or within each pair, then at
every digit place the actual digits are affine in the position.
-/

namespace RuzsaUniform.Coloring

/-! ## An integer logarithm to base `1 + 1/H` -/

lemma pow_mul_add_le (H : ℕ) : ∀ e : ℕ, H ^ e * (H + e) ≤ (H + 1) ^ e * H
  | 0 => by simp
  | e + 1 => by
    have ih := pow_mul_add_le H e
    have h2 : H ^ e ≤ (H + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ H) e
    calc H ^ (e + 1) * (H + (e + 1)) = H * (H ^ e * (H + e)) + H ^ e * H := by ring
      _ ≤ H * ((H + 1) ^ e * H) + (H + 1) ^ e * H := by gcongr
      _ = (H + 1) ^ (e + 1) * H := by ring

lemma exists_flog (H x : ℕ) (hH : 1 ≤ H) : ∃ e : ℕ, x * H ^ e < (H + 1) ^ e := by
  refine ⟨x * H, ?_⟩
  have h := pow_mul_add_le H (x * H)
  have hpos : 0 < H ^ (x * H) := pow_pos (by omega) _
  have : x * H ^ (x * H) * H < (H + 1) ^ (x * H) * H := by
    calc x * H ^ (x * H) * H < H ^ (x * H) * (H + x * H) := by nlinarith
      _ ≤ _ := h
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

/-- `flog H x` is the first `e` with `x * H^e < (H+1)^e`, i.e. `⌊log_γ x⌋ + 1` for `x ≥ 1`. -/
noncomputable def flog (H x : ℕ) : ℕ :=
  if hH : 1 ≤ H then Nat.find (exists_flog H x hH) else 0

lemma flog_spec {H : ℕ} (hH : 1 ≤ H) (x : ℕ) : x * H ^ flog H x < (H + 1) ^ flog H x := by
  unfold flog; rw [dite_eq_left hH]; exact Nat.find_spec (exists_flog H x hH)

lemma flog_min {H : ℕ} (hH : 1 ≤ H) (x e : ℕ) (he : e < flog H x) :
    (H + 1) ^ e ≤ x * H ^ e := by
  unfold flog at he; rw [dite_eq_left hH] at he
  exact not_lt.mp (Nat.find_min (exists_flog H x hH) he)

lemma flog_le {H : ℕ} (hH : 1 ≤ H) (x e : ℕ) (he : x * H ^ e < (H + 1) ^ e) :
    flog H x ≤ e := by
  unfold flog; rw [dite_eq_left hH]; exact Nat.find_min' (exists_flog H x hH) he

lemma one_le_flog {H : ℕ} (hH : 1 ≤ H) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ flog H x := by
  by_contra h
  push Not at h
  have := flog_spec hH x
  have h0 : flog H x = 0 := by omega
  rw [h0] at this
  simp at this
  omega

/-- If `x (H+1) ≤ y H` then `flog` increases. -/
lemma flog_lt_flog {H : ℕ} (hH : 1 ≤ H) {x y : ℕ} (hx : 1 ≤ x) (hxy : x * (H + 1) ≤ y * H) :
    flog H x < flog H y := by
  have hxy' : x ≤ y := by nlinarith
  by_contra hcon
  push Not at hcon
  -- every e ≤ flog H x is feasible for y
  set f := flog H x with hf
  have hf1 : 1 ≤ f := one_le_flog hH hx
  have hfeas : (H + 1) ^ f ≤ y * H ^ f := by
    have h1 := flog_min hH x (f - 1) (by omega)
    have hpow : f = (f - 1) + 1 := by omega
    rw [hpow, pow_succ, pow_succ]
    calc (H + 1) ^ (f - 1) * (H + 1) ≤ x * H ^ (f - 1) * (H + 1) := by gcongr
      _ = H ^ (f - 1) * (x * (H + 1)) := by ring
      _ ≤ H ^ (f - 1) * (y * H) := by gcongr
      _ = y * (H ^ (f - 1) * H) := by ring
  have hspec := flog_spec hH y
  rcases Nat.eq_or_lt_of_le hcon with h | h
  · rw [h] at hspec; omega
  · have := flog_min hH x (flog H y) h
    have : (H + 1) ^ flog H y ≤ y * H ^ flog H y := by
      calc (H + 1) ^ flog H y ≤ x * H ^ flog H y := this
        _ ≤ y * H ^ flog H y := by gcongr
    omega

/-- The constant `c = 2 H²` satisfies `(2H+1) H^c ≤ (H+1)^c`. -/
lemma two_mul_add_one_pow_le (H : ℕ) (hH : 1 ≤ H) :
    (2 * H + 1) * H ^ (2 * H ^ 2) ≤ (H + 1) ^ (2 * H ^ 2) := by
  have h := pow_mul_add_le H (2 * H ^ 2)
  have hpos : 0 < H := by omega
  have : (2 * H + 1) * H ^ (2 * H ^ 2) * H ≤ (H + 1) ^ (2 * H ^ 2) * H := by
    calc (2 * H + 1) * H ^ (2 * H ^ 2) * H = H ^ (2 * H ^ 2) * (H + 2 * H ^ 2) := by ring
      _ ≤ _ := h
  exact le_of_mul_le_mul_right this hpos

/-- If `y ≤ (2H+1) x` then `flog H y ≤ flog H x + 2 H²`. -/
lemma flog_le_flog_add {H : ℕ} (hH : 1 ≤ H) {x y : ℕ} (hyx : y ≤ (2 * H + 1) * x) :
    flog H y ≤ flog H x + 2 * H ^ 2 := by
  apply flog_le hH
  have hs := flog_spec hH x
  have hc := two_mul_add_one_pow_le H hH
  set f := flog H x
  set c := 2 * H ^ 2
  rw [pow_add, pow_add]
  calc y * (H ^ f * H ^ c) ≤ (2 * H + 1) * x * (H ^ f * H ^ c) := by gcongr
    _ = (x * H ^ f) * ((2 * H + 1) * H ^ c) := by ring
    _ ≤ (x * H ^ f) * (H + 1) ^ c := by gcongr
    _ < (H + 1) ^ f * (H + 1) ^ c := by
        apply Nat.mul_lt_mul_of_pos_right hs
        exact pow_pos (by omega) _

/-- The modulus for the boundary tests. -/
def bmod (H : ℕ) : ℕ := 2 * H ^ 2 + 1

/-- Two positive integers whose ratio lies between `1 + 1/H` and `1 + 2H` have different
`flog` modulo `2H² + 1`. -/
lemma flog_mod_ne {H : ℕ} (hH : 1 ≤ H) {x y : ℕ} (hx : 1 ≤ x) (hxy : x * (H + 1) ≤ y * H)
    (hyx : y ≤ (2 * H + 1) * x) : flog H x % bmod H ≠ flog H y % bmod H := by
  have h1 := flog_lt_flog hH hx hxy
  have h2 := flog_le_flog_add hH hyx
  intro h
  have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hd : 0 < flog H y - flog H x := by omega
  have hd' : flog H y - flog H x < bmod H := by unfold bmod; omega
  have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero this) hd'
  omega

/-! ## Digit colors -/

/-- The digit color of `z ∈ [0, q)`, as a tuple of integers. -/
noncomputable def dcolor (H q : ℕ) (z : ℤ) : ℤ × ℤ × ℕ × ℕ :=
  (z % (Nat.factorial H : ℤ), 4 * H * z / q, flog H (z + 1).toNat % bmod H,
    flog H ((q : ℤ) - z).toNat % bmod H)

/-- Digit `p` of `X` in base `q`. -/
def digit (q : ℕ) (p : ℕ) (X : ℤ) : ℤ := X / (q : ℤ) ^ p % q

lemma digit_zero (q : ℕ) (X : ℤ) : digit q 0 X = X % q := by simp [digit]

lemma digit_succ (q : ℕ) (p : ℕ) (X : ℤ) : digit q (p + 1) X = digit q p (X / q) := by
  unfold digit
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ, mul_comm]

/-! ### Elementary consequences of equal digit colors -/

lemma abs_sub_lt_of_ediv_eq {q : ℤ} (hq : 0 < q) {a b : ℤ} (h : a / q = b / q) :
    |a - b| < q := by
  have ha := Int.emod_add_ediv_mul a q
  have hb := Int.emod_add_ediv_mul b q
  have h1 := Int.emod_nonneg a hq.ne'
  have h2 := Int.emod_lt_of_pos a hq
  have h3 := Int.emod_nonneg b hq.ne'
  have h4 := Int.emod_lt_of_pos b hq
  rw [abs_lt]; constructor <;> nlinarith

/-- Equal bins give a small difference. -/
lemma bin_close {H q : ℕ} (hq : 0 < q) {z₁ z₂ : ℤ}
    (h : 4 * (H : ℤ) * z₁ / q = 4 * H * z₂ / q) : 4 * (H : ℤ) * |z₁ - z₂| < q := by
  have := abs_sub_lt_of_ediv_eq (by exact_mod_cast hq) h
  have hH : (0 : ℤ) ≤ 4 * H := by positivity
  calc 4 * (H : ℤ) * |z₁ - z₂| = |4 * H * z₁ - 4 * H * z₂| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hH]
    _ < q := this

/-- A multiple of `q` with absolute value below `q` vanishes. -/
lemma eq_zero_of_dvd_of_abs_lt {q x : ℤ} (hd : q ∣ x) (hx : |x| < q) : x = 0 := by
  obtain ⟨c, rfl⟩ := hd
  have hq : 0 < q := lt_of_le_of_lt (abs_nonneg _) hx
  rw [abs_mul, abs_of_pos hq] at hx
  have : |c| < 1 := by
    by_contra h; push Not at h; nlinarith
  have : c = 0 := by rw [abs_lt] at this; omega
  simp [this]

/-! ## The units digits -/

section Units

variable {H q : ℕ}

/-- Equal colors give equal residues modulo `H!`, hence divisibility by a gap. -/
lemma gap_dvd_of_mod_eq {z₁ z₂ : ℤ} {g : ℕ} (hg : 1 ≤ g) (hgH : g ≤ H)
    (h : z₁ % (Nat.factorial H : ℤ) = z₂ % (Nat.factorial H : ℤ)) : (g : ℤ) ∣ z₁ - z₂ := by
  have h1 : (Nat.factorial H : ℤ) ∣ z₁ - z₂ := Int.ModEq.dvd h.symm
  exact dvd_trans (by exact_mod_cast Nat.dvd_factorial (by omega) hgH) h1

/-- `flog_mod_ne` for integers. -/
lemma flog_mod_ne_int {H : ℕ} (hH : 1 ≤ H) {x y : ℤ} (hx : 1 ≤ x)
    (hxy : x * (H + 1) ≤ y * H) (hyx : y ≤ (2 * H + 1) * x) :
    flog H x.toNat % bmod H ≠ flog H y.toNat % bmod H := by
  have hHz : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hy : 1 ≤ y := by nlinarith
  apply flog_mod_ne hH
  · omega
  · zify [show (0 : ℤ) ≤ x by omega, show (0 : ℤ) ≤ y by omega]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact hxy
  · zify [show (0 : ℤ) ≤ x by omega, show (0 : ℤ) ≤ y by omega]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact hyx

/-- The ratio estimate behind both boundary tests: if `1 ≤ x ≤ g h` and `g h < 2 x` with
`1 ≤ g ≤ H`, `0 ≤ h`, `1 ≤ s ≤ H`, then `x` and `x + s h` have ratio in `[γ, 1 + 2H]`. -/
lemma ratio_bounds {H : ℤ} {x g h s : ℤ} (hH : 1 ≤ H) (hg : 1 ≤ g) (hgH : g ≤ H)
    (hh : 0 ≤ h) (hs : 1 ≤ s) (hsH : s ≤ H) (hxg : x ≤ g * h) (hgx : g * h < 2 * x) :
    x * (H + 1) ≤ (x + s * h) * H ∧ x + s * h ≤ (2 * H + 1) * x := by
  have h1 : g * h ≤ H * h := mul_le_mul_of_nonneg_right hgH hh
  have h2 : H * h ≤ H * (s * h) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h3 : h ≤ g * h := by nlinarith
  have h4 : s * h ≤ H * h := mul_le_mul_of_nonneg_right hsH hh
  have h5 : H * h ≤ H * (2 * x) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  constructor
  · have : x * (H + 1) - (x + s * h) * H = x - H * (s * h) := by ring
    linarith
  · have : (2 * H + 1) * x - (x + s * h) = H * (2 * x) - s * h := by ring
    linarith

/-- Core of the no-wrap argument, for a nonnegative slope. -/
lemma no_wrap_core (hH : 1 ≤ H) (hq : 0 < q) {za zb zc ze h : ℤ} {s t w : ℕ}
    (hs : 1 ≤ s) (hsH : s ≤ H) (ht : 1 ≤ t) (htH : t ≤ H) (hwH : w ≤ H)
    (ha0 : 0 ≤ za) (haq : za < q) (hbq : zb < q)
    (hc0 : 0 ≤ zc) (hcq : zc < q)
    (hh : 0 ≤ h) (hb : zb = za + s * h) (he : ze = zc + t * h)
    (hdvd : (q : ℤ) ∣ zc - za - w * h) (hbin : 4 * (H : ℤ) * (s * h) < q)
    (hA : flog H ((q : ℤ) - za).toNat % bmod H = flog H ((q : ℤ) - zb).toNat % bmod H)
    (hC : flog H (zc + 1).toNat % bmod H = flog H (ze + 1).toNat % bmod H) :
    zc = za + w * h := by
  have hHz : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hsz : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hsHz : (s : ℤ) ≤ H := by exact_mod_cast hsH
  have htz : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have htHz : (t : ℤ) ≤ H := by exact_mod_cast htH
  have hwHz : (w : ℤ) ≤ H := by exact_mod_cast hwH
  have hw0 : (0 : ℤ) ≤ w := by positivity
  have hwh : (w : ℤ) * h ≤ H * (s * h) := by
    have h1 : (w : ℤ) * h ≤ H * h := mul_le_mul_of_nonneg_right hwHz hh
    have h2 : (H : ℤ) * h ≤ H * (s * h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  have hwh0 : 0 ≤ (w : ℤ) * h := mul_nonneg hw0 hh
  have hHsh : (H : ℤ) * (s * h) * 4 < q := by linarith
  obtain ⟨c, hc⟩ := hdvd
  -- `c` is `0` or `-1`
  have hc_lo : -1 ≤ c := by
    by_contra hlt
    have : c ≤ -2 := by omega
    have : (q : ℤ) * c ≤ (q : ℤ) * (-2) := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hc_hi : c ≤ 0 := by
    by_contra hlt
    have : 1 ≤ c := by omega
    have : (q : ℤ) * 1 ≤ (q : ℤ) * c := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  rcases (show c = 0 ∨ c = -1 by omega) with h0 | h1
  · rw [h0] at hc; linarith
  exfalso
  rw [h1] at hc
  -- wrap: `zc = za + w h - q`; put `r = q - zb` and `v = zc + 1`
  have hr1 : 1 ≤ (q : ℤ) - zb := by omega
  have hv1 : 1 ≤ zc + 1 := by omega
  have hrv : ((q : ℤ) - zb) + (zc + 1) = ((w : ℤ) - s) * h + 1 := by
    rw [hb]; linarith
  have hpos : 1 ≤ ((w : ℤ) - s) * h := by linarith
  have hws : (1 : ℤ) ≤ w - s := by
    by_contra hlt
    have : ((w : ℤ) - s) * h ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hh; omega
    linarith
  have hwsH : (w : ℤ) - s ≤ H := by linarith
  rcases le_total (zc + 1) ((q : ℤ) - zb) with hvr | hrv'
  · -- ratio `(q - za) / (q - zb) = 1 + s h / r`
    have hq_eq : (q : ℤ) - za = ((q : ℤ) - zb) + s * h := by rw [hb]; ring
    obtain ⟨hxy, hyx⟩ := ratio_bounds hHz hws hwsH hh hsz hsHz
      (x := (q : ℤ) - zb) (by linarith) (by linarith)
    apply flog_mod_ne_int hH hr1 (y := (q : ℤ) - za) _ _ hA.symm
    · rw [hq_eq]; exact hxy
    · rw [hq_eq]; exact hyx
  · -- ratio `(ze + 1) / (zc + 1) = 1 + t h / v`
    have he_eq : ze + 1 = (zc + 1) + t * h := by rw [he]; ring
    obtain ⟨hxy, hyx⟩ := ratio_bounds hHz hws hwsH hh htz htHz
      (x := zc + 1) (by linarith) (by linarith)
    apply flog_mod_ne_int hH hv1 (y := ze + 1) _ _ hC
    · rw [he_eq]; exact hxy
    · rw [he_eq]; exact hyx

/-- Residues modulo `q` of a progression differ from the terms by multiples of `q`. -/
lemma emod_eq_sub (q : ℕ) (X : ℤ) : X % (q : ℤ) = X - q * (X / q) := Int.emod_def X q

/-- A gap of at most `H` is a unit modulo `q` when `q` is coprime to `H!`. -/
lemma isCoprime_gap {H q : ℕ} (hcop : Nat.Coprime q (Nat.factorial H)) {g : ℕ} (hg : 1 ≤ g)
    (hgH : g ≤ H) : IsCoprime (g : ℤ) (q : ℤ) := by
  rw [Nat.isCoprime_iff_coprime]
  exact Nat.Coprime.coprime_dvd_left (Nat.dvd_factorial (by omega) hgH) hcop.symm

/-- Units digits on an equal-color triple are affine. -/
lemma units_affine_triple (hq : 0 < q) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcH : c ≤ H)
    (U D : ℤ)
    (h1 : dcolor H q ((U + a * D) % q) = dcolor H q ((U + b * D) % q))
    (h2 : dcolor H q ((U + b * D) % q) = dcolor H q ((U + c * D) % q)) :
    ∃ z₀ h : ℤ, ∀ j ∈ ({a, b, c} : Finset ℕ), (U + j * D) % q = z₀ + j * h := by
  obtain ⟨za, hza⟩ : ∃ z, z = (U + a * D) % q := ⟨_, rfl⟩
  obtain ⟨zb, hzb⟩ : ∃ z, z = (U + b * D) % q := ⟨_, rfl⟩
  obtain ⟨zc, hzc⟩ : ∃ z, z = (U + c * D) % q := ⟨_, rfl⟩
  rw [← hza, ← hzb] at h1
  rw [← hzb, ← hzc] at h2
  simp only [dcolor, Prod.mk.injEq] at h1 h2
  obtain ⟨r1, b1, -, -⟩ := h1
  obtain ⟨r2, b2, -, -⟩ := h2
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have cab := bin_close hq b1
  have cac := bin_close hq (b1.trans b2)
  have hBA : (b : ℤ) - a ≤ H := by omega
  have hCA : (c : ℤ) - a ≤ H := by omega
  -- the exact relation
  have hE : (q : ℤ) ∣ ((b : ℤ) - a) * (zc - za) - ((c : ℤ) - a) * (zb - za) := by
    rw [hza, hzb, hzc, emod_eq_sub, emod_eq_sub, emod_eq_sub]
    exact ⟨((c : ℤ) - a) * ((U + b * D) / q - (U + a * D) / q)
        - ((b : ℤ) - a) * ((U + c * D) / q - (U + a * D) / q), by ring⟩
  have hEabs : |((b : ℤ) - a) * (zc - za) - ((c : ℤ) - a) * (zb - za)| < q := by
    have e1 : |((b : ℤ) - a) * (zc - za)| ≤ H * |zc - za| := by
      rw [abs_mul, abs_of_pos (by omega)]
      exact mul_le_mul_of_nonneg_right hBA (abs_nonneg _)
    have e2 : |((c : ℤ) - a) * (zb - za)| ≤ H * |zb - za| := by
      rw [abs_mul, abs_of_pos (by omega)]
      exact mul_le_mul_of_nonneg_right hCA (abs_nonneg _)
    have e3 : |zc - za| = |za - zc| := abs_sub_comm _ _
    have e4 : |zb - za| = |za - zb| := abs_sub_comm _ _
    calc _ ≤ |((b : ℤ) - a) * (zc - za)| + |((c : ℤ) - a) * (zb - za)| := abs_sub _ _
      _ < q := by rw [e3] at e1; rw [e4] at e2; nlinarith [abs_nonneg (za - zc), abs_nonneg (za - zb)]
  have hE0 := eq_zero_of_dvd_of_abs_lt hE hEabs
  -- the slope
  have hdiv : ((b - a : ℕ) : ℤ) ∣ za - zb := gap_dvd_of_mod_eq (by omega) (by omega) r1
  rw [Nat.cast_sub hab.le] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨za - a * (-k), -k, ?_⟩
  have hzb' : zb = za + ((b : ℤ) - a) * (-k) := by linarith
  have hzc' : zc = za + ((c : ℤ) - a) * (-k) := by
    rw [hzb'] at hE0
    have hne : ((b : ℤ) - a) ≠ 0 := by omega
    have : ((b : ℤ) - a) * (zc - za - ((c : ℤ) - a) * (-k)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · linarith
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · rw [← hza]; ring
  · rw [← hzb, hzb']; ring
  · rw [← hzc, hzc']; ring

/-- Units digits on two disjoint equal-color pairs are affine. -/
lemma units_affine_pairs (hH : 1 ≤ H) (hq : 0 < q) (hcop : Nat.Coprime q (Nat.factorial H))
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a < c) (hbc : b ≠ c) (hbe : b ≠ e)
    (hbH : b ≤ H) (heH : e ≤ H) (U D : ℤ)
    (h1 : dcolor H q ((U + a * D) % q) = dcolor H q ((U + b * D) % q))
    (h2 : dcolor H q ((U + c * D) % q) = dcolor H q ((U + e * D) % q)) :
    ∃ z₀ h : ℤ, ∀ j ∈ ({a, b, c, e} : Finset ℕ), (U + j * D) % q = z₀ + j * h := by
  obtain ⟨za, hza⟩ : ∃ z, z = (U + a * D) % q := ⟨_, rfl⟩
  obtain ⟨zb, hzb⟩ : ∃ z, z = (U + b * D) % q := ⟨_, rfl⟩
  obtain ⟨zc, hzc⟩ : ∃ z, z = (U + c * D) % q := ⟨_, rfl⟩
  obtain ⟨ze, hze⟩ : ∃ z, z = (U + e * D) % q := ⟨_, rfl⟩
  rw [← hza, ← hzb] at h1
  rw [← hzc, ← hze] at h2
  simp only [dcolor, Prod.mk.injEq] at h1 h2
  obtain ⟨r1, b1, l1, m1⟩ := h1
  obtain ⟨-, b2, l2, m2⟩ := h2
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have cab := bin_close hq b1
  have cce := bin_close hq b2
  have ha0 : 0 ≤ za := by rw [hza]; exact Int.emod_nonneg _ (by omega)
  have haq : za < q := by rw [hza]; exact Int.emod_lt_of_pos _ hqz
  have hb0 : 0 ≤ zb := by rw [hzb]; exact Int.emod_nonneg _ (by omega)
  have hbq : zb < q := by rw [hzb]; exact Int.emod_lt_of_pos _ hqz
  have hc0 : 0 ≤ zc := by rw [hzc]; exact Int.emod_nonneg _ (by omega)
  have hcq : zc < q := by rw [hzc]; exact Int.emod_lt_of_pos _ hqz
  have he0 : 0 ≤ ze := by rw [hze]; exact Int.emod_nonneg _ (by omega)
  have heq : ze < q := by rw [hze]; exact Int.emod_lt_of_pos _ hqz
  -- gaps
  obtain ⟨s, hs⟩ : ∃ n : ℕ, n = b - a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ n : ℕ, n = e - c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ n : ℕ, n = c - a := ⟨_, rfl⟩
  have hsz : (s : ℤ) = (b : ℤ) - a := by rw [hs, Nat.cast_sub hab.le]
  have htz : (t : ℤ) = (e : ℤ) - c := by rw [ht, Nat.cast_sub hce.le]
  have hwz : (w : ℤ) = (c : ℤ) - a := by rw [hw, Nat.cast_sub hac.le]
  have hsH : s ≤ H := by omega
  have htH : t ≤ H := by omega
  have hwH : w ≤ H := by omega
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  -- the slope
  have hdiv : (s : ℤ) ∣ zb - za := gap_dvd_of_mod_eq hs1 hsH r1.symm
  obtain ⟨h, hh⟩ := hdiv
  have hb_eq : zb = za + s * h := by linear_combination hh
  -- second pair has the same slope
  have hE : (q : ℤ) ∣ (t : ℤ) * (zb - za) - (s : ℤ) * (ze - zc) := by
    rw [hsz, htz, hza, hzb, hzc, hze, emod_eq_sub, emod_eq_sub, emod_eq_sub, emod_eq_sub]
    exact ⟨((b : ℤ) - a) * ((U + e * D) / q - (U + c * D) / q)
        - ((e : ℤ) - c) * ((U + b * D) / q - (U + a * D) / q), by ring⟩
  have hEabs : |(t : ℤ) * (zb - za) - (s : ℤ) * (ze - zc)| < q := by
    have hsHz : (s : ℤ) ≤ H := by exact_mod_cast hsH
    have htHz : (t : ℤ) ≤ H := by exact_mod_cast htH
    have e1 : |(t : ℤ) * (zb - za)| ≤ H * |zb - za| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right htHz (abs_nonneg _)
    have e2 : |(s : ℤ) * (ze - zc)| ≤ H * |ze - zc| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hsHz (abs_nonneg _)
    have e3 : |zb - za| = |za - zb| := abs_sub_comm _ _
    have e4 : |ze - zc| = |zc - ze| := abs_sub_comm _ _
    calc _ ≤ |(t : ℤ) * (zb - za)| + |(s : ℤ) * (ze - zc)| := abs_sub _ _
      _ < q := by rw [e3] at e1; rw [e4] at e2; nlinarith [abs_nonneg (za - zb), abs_nonneg (zc - ze)]
  have hE0 := eq_zero_of_dvd_of_abs_lt hE hEabs
  have he_eq : ze = zc + t * h := by
    rw [hb_eq] at hE0
    have hne : (s : ℤ) ≠ 0 := by omega
    have : (s : ℤ) * (ze - zc - t * h) = 0 := by linear_combination -hE0
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · linear_combination h'
  -- the offset between the pairs, modulo `q`
  have hF : (q : ℤ) ∣ (s : ℤ) * (zc - za - w * h) := by
    have : (s : ℤ) * (zc - za - w * h) = (s : ℤ) * (zc - za) - (w : ℤ) * (zb - za) := by
      rw [hb_eq]; ring
    rw [this, hsz, hwz, hza, hzb, hzc, emod_eq_sub, emod_eq_sub, emod_eq_sub]
    exact ⟨((c : ℤ) - a) * ((U + b * D) / q - (U + a * D) / q)
        - ((b : ℤ) - a) * ((U + c * D) / q - (U + a * D) / q), by ring⟩
  have hF' : (q : ℤ) ∣ zc - za - w * h :=
    (isCoprime_gap hcop hs1 hsH).symm.dvd_of_dvd_mul_left hF
  -- no wrap
  have hbin : 4 * (H : ℤ) * |(s : ℤ) * h| < q := by
    have : (s : ℤ) * h = zb - za := by linear_combination -hh
    rw [this, abs_sub_comm]; exact cab
  have hc_eq : zc = za + w * h := by
    rcases le_total 0 h with hh0 | hh0
    · exact no_wrap_core hH hq hs1 hsH ht1 htH hwH ha0 haq hbq hc0 hcq hh0 hb_eq he_eq hF'
        (by rwa [abs_of_nonneg (mul_nonneg (by positivity) hh0)] at hbin) m1 l2
    · -- reflect the digits
      have := no_wrap_core (za := q - 1 - za) (zb := q - 1 - zb) (zc := q - 1 - zc)
        (ze := q - 1 - ze) (h := -h) hH hq hs1 hsH ht1 htH hwH (by omega) (by omega) (by omega)
        (by omega) (by omega) (by linarith) (by rw [hb_eq]; ring) (by rw [he_eq]; ring)
        (by
          have : (q : ℤ) - 1 - zc - (q - 1 - za) - w * -h = -(zc - za - w * h) := by ring
          rw [this]; exact (dvd_neg).mpr hF')
        (by
          have : (s : ℤ) * -h = -((s : ℤ) * h) := by ring
          rw [this]
          have : |(s : ℤ) * h| = -((s : ℤ) * h) := by
            apply abs_of_nonpos; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh0
          rw [← this]; exact hbin)
        (by
          have e1 : (q : ℤ) - (q - 1 - za) = za + 1 := by ring
          have e2 : (q : ℤ) - (q - 1 - zb) = zb + 1 := by ring
          rw [e1, e2]; exact l1)
        (by
          have e1 : (q : ℤ) - 1 - zc + 1 = q - zc := by ring
          have e2 : (q : ℤ) - 1 - ze + 1 = q - ze := by ring
          rw [e1, e2]; exact m2)
      linear_combination -this
  refine ⟨za - a * h, h, ?_⟩
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · rw [← hza]; ring
  · rw [← hzb, hb_eq, hsz]; ring
  · rw [← hzc, hc_eq, hwz]; ring
  · rw [← hze, he_eq, hc_eq, hwz, htz]; ring

end Units

/-! ## All digit places -/

/-- If a pattern on the units digits forces them to be affine, and the pattern holds at
every place, then all digits are affine. The pattern may only look at the positions in
`S`, two of which differ by a unit modulo `q`. -/
theorem digits_affine_of_units {q : ℕ} (hq : 0 < q) (S : Finset ℕ) {j₁ j₂ : ℕ}
    (h₁ : j₁ ∈ S) (h₂ : j₂ ∈ S) (hcop : IsCoprime ((j₂ : ℤ) - j₁) (q : ℤ))
    (Pat : (ℕ → ℤ) → Prop) (hPat : ∀ f g : ℕ → ℤ, (∀ j ∈ S, f j = g j) → Pat f → Pat g)
    (unit : ∀ U D : ℤ, Pat (fun j => (U + j * D) % q) →
      ∃ z₀ h : ℤ, ∀ j ∈ S, (U + j * D) % q = z₀ + j * h) :
    ∀ (p : ℕ) (U D : ℤ), (∀ p' ≤ p, Pat (fun j => digit q p' (U + j * D))) →
      ∃ u v : ℤ, ∀ j ∈ S, digit q p (U + j * D) = u + j * v := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  intro p
  induction p with
  | zero =>
    intro U D hpat
    have := hpat 0 le_rfl
    simp only [digit_zero] at this ⊢
    exact unit U D this
  | succ p ih =>
    intro U D hpat
    have h0 := hpat 0 (Nat.zero_le _)
    simp only [digit_zero] at h0
    obtain ⟨z₀, h, hz⟩ := unit U D h0
    -- the quotients form a progression on `S`
    have hY : ∀ j ∈ S, (U - z₀) + j * (D - h) = q * ((U + j * D) / q) := by
      intro j hj
      have := hz j hj
      rw [emod_eq_sub] at this
      linear_combination this
    have hdvd : (q : ℤ) ∣ ((j₂ : ℤ) - j₁) * (D - h) :=
      ⟨(U + j₂ * D) / q - (U + j₁ * D) / q, by
        linear_combination (hY j₂ h₂) - (hY j₁ h₁)⟩
    obtain ⟨D', hD'⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
    set U' := (U + j₁ * D) / q - j₁ * D' with hU'
    have hq' : ∀ j ∈ S, (U + j * D) / q = U' + j * D' := by
      intro j hj
      have e1 := hY j hj
      have e2 := hY j₁ h₁
      rw [hD'] at e1 e2
      have : (q : ℤ) * ((U + j * D) / q - (U' + j * D')) = 0 := by
        rw [hU']; linear_combination -e1 + e2
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hqz
      · linear_combination h'
    obtain ⟨u, v, huv⟩ := ih U' D' (by
      intro p' hp'
      refine hPat _ _ ?_ (hpat (p' + 1) (by omega))
      intro j hj
      simp only [digit_succ, hq' j hj])
    refine ⟨u, v, fun j hj => ?_⟩
    rw [digit_succ, hq' j hj]
    exact huv j hj

/-- All digits are affine on an equal-color triple. -/
theorem digits_affine_triple {H q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q (Nat.factorial H))
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcH : c ≤ H) (U D : ℤ) (p : ℕ)
    (hcol : ∀ p' ≤ p, dcolor H q (digit q p' (U + a * D)) = dcolor H q (digit q p' (U + b * D)) ∧
      dcolor H q (digit q p' (U + b * D)) = dcolor H q (digit q p' (U + c * D))) :
    ∃ u v : ℤ, ∀ j ∈ ({a, b, c} : Finset ℕ), digit q p (U + j * D) = u + j * v := by
  refine digits_affine_of_units hq {a, b, c} (j₁ := a) (j₂ := b) (by simp) (by simp) ?_
    (fun f => dcolor H q (f a) = dcolor H q (f b) ∧ dcolor H q (f b) = dcolor H q (f c)) ?_ ?_
    p U D hcol
  · have := isCoprime_gap (g := b - a) hcop (by omega) (by omega)
    rwa [Nat.cast_sub hab.le] at this
  · intro f g hfg hf
    rw [← hfg a (by simp), ← hfg b (by simp), ← hfg c (by simp)]
    exact hf
  · intro U D hpat
    exact units_affine_triple hq hab hbc hcH U D hpat.1 hpat.2

/-- All digits are affine on two disjoint equal-color pairs `(a, b)` and `(c, e)` with
`a < c`. -/
theorem digits_affine_pairs {H q : ℕ} (hH : 1 ≤ H) (hq : 0 < q)
    (hcop : Nat.Coprime q (Nat.factorial H))
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a < c) (hbc : b ≠ c) (hbe : b ≠ e)
    (hbH : b ≤ H) (heH : e ≤ H) (U D : ℤ) (p : ℕ)
    (hcol : ∀ p' ≤ p, dcolor H q (digit q p' (U + a * D)) = dcolor H q (digit q p' (U + b * D)) ∧
      dcolor H q (digit q p' (U + c * D)) = dcolor H q (digit q p' (U + e * D))) :
    ∃ u v : ℤ, ∀ j ∈ ({a, b, c, e} : Finset ℕ), digit q p (U + j * D) = u + j * v := by
  refine digits_affine_of_units hq {a, b, c, e} (j₁ := a) (j₂ := b) (by simp) (by simp) ?_
    (fun f => dcolor H q (f a) = dcolor H q (f b) ∧ dcolor H q (f c) = dcolor H q (f e)) ?_ ?_
    p U D hcol
  · have := isCoprime_gap (g := b - a) hcop (by omega) (by omega)
    rwa [Nat.cast_sub hab.le] at this
  · intro f g hfg hf
    rw [← hfg a (by simp), ← hfg b (by simp), ← hfg c (by simp), ← hfg e (by simp)]
    exact hf
  · intro U D hpat
    exact units_affine_pairs hH hq hcop hab hce hac hbc hbe hbH heH U D hpat.1 hpat.2

end RuzsaUniform.Coloring

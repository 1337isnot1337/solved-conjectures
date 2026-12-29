import Conjectures.EffectiveSelfSimilarNormality.Spread
import Conjectures.EffectiveSelfSimilarNormality.Asymp

/-!
# A level at which two phases differ

Two geometric progressions with quotient `B ^ a` whose ratio is the radical `B ^ (a / m)` cannot both
stay close to integers for long, because the `m`-th power of the radical is an integer.
-/

open Filter Topology

namespace EffectiveSelfSimilarNormality

/-- `B` is not a perfect power. -/
def NotPower (B : ℕ) : Prop := ∀ c k : ℕ, 2 ≤ k → B ≠ c ^ k

lemma NotPower.pow_ne {B : ℕ} (hB : NotPower B) {a m : ℕ} (hm : 2 ≤ m) (ham : Nat.Coprime a m)
    {u v : ℕ} (hu : u ≠ 0) : v ^ m ≠ B ^ a * u ^ m := by
  intro h
  have h1 : u ^ m ∣ v ^ m := ⟨B ^ a, by rw [h, mul_comm]⟩
  obtain ⟨w, rfl⟩ := (Nat.pow_dvd_pow_iff (by omega)).1 h1
  rw [mul_pow, mul_comm] at h
  have h2 : w ^ m = B ^ a := Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hu) m) h
  obtain ⟨c, hc, -⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow ham h2.symm
  exact hB c m hm hc

/-- Nearest integers along a geometric progression that stays close to integers. -/
lemma progression_close {b Y : ℝ} {n L : ℕ} (hn : 1 ≤ n) (hb : b = n)
    (h : ∀ t ≤ L, nrm (Y * b ^ t) < 1 / (3 * b)) :
    |Y - round Y| ≤ (b ^ L)⁻¹ := by
  have hb1 : 1 ≤ b := by rw [hb]; exact_mod_cast hn
  have hb0 : 0 < b := by linarith
  have h13 : 1 / (3 * b) ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have key : ∀ t ≤ L, round (Y * b ^ t) = round Y * (n : ℤ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have h1 := h t (by omega)
      have h2 := h (t + 1) ht
      have h3 := ih (by omega)
      rw [pow_succ (n : ℤ), ← mul_assoc, ← h3]
      have h4 : |((round (Y * b ^ (t + 1)) - round (Y * b ^ t) * (n : ℤ) : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [← hb]
        have e : (round (Y * b ^ (t + 1)) : ℝ) - round (Y * b ^ t) * b
            = -(Y * b ^ (t + 1) - round (Y * b ^ (t + 1))) + b * (Y * b ^ t - round (Y * b ^ t)) := by
          rw [pow_succ]; ring
        rw [e]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_neg, abs_mul, abs_of_pos hb0]
        have h5 : b * |Y * b ^ t - round (Y * b ^ t)| < b * (1 / (3 * b)) := by
          gcongr; exact h1
        have h6 : b * (1 / (3 * b)) = 1 / 3 := by field_simp
        have h7 : |Y * b ^ (t + 1) - round (Y * b ^ (t + 1))| < 1 / (3 * b) := h2
        linarith
      have h5 : |round (Y * b ^ (t + 1)) - round (Y * b ^ t) * (n : ℤ)| < 1 := by exact_mod_cast h4
      have := Int.abs_lt_one_iff.1 h5
      linarith
  have h1 := h L le_rfl
  unfold nrm at h1
  rw [key L le_rfl] at h1
  have e : Y * b ^ L - ((round Y * (n : ℤ) ^ L : ℤ) : ℝ) = (Y - round Y) * b ^ L := by
    push_cast; rw [← hb]; ring
  rw [e, abs_mul, abs_of_pos (pow_pos hb0 L)] at h1
  rw [← one_div, le_div_iff₀ (pow_pos hb0 L)]
  linarith

/-- Two progressions whose ratio is a radical cannot both stay close to integers. -/
lemma radical_apart {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) {a m : ℕ} (hm : 2 ≤ m)
    (ham : Nat.Coprime a m) {θ Y : ℝ} (hθ1 : 1 ≤ θ) (hθ : θ ^ m = (B : ℝ) ^ a) (hY : 2 ≤ Y) {L : ℕ}
    (hL : (1 + θ) * m * (θ * (Y + 1) + 1) ^ (m - 1) < ((B : ℝ) ^ a) ^ L) :
    ∃ t ≤ L, 1 / (3 * (B : ℝ) ^ a) ≤ nrm (Y * ((B : ℝ) ^ a) ^ t) ∨
      1 / (3 * (B : ℝ) ^ a) ≤ nrm (θ * Y * ((B : ℝ) ^ a) ^ t) := by
  by_contra hcon
  push Not at hcon
  have hn : 1 ≤ B ^ a := Nat.one_le_pow _ _ (by omega)
  have hbn : (B : ℝ) ^ a = ((B ^ a : ℕ) : ℝ) := by push_cast; rfl
  have h1 := progression_close hn hbn fun t ht => (hcon t ht).1
  have h2 := progression_close hn hbn fun t ht => (hcon t ht).2
  set b := (B : ℝ) ^ a
  have hb1 : 1 ≤ b := by rw [hbn]; exact_mod_cast hn
  have hbL : 1 ≤ b ^ L := one_le_pow₀ hb1
  have hbL0 : 0 < b ^ L := by linarith
  have hinv : (b ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbL
  have hθY : 2 ≤ θ * Y := by nlinarith
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  have hu : 0 < round Y := by
    have : (0 : ℝ) < round Y := by linarith
    exact_mod_cast this
  have hv : 0 < round (θ * Y) := by
    have : (0 : ℝ) < round (θ * Y) := by linarith
    exact_mod_cast this
  obtain ⟨u, hu'⟩ := Int.eq_ofNat_of_zero_le hu.le
  obtain ⟨v, hv'⟩ := Int.eq_ofNat_of_zero_le hv.le
  rw [hu'] at h1 h1a h1b
  rw [hv'] at h2 h2a h2b
  push_cast at h1 h1a h1b h2 h2a h2b
  have hu0 : u ≠ 0 := by rintro rfl; simp [hu'] at hu
  have hne : (v : ℤ) ^ m - (B : ℤ) ^ a * (u : ℤ) ^ m ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hB.pow_ne hm ham hu0
  have h3 : (1 : ℝ) ≤ |(v : ℝ) ^ m - (θ * u) ^ m| := by
    have h := Int.one_le_abs hne
    rw [mul_pow, hθ, show b * (u : ℝ) ^ m = (B : ℝ) ^ a * (u : ℝ) ^ m from rfl]
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(v : ℤ) ^ m - (B : ℤ) ^ a * (u : ℤ) ^ m| : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'; exact h'
  have h4 := abs_pow_sub_pow_le (v : ℝ) (θ * u) m
  have h5 : |(v : ℝ) - θ * u| ≤ (1 + θ) * (b ^ L)⁻¹ := by
    have e : (v : ℝ) - θ * u = -(θ * Y - v) + θ * (Y - u) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < θ), add_mul, one_mul]
    gcongr
  have h6 : max |(v : ℝ)| |θ * u| ≤ θ * (Y + 1) + 1 := by
    refine max_le ?_ ?_
    · rw [abs_of_nonneg (Nat.cast_nonneg v)]; nlinarith
    · rw [abs_of_nonneg (by positivity)]
      have : θ * u ≤ θ * (Y + 1) := by gcongr; linarith
      linarith
  have h7 : |(v : ℝ) ^ m - (θ * u) ^ m|
      ≤ (1 + θ) * (b ^ L)⁻¹ * m * (θ * (Y + 1) + 1) ^ (m - 1) := by
    refine h4.trans ?_
    gcongr
  have h8 : (1 + θ) * (b ^ L)⁻¹ * m * (θ * (Y + 1) + 1) ^ (m - 1) < 1 := by
    rw [show (1 + θ) * (b ^ L)⁻¹ * m * (θ * (Y + 1) + 1) ^ (m - 1)
      = ((1 + θ) * m * (θ * (Y + 1) + 1) ^ (m - 1)) / b ^ L by ring, div_lt_one hbL0]
    exact hL
  linarith

/-- **A good level.** In every band of heights `[R, 10 q R]` below the top some level has a phase away
from the integers. -/
lemma exists_good_level {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) {a m q : ℕ} (hm : 2 ≤ m)
    (ha : 1 ≤ a) (hmq : m ≤ q) (ham : Nat.Coprime a m) {A V R : ℝ} (hA : (a : ℝ) / m ≤ A)
    (hA1 : 1 ≤ A) (hV : 0 < V) (hR : A + 2 ≤ R) (hVR : 10 * q * R ≤ Real.logb B V) :
    ∃ j : ℕ, R ≤ Real.logb B V - j * ((a : ℝ) / m) ∧
      Real.logb B V - j * ((a : ℝ) / m) ≤ 10 * q * R ∧
      1 / (3 * (B : ℝ) ^ a) ≤ nrm (V / ((B : ℝ) ^ ((a : ℝ) / m)) ^ j) := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hB1 : (1 : ℝ) < B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hqm : (m : ℝ) ≤ q := by exact_mod_cast hmq
  have hq1 : (2 : ℝ) ≤ q := by linarith
  set s := (a : ℝ) / m with hs
  have hs0 : 0 < s := by positivity
  set θ := (B : ℝ) ^ s with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hB0 _
  have hθ1 : 1 ≤ θ := Real.one_le_rpow hB1.le hs0.le
  have hθm : θ ^ m = (B : ℝ) ^ a := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, hs, div_mul_cancel₀ _ hm0.ne',
      Real.rpow_natCast]
  have hθj : ∀ j : ℕ, θ ^ j = (B : ℝ) ^ (j * s) := fun j => by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, mul_comm]
  set v := Real.logb B V with hv
  have hVv : V = (B : ℝ) ^ v := (Real.rpow_logb hB0 hB1.ne' hV).symm
  have hR3 : 3 ≤ R := by linarith
  have hqR : 2 * R ≤ q * R := by gcongr
  -- the first level at or above `R`
  set j₀ := ⌊(v - R) / s⌋₊ with hj₀
  have hj1 : j₀ * s ≤ v - R := by
    rw [← le_div_iff₀ hs0]; exact Nat.floor_le (div_nonneg (by nlinarith) hs0.le)
  have hj2 : v - R < (j₀ + 1) * s := by
    rw [← div_lt_iff₀ hs0]; exact Nat.lt_floor_add_one _
  set Y := V / θ ^ j₀ with hY
  have hYe : Y = (B : ℝ) ^ (v - j₀ * s) := by
    rw [hY, hθj, hVv, Real.rpow_sub hB0]
  have hY1 : (B : ℝ) ^ R ≤ Y := by
    rw [hYe]; exact Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith)
  have hY2 : Y ≤ (B : ℝ) ^ (R + A) := by
    rw [hYe]; exact Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith)
  have hYtwo : 2 ≤ Y := by
    refine le_trans ?_ hY1
    calc (2 : ℝ) ≤ B := hBr
      _ = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith)
  set L := ⌈4 * q * R / a⌉₊ with hL
  have ha0 : (0 : ℝ) < a := by linarith
  have hL1 : 4 * q * R ≤ a * L := by
    have := Nat.le_ceil (4 * q * R / a); rw [div_le_iff₀ ha0] at this; linarith
  have hL2 : a * (L : ℝ) ≤ 4 * q * R + a := by
    have h1 : (L : ℝ) < 4 * q * R / a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : a * (L : ℝ) ≤ a * (4 * q * R / a + 1) := by gcongr
    rwa [mul_add, mul_div_cancel₀ _ ha0.ne', mul_one] at h2
  have haq : (a : ℝ) ≤ A * q := by
    rw [hs, div_le_iff₀ hm0] at hA
    exact hA.trans (by gcongr)
  have hsm : s * m = a := by rw [hs]; field_simp
  have hAq : A * q ≤ q * R := by rw [mul_comm]; gcongr; linarith
  -- the size condition
  have hsize : (1 + θ) * m * (θ * (Y + 1) + 1) ^ (m - 1) < ((B : ℝ) ^ a) ^ L := by
    have p1 : ∀ x : ℝ, 0 < (B : ℝ) ^ x := fun x => Real.rpow_pos_of_pos hB0 x
    have pone : ∀ x : ℝ, 0 ≤ x → 1 ≤ (B : ℝ) ^ x := fun x hx => Real.one_le_rpow hB1.le hx
    have pdbl : ∀ x : ℝ, 2 * (B : ℝ) ^ x ≤ (B : ℝ) ^ (x + 1) := fun x => by
      rw [Real.rpow_add hB0, Real.rpow_one, mul_comm]; gcongr
    have e1 : θ ≤ (B : ℝ) ^ A := Real.rpow_le_rpow_of_exponent_le hB1.le hA
    have e2 : 1 + θ ≤ (B : ℝ) ^ (A + 1) := by
      refine le_trans ?_ (pdbl A); linarith [pone A (by linarith)]
    have e3 : Y + 1 ≤ (B : ℝ) ^ (R + A + 1) := by
      refine le_trans ?_ (pdbl (R + A)); linarith [pone (R + A) (by linarith)]
    have e4 : θ * (Y + 1) + 1 ≤ (B : ℝ) ^ (R + 2 * A + 2) := by
      have e5 : θ * (Y + 1) ≤ (B : ℝ) ^ (R + 2 * A + 1) := by
        calc _ ≤ (B : ℝ) ^ A * (B : ℝ) ^ (R + A + 1) := by gcongr
          _ = _ := by rw [← Real.rpow_add hB0]; congr 1; ring
      have := pdbl (R + 2 * A + 1)
      rw [show R + 2 * A + 1 + 1 = R + 2 * A + 2 by ring] at this
      linarith [pone (R + 2 * A + 1) (by linarith)]
    have e6 : (m : ℝ) ≤ (B : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      calc (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
        _ ≤ _ := by gcongr
    calc _ ≤ (B : ℝ) ^ (A + 1) * (B : ℝ) ^ (m : ℝ) * ((B : ℝ) ^ (R + 2 * A + 2)) ^ (m - 1) := by
          have : 0 ≤ θ * (Y + 1) + 1 := by positivity
          gcongr
      _ = (B : ℝ) ^ (A + 1 + m + (R + 2 * A + 2) * (m - 1)) := by
          rw [← Real.rpow_natCast ((B : ℝ) ^ (R + 2 * A + 2)), ← Real.rpow_mul hB0.le,
            Nat.cast_sub (by omega), ← Real.rpow_add hB0, ← Real.rpow_add hB0]
          push_cast; rfl
      _ < (B : ℝ) ^ (4 * q * R) := by
          refine Real.rpow_lt_rpow_of_exponent_lt hB1 ?_
          have f1 : (R + 2 * A + 2) * (m - 1) ≤ (R + 2 * A + 2) * (q - 1) := by gcongr
          have f2 : 0 ≤ (R - (A + 2)) * q := mul_nonneg (by linarith) (by linarith)
          linarith
      _ ≤ (B : ℝ) ^ ((a : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le hB1.le hL1
      _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  -- all the levels are nonnegative
  have hidx : m * L + 1 ≤ j₀ := by
    have h1 : ((m * L + 1 : ℕ) : ℝ) * s < (j₀ + 1) * s := by
      refine lt_of_le_of_lt ?_ hj2
      push_cast
      have : ((m : ℝ) * L + 1) * s = a * L + s := by rw [← hsm]; ring
      rw [this]
      linarith
    have h2 : ((m * L + 1 : ℕ) : ℝ) < j₀ + 1 := lt_of_mul_lt_mul_right h1 hs0.le
    have h3 : m * L + 1 < j₀ + 1 := by exact_mod_cast h2
    omega
  have hband : ∀ i : ℕ, i ≤ m * L + 1 → R ≤ v - ((j₀ - i : ℕ) : ℝ) * s ∧
      v - ((j₀ - i : ℕ) : ℝ) * s ≤ 10 * q * R := by
    intro i hi
    rw [Nat.cast_sub (by omega), sub_mul]
    have h1 : (0 : ℝ) ≤ i * s := by positivity
    have h2 : (i : ℝ) * s ≤ a * L + s := by
      calc (i : ℝ) * s ≤ ((m * L + 1 : ℕ) : ℝ) * s := by gcongr
        _ = _ := by rw [← hsm]; push_cast; ring
    refine ⟨by linarith, ?_⟩
    linarith
  have hmove : ∀ i ≤ j₀, V / θ ^ (j₀ - i) = Y * θ ^ i := by
    intro i hi
    rw [hY, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
    congr 2; omega
  obtain ⟨t, ht, h | h⟩ := radical_apart hB2 hB hm ham hθ1 hθm hYtwo hsize
  · have hi : m * t ≤ m * L + 1 := (Nat.mul_le_mul_left m ht).trans (Nat.le_succ _)
    refine ⟨j₀ - m * t, (hband _ hi).1, (hband _ hi).2, ?_⟩
    rw [hmove _ (hi.trans hidx), pow_mul, hθm]; exact h
  · have hi : m * t + 1 ≤ m * L + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left m ht)
    refine ⟨j₀ - (m * t + 1), (hband _ hi).1, (hband _ hi).2, ?_⟩
    rw [hmove _ (hi.trans hidx), pow_succ, pow_mul, hθm]
    convert h using 2; ring

end EffectiveSelfSimilarNormality

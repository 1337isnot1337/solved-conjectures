import Conjectures.RuzsaUniformDensityWeights

/-! Two choices of cut at each of two scales make the lifted digits affine. -/

noncomputable section
namespace Conjectures.Ruzsa

def bin (B : ℕ) (x : ℝ) : Fin (B+1) :=
  ⟨⌊B * Int.fract x⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg _))).mpr
    push_cast
    exact (mul_le_of_le_one_right (Nat.cast_nonneg B) (Int.fract_lt_one x).le).trans_lt
      (lt_add_one _)⟩

theorem bin_close {B : ℕ} {x y : ℝ} (h : bin B x = bin B y) :
    (B : ℝ) * |Int.fract x - Int.fract y| < 1 := by
  have e : ⌊B * Int.fract x⌋₊ = ⌊B * Int.fract y⌋₊ := congrArg Fin.val h
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), ← abs_mul, mul_sub, abs_sub_lt_iff]
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract x)
  have hy' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract y)
  rw [e] at hx hx'
  constructor <;> linarith

/-- Binning two terms forces a small lift for the step multiplied by L.
Here q is the positive index difference and divides L. -/
theorem bin_step {H L : ℕ} {q : ℤ} {x y t : ℝ} (hq : 0 < q) (hd : q ∣ (L : ℤ))
    (he : x - y = q * t) (hb : bin (4*H*L) x = bin (4*H*L) y) :
    ∃ k : ℤ, (H : ℝ) * |L * t - k| < 1 / 4 := by
  obtain ⟨p, hp⟩ := hd
  have hp' : (L : ℝ) = q * (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 ≤ (p : ℝ) := nonneg_of_mul_nonneg_right
    (hp' ▸ Nat.cast_nonneg L : (0 : ℝ) ≤ q * (p : ℝ)) (by exact_mod_cast hq)
  have hpl : (p : ℝ) ≤ L := by
    rw [hp']
    exact le_mul_of_one_le_left hp0 (by exact_mod_cast (show 1 ≤ q by omega))
  refine ⟨p * (⌊x⌋ - ⌊y⌋), ?_⟩
  have e : L * t - ((p * (⌊x⌋ - ⌊y⌋) : ℤ) : ℝ) = p * (Int.fract x - Int.fract y) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_sub, hp']
    linarith only [congrArg (fun r : ℝ => (p : ℝ) * r) he]
  rw [e, abs_mul, abs_of_nonneg hp0]
  have h := bin_close hb
  push_cast at h
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpl
    (abs_nonneg (Int.fract x - Int.fract y))) (Nat.cast_nonneg (α := ℝ) H)
  linarith

def shift (b : Bool) : ℝ := if b then 1 / 2 else 0

private theorem middle (z : ℝ) :
    ∃ b, 1 / 4 ≤ Int.fract (z + shift b) ∧ Int.fract (z + shift b) ≤ 3 / 4 := by
  have h0 := Int.fract_nonneg z
  have h1 := Int.fract_lt_one z
  by_cases hlo : Int.fract z < 1 / 4
  · refine ⟨true, ?_⟩
    have e : Int.fract (z + shift true) = Int.fract z + 1 / 2 := by
      simp only [shift, ite_true]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, ⌊z⌋, ?_⟩
      linarith [Int.fract_add_floor z]
    rw [e]; constructor <;> linarith
  by_cases hhi : 3 / 4 < Int.fract z
  · refine ⟨true, ?_⟩
    have e : Int.fract (z + shift true) = Int.fract z - 1 / 2 := by
      simp only [shift, ite_true]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, ⌊z⌋ + 1, ?_⟩
      push_cast
      linarith [Int.fract_add_floor z]
    rw [e]; constructor <;> linarith
  exact ⟨false, by simpa [shift] using And.intro (le_of_not_gt hlo) (le_of_not_gt hhi)⟩

theorem chart {H : ℕ} {v : ℝ} (hv : (H : ℝ) * |v| < 1 / 4) (z : ℝ) :
    ∃ b, ∀ a : ℤ, 0 ≤ a → a ≤ H →
      Int.fract (z + shift b + a * v) = Int.fract (z + shift b) + a * v := by
  obtain ⟨b, h₀, h₁⟩ := middle z
  refine ⟨b, fun a ha ha' => ?_⟩
  have h : |(a : ℝ) * v| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ha') (abs_nonneg v)).trans_lt hv
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊z + shift b⌋, ?_⟩
  linarith [Int.fract_add_floor (z + shift b)]

/-- At both scales use the chart centered away from the cut. The offsets
are fixed for the entire progression and are among four recorded digits. -/
def digit (L M : ℕ) (b c : Bool) (x : ℝ) : ℤ :=
  ⌊M * Int.fract (L * x + shift b) + shift c⌋

theorem digit_bounds (L M : ℕ) (b c : Bool) (x : ℝ) :
    0 ≤ digit L M b c x ∧ digit L M b c x ≤ M := by
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Int.fract_nonneg (L * x + shift b))
  have h₁ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) M)
    (Int.fract_lt_one (L * x + shift b)).le
  have hc : 0 ≤ shift c ∧ shift c < 1 := by cases c <;> norm_num [shift]
  unfold digit
  refine ⟨Int.floor_nonneg.mpr (add_nonneg h₀ hc.1), ?_⟩
  apply Int.floor_le_iff.mpr
  push_cast
  linarith [hc.2]

theorem affine_digits {H L M : ℕ} {x t : ℝ} {k l : ℤ}
    (hk : (H : ℝ) * |L*t - k| < 1 / 4)
    (hl : (H : ℝ) * |L*(M*t) - l| < 1 / 4) :
    ∃ b c, ∀ a : ℤ, 0 ≤ a → a ≤ H →
      digit L M b c (x+a*t) = digit L M b c x + a*(l-M*k) := by
  obtain ⟨b, hb⟩ := chart hk (L*x)
  let z := M * Int.fract (L*x + shift b)
  obtain ⟨c, hc⟩ := chart hl z
  refine ⟨b, c, fun a ha ha' => ?_⟩
  have e : Int.fract (L * (x+a*t) + shift b) =
      Int.fract (L*x + shift b) + a*(L*t-k) := by
    rw [← hb a ha ha']
    exact Int.fract_eq_fract.mpr ⟨a*k, by push_cast; ring⟩
  unfold digit
  rw [e]
  have he : M * (Int.fract (L*x + shift b) + a*(L*t-k)) + shift c =
      (z + shift c + a*(L*(M*t)-l)) + ((a*(l-M*k) : ℤ) : ℝ) := by
    unfold z; push_cast; ring
  rw [he, Int.floor_add_intCast]
  have hh := hc a ha ha'
  simp only [Int.fract] at hh
  have hh' : ⌊z + shift c + a * (L * (M * t) - l)⌋ = ⌊z + shift c⌋ :=
    Int.cast_injective (α := ℝ) (by linarith)
  rw [hh']

end Conjectures.Ruzsa

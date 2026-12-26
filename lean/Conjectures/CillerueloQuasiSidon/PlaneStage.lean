import Conjectures.CillerueloQuasiSidon.PlaneProjection
import Conjectures.CillerueloQuasiSidon.WordDecoding

/-!
# Reading a sum in the active plane within one stage (planes.md, "In one stage")

Two marks with distinct principal labels `i < j` have roles `X` (label `i`) and `Y` (label `j`).
In the basis `(d_i, d_j)` of the plane over `𝔽_P` the offset of the `X`-mark has coordinates
`(A₁, B₁)` close to `(X a₁ t₁ z₁ + (0, O(w₁)/4)) / M` and the offset of the `Y`-mark has
coordinates `(A₂, B₂)` close to `(Y a₂ t₂ z₂ + (E(w₂)/4, 0)) / M`, where `X, Y` are the maps of
the coding lemma and `O, E` the masked binary fractions of the two words. The points are the
offsets plus `r₁ d_i` and `r₂ d_j` with small travel parameters `r₁, r₂`. The coordinates of the
sum are therefore `A₁ + A₂ + r₁` and `B₁ + B₂ + r₂`.

`stage_pair_decode`: if two such configurations have the same coordinates of the sum, the same
word sum and the same unordered pair of distinct tags, and their input pairs are retained in the
coding lemma, then they have the same scales, tags, words and inputs. This is the decoding in
planes.md: rounding gives the sum in the coding lemma, the residuals give the two fractions,
the word sum gives the larger scale, the coding lemma orders the scales and assigns the tags,
the fractions give the words, and the coding lemma then gives the inputs.

`stage_offset`: with the directions of `simultaneous_projection`, each mark has one offset that
meets its `X` target for all partners with larger label and its `Y` target for all partners with
smaller label. `travel_recover`: once the offsets are known, the sum determines the two travel
parameters below `P`.

The plane at a change of stage and the count of plane points are not treated here.
-/

open Finset

namespace CillerueloQuasiSidon

lemma val_add_div {P : ℕ} [NeZero P] (a b : ZMod P) :
    ∃ m : ℤ, ((a + b).val : ℝ) / P = (a.val : ℝ) / P + (b.val : ℝ) / P + m := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  refine ⟨-(((a.val + b.val) / P : ℕ) : ℤ), ?_⟩
  rw [ZMod.val_add]
  have h := Nat.div_add_mod (a.val + b.val) P
  generalize (a.val + b.val) / P = q at h ⊢
  generalize (a.val + b.val) % P = t at h ⊢
  have h' : (t : ℝ) = a.val + b.val - P * q := by
    have : ((P * q + t : ℕ) : ℝ) = (a.val + b.val : ℕ) := by rw [h]
    push_cast at this; linarith
  rw [h']; push_cast; field_simp; ring

/-- One coordinate of a sum: the scaled coordinate is the sum of the two integer targets, the
fractional targets and the travel, modulo `M`, up to `2 M ρ`. -/
lemma read_coord {P M : ℕ} [NeZero P] (hM : 0 < M) (A B : ZMod P) (r : ℕ) (hr : r < P)
    (x y : ZMod M) (f₁ f₂ ρ : ℝ)
    (hA : Near ((A.val : ℝ) / P - ((x.val : ℝ) + f₁) / M) ρ)
    (hB : Near ((B.val : ℝ) / P - ((y.val : ℝ) + f₂) / M) ρ) :
    ∃ m : ℤ, |(M : ℝ) * (((A + B + (r : ZMod P)).val : ℝ) / P) -
      ((x.val : ℝ) + y.val + (f₁ + f₂) + M * ((r : ℝ) / P)) - m * M| ≤ 2 * M * ρ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨m0, h0⟩ := val_add_div (A + B) (r : ZMod P)
  obtain ⟨m1, h1⟩ := val_add_div A B
  have hrv : ((r : ZMod P).val : ℝ) = r := by rw [ZMod.val_natCast_of_lt hr]
  obtain ⟨n1, hn1⟩ := hA
  obtain ⟨n2, hn2⟩ := hB
  refine ⟨m0 + m1 + n1 + n2, ?_⟩
  rw [h0, h1, hrv]
  have e : (M : ℝ) * ((A.val : ℝ) / P + (B.val : ℝ) / P + m1 + (r : ℝ) / P + m0) -
      ((x.val : ℝ) + y.val + (f₁ + f₂) + M * ((r : ℝ) / P)) - ((m0 + m1 + n1 + n2 : ℤ) : ℝ) * M =
      M * (((A.val : ℝ) / P - ((x.val : ℝ) + f₁) / M - n1) +
        ((B.val : ℝ) / P - ((y.val : ℝ) + f₂) / M - n2)) := by
    push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos hM']
  have := abs_add_le ((A.val : ℝ) / P - ((x.val : ℝ) + f₁) / M - n1)
    ((B.val : ℝ) / P - ((y.val : ℝ) + f₂) / M - n2)
  nlinarith

/-- Comparing two readings of the same scaled coordinate. -/
lemma compare_coord {M : ℕ} [NeZero M] (u : ℝ) (x y x' y' : ZMod M) (g g' ε : ℝ) (m m' : ℤ)
    (h : |u - ((x.val : ℝ) + y.val + g) - m * M| ≤ ε)
    (h' : |u - ((x'.val : ℝ) + y'.val + g') - m' * M| ≤ ε)
    (hg : 0 ≤ g ∧ g ≤ 3 / 8) (hg' : 0 ≤ g' ∧ g' ≤ 3 / 8) (hε : ε ≤ 1 / 8) :
    x + y = x' + y' ∧ |g - g'| ≤ 2 * ε := by
  set K : ℤ := ((x'.val : ℤ) + y'.val + m' * M) - ((x.val : ℤ) + y.val + m * M) with hK
  have hKr : (K : ℝ) = (u - ((x.val : ℝ) + y.val + g) - m * M) -
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M) + (g - g') := by
    rw [hK]; push_cast; ring
  have hKb : |(K : ℝ)| < 1 := by
    rw [hKr]
    have h1 := abs_sub (u - ((x.val : ℝ) + y.val + g) - m * M)
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M)
    have h2 := abs_add_le ((u - ((x.val : ℝ) + y.val + g) - m * M) -
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M)) (g - g')
    have h3 : |g - g'| ≤ 3 / 8 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hK0 : K = 0 := by
    have : |K| < 1 := by exact_mod_cast hKb
    rw [abs_lt] at this; omega
  constructor
  · have hc : ((((x'.val : ℤ) + y'.val + m' * M) : ℤ) : ZMod M) =
        ((((x.val : ℤ) + y.val + m * M) : ℤ) : ZMod M) := by
      rw [show ((x'.val : ℤ) + y'.val + m' * M) = ((x.val : ℤ) + y.val + m * M) by omega]
    push_cast at hc
    simp only [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val] at hc
    exact hc.symm
  · have : (K : ℝ) = 0 := by exact_mod_cast hK0
    rw [hKr] at this
    have h1 := abs_sub (u - ((x.val : ℝ) + y.val + g) - m * M)
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M)
    have e : g - g' = (u - ((x'.val : ℝ) + y'.val + g') - m' * M) -
      (u - ((x.val : ℝ) + y.val + g) - m * M) := by linarith
    rw [e]
    have := abs_sub (u - ((x'.val : ℝ) + y'.val + g') - m' * M)
      (u - ((x.val : ℝ) + y.val + g) - m * M)
    linarith

/-- Two terminated binary fractions of lengths at most `k` that are closer than `2^{-k-1}` are
equal. -/
lemma frac_eq_of_close {N N' b b' k : ℕ} (hb : b ≤ k) (hb' : b' ≤ k)
    (h : |(2 * (N : ℝ) + 1) / 2 ^ (b + 1) - (2 * (N' : ℝ) + 1) / 2 ^ (b' + 1)| < 1 / 2 ^ (k + 1)) :
    (2 * (N : ℝ) + 1) / 2 ^ (b + 1) = (2 * (N' : ℝ) + 1) / 2 ^ (b' + 1) := by
  have e : ∀ {N b : ℕ}, b ≤ k → (2 * (N : ℝ) + 1) / 2 ^ (b + 1) =
      (((2 * N + 1) * 2 ^ (k - b) : ℕ) : ℝ) / 2 ^ (k + 1) := by
    intro N b hb
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add, show k - b + (b + 1) = k + 1 by omega]
  rw [e hb, e hb'] at h ⊢
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1)),
    div_lt_div_iff_of_pos_right (by positivity)] at h
  have h' : |(((2 * N + 1) * 2 ^ (k - b) : ℕ) : ℤ) - (((2 * N' + 1) * 2 ^ (k - b') : ℕ) : ℤ)| < 1 := by
    exact_mod_cast h
  have : ((2 * N + 1) * 2 ^ (k - b) : ℕ) = (2 * N' + 1) * 2 ^ (k - b') := by
    rw [abs_lt] at h'; omega
  rw [this]

lemma level_unique {k k' s : ℕ} (h1 : 4 ^ k ≤ s) (h2 : s < 4 ^ (k + 1)) (h1' : 4 ^ k' ≤ s)
    (h2' : s < 4 ^ (k' + 1)) : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : 4 ^ (k + 1) ≤ 4 ^ k' := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 4 ^ (k' + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega

lemma fracNum_masked_lt (c w a : ℕ) : fracNum (maskedBit c w) a < 2 ^ a :=
  fracNum_lt _ (fun j => maskedBit_lt c w j) a

lemma masked_frac_bounds (c w a : ℕ) :
    0 ≤ (2 * (fracNum (maskedBit c w) a : ℝ) + 1) / 2 ^ (a + 1) ∧
      (2 * (fracNum (maskedBit c w) a : ℝ) + 1) / 2 ^ (a + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have h : fracNum (maskedBit c w) a + 1 ≤ 2 ^ a := fracNum_masked_lt c w a
  have h' : (fracNum (maskedBit c w) a : ℝ) + 1 ≤ 2 ^ a := by exact_mod_cast h
  rw [pow_succ]; linarith

lemma oddFrac_bounds (a w : ℕ) : 0 ≤ oddFrac a w ∧ oddFrac a w ≤ 1 :=
  masked_frac_bounds 1 w a

lemma evenFrac_bounds (a w : ℕ) : 0 ≤ evenFrac a w ∧ evenFrac a w ≤ 1 :=
  masked_frac_bounds 0 w a

/-- The travel parameter of a mark of level `a` moves its own coordinate by at most `δ 2^{-a}`
after multiplication by `M`. -/
lemma travel_bound {P M a r : ℕ} (hP : (0 : ℝ) < P) (hM : 0 < M) (δ : ℝ) (hδ : δ ≤ 1 / 256)
    (hr : (r : ℝ) * M * 2 ^ a ≤ δ * P) :
    r < P ∧ 0 ≤ (M : ℝ) * ((r : ℝ) / P) ∧ (M : ℝ) * ((r : ℝ) / P) ≤ δ / 2 ^ a := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨?_, by positivity, ?_⟩
  · have h3 : (r : ℝ) * 1 * 1 ≤ r * M * 2 ^ a :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM' hr0) h2 (by norm_num) (by positivity)
    have h4 : δ * P ≤ 1 / 256 * P := mul_le_mul_of_nonneg_right hδ hP.le
    have : (r : ℝ) < P := by linarith
    exact_mod_cast this
  · rw [mul_div_assoc', div_le_div_iff₀ hP (by positivity)]; nlinarith

/-- The fractional parts read from one coordinate, with travel errors at level `c < W`. -/
lemma frac_close_of_travel {F F' t t' ε δ : ℝ} {c W : ℕ} (hcW : c < W) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 256) (hε : ε ≤ δ / 2 ^ W)
    (h : |(F / 4 + t) - (F' / 4 + t')| ≤ 2 * ε) (ht : 0 ≤ t ∧ t ≤ δ / 2 ^ c)
    (ht' : 0 ≤ t' ∧ t' ≤ δ / 2 ^ c) :
    |F - F'| < (1 / 2) ^ (c + 3) := by
  have h2c : (0 : ℝ) < 2 ^ c := by positivity
  have hWc : δ / 2 ^ W ≤ δ / 2 ^ (c + 1) :=
    div_le_div_of_nonneg_left hδ0 (by positivity) (pow_le_pow_right₀ (by norm_num) hcW)
  have e1 : δ / 2 ^ (c + 1) = δ / 2 ^ c / 2 := by rw [pow_succ, div_div]
  have h1 : |F / 4 - F' / 4| ≤ 2 * ε + δ / 2 ^ c := by
    have : F / 4 - F' / 4 = ((F / 4 + t) - (F' / 4 + t')) + (t' - t) := by ring
    rw [this]
    have h3 : |t' - t| ≤ δ / 2 ^ c := by rw [abs_le]; constructor <;> linarith
    linarith [abs_add_le ((F / 4 + t) - (F' / 4 + t')) (t' - t)]
  have h4 : |F - F'| = 4 * |F / 4 - F' / 4| := by
    rw [show F - F' = 4 * (F / 4 - F' / 4) by ring, abs_mul]; norm_num
  have e2 : (1 / 2 : ℝ) ^ (c + 3) = 1 / 2 ^ c / 8 := by
    rw [one_div_pow, pow_add]; norm_num; ring
  have h5 : δ / 2 ^ c ≤ 1 / 256 * (1 / 2 ^ c) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have h6 : (0 : ℝ) < 1 / 2 ^ c := by positivity
  rw [h4, e2]
  nlinarith

/-- **Decoding a pair inside one stage** (planes.md). See the module docstring for the setting:
`X, Y, Bad` satisfy the three properties of `roles_coding_lemma`, `(A₁, B₁)` and `(A₂, B₂)` are
the coordinates of the offsets of the two marks in the basis of their principal labels, and
`r₁, r₂` are the travel parameters. Two configurations with the same coordinates of the sum,
the same word sum and the same unordered pair of distinct tags, whose input pairs are retained,
have the same scales, tags, words and inputs. -/
theorem stage_pair_decode {P M W H Z : ℕ} [NeZero P] [NeZero M]
    (X Y : Fin W → Fin H → Fin Z → ZMod M × ZMod M)
    (Bad : Fin W → Fin W → Fin H → Fin H → Finset (Fin Z × Fin Z))
    (horder : ∀ a b a' b' i j i' j' z z' w w', (z, z') ∉ Bad a b i j →
      (w, w') ∉ Bad a' b' i' j' → X a i z + Y b j z' = X a' i' w + Y b' j' w' →
      max a b = max a' b' → a ≠ b → a' ≠ b' → (a < b ↔ a' < b'))
    (hswap : ∀ a b a' b' i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
      X a i z + Y b j z' ≠ X a' j w + Y b' i w')
    (hrec : ∀ a b i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
      X a i z + Y b j z' = X a i w + Y b j w' → z = w ∧ z' = w')
    (ρ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 256) (hρ : 2 * M * ρ * 2 ^ W ≤ δ)
    (a₁ a₂ a₁' a₂' : Fin W) (t₁ t₂ t₁' t₂' : Fin H) (z₁ z₂ z₁' z₂' : Fin Z)
    (w₁ w₂ w₁' w₂' r₁ r₂ r₁' r₂' : ℕ) (A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : ZMod P)
    (hw₁ : IsLevel a₁ w₁) (hw₂ : IsLevel a₂ w₂) (hw₁' : IsLevel a₁' w₁') (hw₂' : IsLevel a₂' w₂')
    (hA₁ : Near ((A₁.val : ℝ) / P - ((X a₁ t₁ z₁).1.val : ℝ) / M) ρ)
    (hB₁ : Near ((B₁.val : ℝ) / P - (((X a₁ t₁ z₁).2.val : ℝ) + oddFrac a₁ w₁ / 4) / M) ρ)
    (hA₂ : Near ((A₂.val : ℝ) / P - (((Y a₂ t₂ z₂).1.val : ℝ) + evenFrac a₂ w₂ / 4) / M) ρ)
    (hB₂ : Near ((B₂.val : ℝ) / P - ((Y a₂ t₂ z₂).2.val : ℝ) / M) ρ)
    (hA₁' : Near ((A₁'.val : ℝ) / P - ((X a₁' t₁' z₁').1.val : ℝ) / M) ρ)
    (hB₁' : Near ((B₁'.val : ℝ) / P - (((X a₁' t₁' z₁').2.val : ℝ) + oddFrac a₁' w₁' / 4) / M) ρ)
    (hA₂' : Near ((A₂'.val : ℝ) / P - (((Y a₂' t₂' z₂').1.val : ℝ) + evenFrac a₂' w₂' / 4) / M) ρ)
    (hB₂' : Near ((B₂'.val : ℝ) / P - ((Y a₂' t₂' z₂').2.val : ℝ) / M) ρ)
    (hr₁ : (r₁ : ℝ) * M * 2 ^ (a₁ : ℕ) ≤ δ * P) (hr₂ : (r₂ : ℝ) * M * 2 ^ (a₂ : ℕ) ≤ δ * P)
    (hr₁' : (r₁' : ℝ) * M * 2 ^ (a₁' : ℕ) ≤ δ * P) (hr₂' : (r₂' : ℝ) * M * 2 ^ (a₂' : ℕ) ≤ δ * P)
    (hbad : (z₁, z₂) ∉ Bad a₁ a₂ t₁ t₂) (hbad' : (z₁', z₂') ∉ Bad a₁' a₂' t₁' t₂')
    (hs₁ : A₁ + A₂ + (r₁ : ZMod P) = A₁' + A₂' + (r₁' : ZMod P))
    (hs₂ : B₁ + B₂ + (r₂ : ZMod P) = B₁' + B₂' + (r₂' : ZMod P))
    (hw : w₁ + w₂ = w₁' + w₂') (ht : t₁ ≠ t₂)
    (htt : (t₁' = t₁ ∧ t₂' = t₂) ∨ (t₁' = t₂ ∧ t₂' = t₁)) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ t₁ = t₁' ∧ t₂ = t₂' ∧ w₁ = w₁' ∧ w₂ = w₂' ∧ z₁ = z₁' ∧ z₂ = z₂' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hr₁P, ht₁0, ht₁⟩ := travel_bound hP hM δ hδ hr₁
  obtain ⟨hr₂P, ht₂0, ht₂⟩ := travel_bound hP hM δ hδ hr₂
  obtain ⟨hr₁P', ht₁0', ht₁'⟩ := travel_bound hP hM δ hδ hr₁'
  obtain ⟨hr₂P', ht₂0', ht₂'⟩ := travel_bound hP hM δ hδ hr₂'
  have hW : (1 : ℝ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
  have hε : 2 * M * ρ ≤ δ / 2 ^ W := by rw [le_div_iff₀ (by positivity)]; exact hρ
  have hε8 : 2 * M * ρ ≤ 1 / 8 := by
    have : δ / 2 ^ W ≤ δ := div_le_self hδ0 hW
    linarith
  -- reading the two coordinates of the sum
  obtain ⟨m₁, hm₁⟩ := read_coord hM A₁ A₂ r₁ hr₁P (X a₁ t₁ z₁).1 (Y a₂ t₂ z₂).1 0
    (evenFrac a₂ w₂ / 4) ρ (by simpa using hA₁) hA₂
  obtain ⟨m₁', hm₁'⟩ := read_coord hM A₁' A₂' r₁' hr₁P' (X a₁' t₁' z₁').1 (Y a₂' t₂' z₂').1 0
    (evenFrac a₂' w₂' / 4) ρ (by simpa using hA₁') hA₂'
  obtain ⟨m₂, hm₂⟩ := read_coord hM B₁ B₂ r₂ hr₂P (X a₁ t₁ z₁).2 (Y a₂ t₂ z₂).2
    (oddFrac a₁ w₁ / 4) 0 ρ hB₁ (by simpa using hB₂)
  obtain ⟨m₂', hm₂'⟩ := read_coord hM B₁' B₂' r₂' hr₂P' (X a₁' t₁' z₁').2 (Y a₂' t₂' z₂').2
    (oddFrac a₁' w₁' / 4) 0 ρ hB₁' (by simpa using hB₂')
  rw [hs₁] at hm₁
  rw [hs₂] at hm₂
  have hE := evenFrac_bounds a₂ w₂
  have hE' := evenFrac_bounds a₂' w₂'
  have hO := oddFrac_bounds a₁ w₁
  have hO' := oddFrac_bounds a₁' w₁'
  have hdl : ∀ c : ℕ, δ / 2 ^ c ≤ 1 / 256 := fun c =>
    (div_le_self hδ0 (one_le_pow₀ (by norm_num))).trans hδ
  set u₁ := (M : ℝ) * (((A₁' + A₂' + (r₁' : ZMod P)).val : ℝ) / P)
  set u₂ := (M : ℝ) * (((B₁' + B₂' + (r₂' : ZMod P)).val : ℝ) / P)
  have k1 : |u₁ - (((X a₁ t₁ z₁).1.val : ℝ) + (Y a₂ t₂ z₂).1.val +
      (evenFrac a₂ w₂ / 4 + M * ((r₁ : ℝ) / P))) - m₁ * M| ≤ 2 * M * ρ := by
    convert hm₁ using 4; ring
  have k1' : |u₁ - (((X a₁' t₁' z₁').1.val : ℝ) + (Y a₂' t₂' z₂').1.val +
      (evenFrac a₂' w₂' / 4 + M * ((r₁' : ℝ) / P))) - m₁' * M| ≤ 2 * M * ρ := by
    convert hm₁' using 4; ring
  have k2 : |u₂ - (((X a₁ t₁ z₁).2.val : ℝ) + (Y a₂ t₂ z₂).2.val +
      (oddFrac a₁ w₁ / 4 + M * ((r₂ : ℝ) / P))) - m₂ * M| ≤ 2 * M * ρ := by
    convert hm₂ using 4; ring
  have k2' : |u₂ - (((X a₁' t₁' z₁').2.val : ℝ) + (Y a₂' t₂' z₂').2.val +
      (oddFrac a₁' w₁' / 4 + M * ((r₂' : ℝ) / P))) - m₂' * M| ≤ 2 * M * ρ := by
    convert hm₂' using 4; ring
  have b8 : ∀ (F t : ℝ) (c : ℕ), 0 ≤ F ∧ F ≤ 1 → 0 ≤ t ∧ t ≤ δ / 2 ^ c →
      0 ≤ F / 4 + t ∧ F / 4 + t ≤ 3 / 8 := by
    intro F t c hF ht; have := hdl c; constructor <;> linarith
  obtain ⟨c1, d1⟩ := compare_coord u₁ _ _ _ _ _ _ _ m₁ m₁' k1 k1'
    (b8 _ _ _ hE ⟨ht₁0, ht₁⟩) (b8 _ _ _ hE' ⟨ht₁0', ht₁'⟩) hε8
  obtain ⟨c2, d2⟩ := compare_coord u₂ _ _ _ _ _ _ _ m₂ m₂' k2 k2'
    (b8 _ _ _ hO ⟨ht₂0, ht₂⟩) (b8 _ _ _ hO' ⟨ht₂0', ht₂'⟩) hε8
  have hcode : X a₁ t₁ z₁ + Y a₂ t₂ z₂ = X a₁' t₁' z₁' + Y a₂' t₂' z₂' :=
    Prod.ext (by simpa using c1) (by simpa using c2)
  -- the tags
  have htags : t₁ = t₁' ∧ t₂ = t₂' := by
    rcases htt with h | ⟨h1, h2⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exfalso
      rw [h1, h2] at hcode
      exact hswap a₁ a₂ a₁' a₂' t₁ t₂ z₁ z₂ z₁' z₂' ht hbad hcode
  obtain ⟨rfl, rfl⟩ := htags
  -- the larger scale
  obtain ⟨l1, l2, l3⟩ := level_of_sum hw₁ hw₂
  obtain ⟨l1', l2', l3'⟩ := level_of_sum hw₁' hw₂'
  rw [← hw] at l1' l2' l3'
  have hk : max (a₁ : ℕ) a₂ = max (a₁' : ℕ) a₂' := level_unique l1 l2 l1' l2'
  have heq : (a₁ : ℕ) = a₂ ↔ (a₁' : ℕ) = a₂' := by rw [l3, l3', hk]
  have hmaxF : max a₁ a₂ = max a₁' a₂' := Fin.ext (by rw [Fin.val_max, Fin.val_max]; exact hk)
  have hord : a₂ ≤ a₁ ↔ a₂' ≤ a₁' := by
    by_cases h12 : a₁ = a₂
    · have : a₁' = a₂' := Fin.ext (heq.1 (congrArg Fin.val h12))
      rw [h12, this]; simp
    · have h12' : a₁' ≠ a₂' := fun h => h12 (Fin.ext (heq.2 (congrArg Fin.val h)))
      have := horder a₁ a₂ a₁' a₂' t₁ t₂ t₁ t₂ z₁ z₂ z₁' z₂' hbad hbad' hcode hmaxF h12 h12'
      rw [← not_lt, ← not_lt, this]
  -- the words
  have hwords : a₁ = a₁' ∧ a₂ = a₂' ∧ w₁ = w₁' ∧ w₂ = w₂' := by
    by_cases hA : a₂ ≤ a₁
    · have hA' := hord.1 hA
      have hk1 : (a₁ : ℕ) = a₁' := by
        rw [max_eq_left (Fin.le_def.1 hA), max_eq_left (Fin.le_def.1 hA')] at hk; exact hk
      have ha₁ : a₁ = a₁' := Fin.ext hk1
      subst ha₁
      have hEc := frac_close_of_travel (c := a₁) (ε := 2 * M * ρ) a₁.2 hδ0 hδ hε d1 ⟨ht₁0, ht₁⟩ ⟨ht₁0', ht₁'⟩
      have hEx : evenFrac a₂ w₂ = evenFrac a₂' w₂' := by
        unfold evenFrac evenMasked at hEc ⊢
        refine frac_eq_of_close (Fin.le_def.1 hA) (Fin.le_def.1 hA') (lt_of_lt_of_le hEc ?_)
        rw [one_div_pow, one_div, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have ha₂ : (a₂ : ℕ) = a₂' := frac_length_eq hEx
      have ha₂' : a₂ = a₂' := Fin.ext ha₂
      subst ha₂'
      have hOc := frac_close_of_travel (c := a₂) (ε := 2 * M * ρ) a₂.2 hδ0 hδ hε d2 ⟨ht₂0, ht₂⟩ ⟨ht₂0', ht₂'⟩
      obtain ⟨h1, h2⟩ := decode_words (Fin.le_def.1 hA) hw₂ hw₂' hw hEx hOc
      exact ⟨rfl, rfl, h1, h2⟩
    · have hB : a₁ < a₂ := lt_of_not_ge hA
      have hB' : a₁' < a₂' := lt_of_not_ge (fun h => hA (hord.2 h))
      have hk2 : (a₂ : ℕ) = a₂' := by
        rw [max_eq_right (Fin.lt_def.1 hB).le, max_eq_right (Fin.lt_def.1 hB').le] at hk; exact hk
      have ha₂ : a₂ = a₂' := Fin.ext hk2
      subst ha₂
      have hOc := frac_close_of_travel (c := a₂) (ε := 2 * M * ρ) a₂.2 hδ0 hδ hε d2 ⟨ht₂0, ht₂⟩ ⟨ht₂0', ht₂'⟩
      have hOx : oddFrac a₁ w₁ = oddFrac a₁' w₁' := by
        unfold oddFrac oddMasked at hOc ⊢
        refine frac_eq_of_close (Fin.lt_def.1 hB).le (Fin.lt_def.1 hB').le (lt_of_lt_of_le hOc ?_)
        rw [one_div_pow, one_div, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have ha₁ : (a₁ : ℕ) = a₁' := frac_length_eq hOx
      have ha₁' : a₁ = a₁' := Fin.ext ha₁
      subst ha₁'
      have hEc := frac_close_of_travel (c := a₁) (ε := 2 * M * ρ) a₁.2 hδ0 hδ hε d1 ⟨ht₁0, ht₁⟩ ⟨ht₁0', ht₁'⟩
      obtain ⟨h1, h2⟩ := decode_words_of_lt (Fin.lt_def.1 hB) hw₁ hw₁' hw hOx hEc
      exact ⟨rfl, rfl, h1, h2⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hwords
  obtain ⟨h1, h2⟩ := hrec a₁ a₂ t₁ t₂ z₁ z₂ z₁' z₂' ht hbad hcode
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2⟩

/-- **Offsets.** With the directions of `simultaneous_projection`, every mark with label `l` has
an offset whose coordinates in the basis `(d_l, d_j)` are within `ρ` of the target `TX` for every
partner `j > l` (the mark plays the role `X`), and whose coordinates in the basis `(d_j, d_l)`
are within `ρ` of the target `TY` for every partner `j < l` (the mark plays the role `Y`). -/
theorem stage_offset (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d : ℕ → ℤ × ℤ, ∃ P₀ : ℕ, ∀ P : ℕ, P.Prime → P₀ ≤ P →
      (∀ i < n, ∀ j < n, i ≠ j →
        (((d i).1 * (d j).2 - (d i).2 * (d j).1 : ℤ) : ZMod P) ≠ 0) ∧
      ∀ l < n, ∀ TX TY : ℝ × ℝ, ∃ v : ZMod P × ZMod P,
        (∀ j < n, l < j → ∀ α β : ZMod P,
          v = (α * (d l).1 + β * (d j).1, α * (d l).2 + β * (d j).2) →
          Near ((α.val : ℝ) / P - TX.1) ρ ∧ Near ((β.val : ℝ) / P - TX.2) ρ) ∧
        (∀ j < n, j < l → ∀ α β : ZMod P,
          v = (α * (d j).1 + β * (d l).1, α * (d j).2 + β * (d l).2) →
          Near ((α.val : ℝ) / P - TY.1) ρ ∧ Near ((β.val : ℝ) / P - TY.2) ρ) := by
  obtain ⟨d, P₀, hd⟩ := simultaneous_projection n ρ hρ
  refine ⟨d, P₀, fun P hP hP0 => ⟨(hd P hP hP0).1, fun l hl TX TY => ?_⟩⟩
  obtain ⟨v, hv⟩ := (hd P hP hP0).2 l hl (fun j => if l < j then TX else (TY.2, TY.1))
  refine ⟨v, fun j hj hlj α β hαβ => ?_, fun j hj hjl α β hαβ => ?_⟩
  · have := hv j hj (Nat.ne_of_gt hlj) α β hαβ
    simpa only [hlj, ↓reduceIte] using this
  · have := hv j hj (Nat.ne_of_lt hjl) β α (by rw [hαβ]; ext <;> simp <;> ring)
    simp only [show ¬ l < j by omega, ↓reduceIte] at this
    exact ⟨this.2, this.1⟩

/-- **Travel parameters.** Once both offsets are known, the two travel parameters below `P` are
determined by the sum, since the two directions are independent. -/
theorem travel_recover {P : ℕ} [Fact P.Prime] (di dj : ZMod P × ZMod P)
    (hdet : di.1 * dj.2 - di.2 * dj.1 ≠ 0) {r₁ r₂ r₁' r₂' : ℕ} (h₁ : r₁ < P) (h₂ : r₂ < P)
    (h₁' : r₁' < P) (h₂' : r₂' < P)
    (h : ((r₁ : ZMod P) * di.1 + (r₂ : ZMod P) * dj.1, (r₁ : ZMod P) * di.2 + (r₂ : ZMod P) * dj.2) =
      ((r₁' : ZMod P) * di.1 + (r₂' : ZMod P) * dj.1,
        (r₁' : ZMod P) * di.2 + (r₂' : ZMod P) * dj.2)) :
    r₁ = r₁' ∧ r₂ = r₂' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  have ha : ((r₁ : ZMod P) - r₁') * (di.1 * dj.2 - di.2 * dj.1) = 0 := by
    linear_combination dj.2 * e1 - dj.1 * e2
  have hb : ((r₂ : ZMod P) - r₂') * (di.1 * dj.2 - di.2 * dj.1) = 0 := by
    linear_combination di.1 * e2 - di.2 * e1
  have ha' := sub_eq_zero.1 ((mul_eq_zero.1 ha).resolve_right hdet)
  have hb' := sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hdet)
  refine ⟨?_, ?_⟩
  · have := congrArg ZMod.val ha'
    rwa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₁'] at this
  · have := congrArg ZMod.val hb'
    rwa [ZMod.val_natCast_of_lt h₂, ZMod.val_natCast_of_lt h₂'] at this

end CillerueloQuasiSidon

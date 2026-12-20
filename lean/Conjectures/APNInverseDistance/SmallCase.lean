import Conjectures.APNInverseDistance.Large

/-! # APN distance from the binary inverse: the equality case in small dimensions

The abstract part of the four small-dimensional cases of `PROOF.md`: from finite data on the
normalized rows `𝒯(0, 1)` and `𝒯(1, h)` (supplied by verified computation in the table files),
equality `d = ℓ + 1` is impossible.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- Scaling a triple: `s ∈ 𝒯(1, h)` gives `c • s ∈ 𝒯(c, h / c)`. -/
theorem image_mem_T {s : Finset F} {h c : F} (hc : c ≠ 0) (hs : s ∈ T 1 h) :
    s.image (c * ·) ∈ T c (c⁻¹ * h) := by
  obtain ⟨a, b, d, hab, had, hbd, rfl, h1, h2⟩ := mem_T_iff.mp hs
  have inj := mul_right_injective₀ hc
  refine mem_T_iff.mpr ⟨c * a, c * b, c * d, fun e => hab (inj e), fun e => had (inj e),
    fun e => hbd (inj e), by simp [image_insert], ?_, ?_⟩
  · rw [← mul_add, ← mul_add, h1, mul_one]
  · rw [mul_inv, mul_inv, mul_inv, ← mul_add, ← mul_add, h2]

/-- Every changed row is at least the minimum `m` of the normalized rows. -/
theorem le_card_T_of_normalized (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {m : ℕ}
    (hA : ∀ h : F, h ≠ 1 → m ≤ (T 1 h).card) (hB : m ≤ (T (0 : F) 1).card) {x g : F}
    (hg : g ≠ x⁻¹) : m ≤ (T x g).card := by
  by_cases hx : x = 0
  · subst hx
    have hg0 : g ≠ 0 := by simpa using hg
    rw [card_T_normalize_zero hcard hn hg0]; exact hB
  · rw [card_T_normalize hcard hn hx hg]
    refine hA _ ?_
    intro h1; apply hg; field_simp; rw [mul_comm]; exact h1

/-- **Gap case** (dimensions three and seven): if `ℓ` is below the minimum `m` of the normalized
rows, then `d ≥ ℓ + 2`. -/
theorem ell_add_two_le_of_gap (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {m : ℕ}
    (hA : ∀ h : F, h ≠ 1 → m ≤ (T 1 h).card) (hB : m ≤ (T (0 : F) 1).card)
    (hgap : ell F n < m) {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  rw [hammingDist_eq_card_changed]
  obtain ⟨x, hx⟩ := card_pos.mp (changed_pos hne)
  have h1 := card_T_add_one_le hcard hn hG hx
  have h2 := le_card_T_of_normalized hcard hn hA hB (mem_changed.mp hx)
  omega

/-- **Certificate case** (dimensions five and nine). -/
theorem ell_add_two_le_of_certificate (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {m : ℕ}
    (hA : ∀ h : F, h ≠ 1 → m ≤ (T 1 h).card) (hB : m < (T (0 : F) 1).card)
    (hC : ∃ h0 : F, h0 ≠ 1 ∧ (T 1 h0).card = m) (H : Finset F)
    (hD : ∀ h : F, h ≠ 1 → (T 1 h).card = m → h ∈ H)
    (hE : ∀ g ∈ H, ∃ A ∈ T 1 g, ∃ B ∈ T 1 g, ∀ z ∈ A, z ≠ 0 → ∀ h ∈ H, z⁻¹ ∈ E 1 h →
      ∀ b ∈ B, b ≠ z ∧ z⁻¹ * b ∉ E 1 h)
    {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  have h1 := ell_add_one_le_dist hcard hn hG hne
  rw [hammingDist_eq_card_changed] at h1 ⊢
  by_contra hlt
  have hd : ((changed G).card : ℤ) = ell F n + 1 := by omega
  -- `ℓ ≤ m`, and `ℓ < m` is the gap case
  obtain ⟨h0, h01, h0m⟩ := hC
  have hlm : ell F n ≤ m := by
    have := ell_le_card_T hcard hn (x := (1 : F)) (g := h0) (by rwa [inv_one])
    rw [h0m] at this; exact this
  have hlm' : ell F n = m := by
    by_contra hne'
    have := ell_add_two_le_of_gap hcard hn hA hB.le (lt_of_le_of_ne hlm hne') hG hne
    rw [hammingDist_eq_card_changed] at this
    omega
  have hdm : (changed G).card = m + 1 := by omega
  have hL : ∀ x ∈ changed G, m ≤ (T x (G x)).card := fun x hx =>
    le_card_T_of_normalized hcard hn hA hB.le (mem_changed.mp hx)
  have hstr := fun x hx => equality_structure hcard hn hG hL hdm (x := x) hx
  -- every changed input is nonzero, with normalized output in `H`
  have hnz : ∀ x ∈ changed G, x ≠ 0 := by
    intro x hx h
    subst h
    have hG0 : G 0 ≠ 0 := by simpa using mem_changed.mp hx
    have := (hstr 0 hx).1
    rw [card_T_normalize_zero hcard hn hG0] at this
    omega
  have hH : ∀ x ∈ changed G, x * G x ∈ H := by
    intro x hx
    have hx0 := hnz x hx
    have hxg := mem_changed.mp hx
    refine hD _ ?_ ?_
    · intro h1; apply hxg; field_simp; rw [mul_comm]; exact h1
    · rw [← card_T_normalize hcard hn hx0 hxg]; exact (hstr x hx).1
  -- the forced contradiction
  obtain ⟨x0, hx0⟩ := card_pos.mp (changed_pos hne)
  have hx00 := hnz x0 hx0
  obtain ⟨A, hAT, B, hBT, hcert⟩ := hE _ (hH x0 hx0)
  have hg0 : x0⁻¹ * (x0 * G x0) = G x0 := by rw [← mul_assoc, inv_mul_cancel₀ hx00, one_mul]
  have hA' := image_mem_T hx00 hAT
  have hB' := image_mem_T hx00 hBT
  rw [hg0] at hA' hB'
  obtain ⟨y, hyA, hyD⟩ := triple_meets_changed hG (mem_changed.mp hx0) hA'
  obtain ⟨z, hzA, rfl⟩ := mem_image.mp hyA
  have hyD' : x0 * z ∈ changed G := mem_changed.mpr hyD
  have hy0 := hnz _ hyD'
  have hz0 : z ≠ 0 := by rintro rfl; simp at hy0
  have hhH := hH _ hyD'
  have hx0y : x0 ≠ x0 * z := by
    intro h
    exact not_mem_of_mem_T hA' (mem_image.mpr ⟨z, hzA, h.symm⟩)
  have hmem := (hstr _ hyD').2 (mem_erase.mpr ⟨hx0y, hx0⟩)
  rw [E_scale_one hcard hn hy0 hyD] at hmem
  have hzinv : (x0 * z)⁻¹ * x0 = z⁻¹ := by field_simp
  rw [hzinv] at hmem
  have hcert' := hcert z hzA hz0 _ hhH hmem
  obtain ⟨y', hyB, hy'D⟩ := triple_meets_changed hG (mem_changed.mp hx0) hB'
  obtain ⟨b, hbB, rfl⟩ := mem_image.mp hyB
  obtain ⟨hbz, hbE⟩ := hcert' b hbB
  by_cases hyy : x0 * b = x0 * z
  · exact hbz (mul_right_injective₀ hx00 hyy)
  · have hmem' := (hstr _ hyD').2 (mem_erase.mpr ⟨hyy, mem_changed.mpr hy'D⟩)
    rw [E_scale_one hcard hn hy0 hyD] at hmem'
    have : (x0 * z)⁻¹ * (x0 * b) = z⁻¹ * b := by field_simp
    rw [this] at hmem'
    exact hbE hmem'

end APNInverseDistance

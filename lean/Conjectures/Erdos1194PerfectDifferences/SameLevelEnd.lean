import Conjectures.Erdos1194PerfectDifferences.SameLevel

/-!
# Erdős #1194: exact separation at one level, conclusion

Parity vectors, signed digits and identifiers read off a four-term equality, and the
same-level theorem `same_level_inj`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

section Final

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- The parity bits satisfy the four-term equality below `kap k`. -/
theorem par_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    ∀ j < kap k, par (tdig q n₁ j) - par (tdig q n₂ j) =
      par (tdig q n₃ j) - par (tdig q n₄ j) := by
  have hPV : PV q (act k 0) n₁ + PV q (act k 0) n₄ = PV q (act k 0) n₂ + PV q (act k 0) n₃ := by
    refine sum_eq_of_digits (PV_lt hq _ _) (PV_lt hq _ _) (PV_lt hq _ _) (PV_lt hq _ _)
      fun o ho => ?_
    have := testDig_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h (L := 0) (by norm_num)
      (o := tM (act k 0) + o) (by unfold tS; omega)
    unfold testDig at this
    have h1 : ¬ tM (act k 0) + o < tM (act k 0) := by omega
    have h2 : tM (act k 0) + o < tM (act k 0) + tPi (act k 0) := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at this
    exact this
  set K := kap (Bk (act k 0 + 3))
  set e : ℕ → ℕ → ℕ := fun (n : ℕ) j => (par (tdig q n j)).toNat
  have he : ∀ (n : ℕ) j, e n j ≤ 1 := fun n j => by simp only [e]; unfold par; omega
  have hpe : ∀ (n : ℕ) j, par (tdig q n j) = (e n j : ℤ) := fun n j => by
    simp only [e]; rw [Int.toNat_of_nonneg]; unfold par; omega
  have hsum : ∑ j ∈ range K, (e n₁ j + e n₄ j) * 5 ^ j =
      ∑ j ∈ range K, (e n₂ j + e n₃ j) * 5 ^ j := by
    simp only [add_mul, sum_add_distrib]
    exact hPV
  have hd := digitSum_inj 5 (by norm_num) (fun j => e n₁ j + e n₄ j) (fun j => e n₂ j + e n₃ j)
    (fun j => by have := he n₁ j; have := he n₄ j; omega)
    (fun j => by have := he n₂ j; have := he n₃ j; omega) K hsum
  intro j hj
  have hKk : kap k ≤ K := by
    have := lt_Bk_act_add_three hk (L := 0)
    show kap k ≤ kap (Bk (act k 0 + 3)); unfold kap; omega
  have := hd j (by omega)
  rw [hpe, hpe, hpe, hpe]
  have : (e n₁ j : ℤ) + e n₄ j = e n₂ j + e n₃ j := by exact_mod_cast this
  linarith

/-- The signed balanced digits satisfy the four-term equality. -/
theorem signed_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    ∀ j, σ₁ * tdig q n₁ j - σ₂ * tdig q n₂ j = σ₃ * tdig q n₃ j - σ₄ * tdig q n₄ j := by
  have hq3 := three_le_q hq
  have hodd := q_odd hq
  have hs := signed_digits_of_lowPart_eq (q : ℤ) (by exact_mod_cast hq3)
    (by exact_mod_cast hodd) (kap k) h₁ h₂ h₃ h₄ _ _ _ _
    (tdig_bound hq3 hodd _) (tdig_bound hq3 hodd _) (tdig_bound hq3 hodd _)
    (tdig_bound hq3 hodd _) (low_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h)
    (par_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h)
  intro j
  by_cases hj : j < kap k
  · exact hs j hj
  · push Not at hj
    rw [tdig_zero_of_ge hq hn₁ hj, tdig_zero_of_ge hq hn₂ hj, tdig_zero_of_ge hq hn₃ hj,
      tdig_zero_of_ge hq hn₄ hj]
    ring

theorem tdig_sign {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℤ) (j : ℕ) :
    tdig q (σ * x) j = σ * tdig q x j := by
  rcases hσ with rfl | rfl
  · simp
  · rw [neg_one_mul, neg_one_mul, tdig_neg (three_le_q hq) (q_odd hq)]

/-- The polynomial relation `U₁ - U₂ = U₃ - U₄`. -/
theorem poly_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    poly q (σ₁ * n₁) - poly q (σ₂ * n₂) = poly q (σ₃ * n₃) - poly q (σ₄ * n₄) := by
  have hq3 := three_le_q hq
  have hodd := q_odd hq
  have hs := signed_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h
  ext j
  simp only [coeff_sub, coeff_poly hq3 hodd, tdig_sign hq h₁, tdig_sign hq h₂, tdig_sign hq h₃,
    tdig_sign hq h₄]
  have := congrArg (Int.cast : ℤ → ZMod q) (hs j)
  push_cast at this ⊢
  exact this

/-- The integer relation `σ₁ n₁ - σ₂ n₂ = σ₃ n₃ - σ₄ n₄`. -/
theorem int_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    σ₁ * n₁ - σ₂ * n₂ = σ₃ * n₃ - σ₄ * n₄ := by
  have hs := signed_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h
  rw [← digitValue_lab hq hn₁, ← digitValue_lab hq hn₂, ← digitValue_lab hq hn₃,
    ← digitValue_lab hq hn₄]
  unfold digitValue
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := hs j
  linear_combination this * (q : ℤ) ^ j

/-- The identifiers of letter `0` match as multisets, hence so do the label classes. -/
theorem class_four {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃) :
    (n₁ % q ^ tE (act k 0) = n₂ % q ^ tE (act k 0) ∧
        n₄ % q ^ tE (act k 0) = n₃ % q ^ tE (act k 0)) ∨
      (n₁ % q ^ tE (act k 0) = n₃ % q ^ tE (act k 0) ∧
        n₄ % q ^ tE (act k 0) = n₂ % q ^ tE (act k 0)) := by
  have hcd : cd q (act k 0) k n₁ + cd q (act k 0) k n₄ =
      cd q (act k 0) k n₂ + cd q (act k 0) k n₃ := by
    refine sum_eq_of_digits (cd_lt hq hk _) (cd_lt hq hk _) (cd_lt hq hk _) (cd_lt hq hk _)
      fun o ho => ?_
    have := testDig_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h (L := 0) (by norm_num)
      (o := tM (act k 0) + tPi (act k 0) + o) (by unfold tS; omega)
    unfold testDig at this
    have h1 : ¬ tM (act k 0) + tPi (act k 0) + o < tM (act k 0) := by omega
    have h2 : ¬ tM (act k 0) + tPi (act k 0) + o < tM (act k 0) + tPi (act k 0) := by omega
    have h3 : tM (act k 0) + tPi (act k 0) + o - tM (act k 0) - tPi (act k 0) = o := by omega
    simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at this
    exact this
  unfold cd at hcd
  have hm := sidonCode_add_eq_add (idn_le hq hk n₁) (idn_le hq hk n₄) (idn_le hq hk n₂)
    (idn_le hq hk n₃) hcd
  have hQ : 0 < q ^ tE (act k 0) := by have := q_pos hq; positivity
  have key : ∀ a b, idn q (act k 0) k a = idn q (act k 0) k b →
      a % q ^ tE (act k 0) = b % q ^ tE (act k 0) := by
    intro a b hab
    unfold idn at hab
    omega
  rcases hm with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨key _ _ a, key _ _ b⟩
  · exact Or.inr ⟨key _ _ a, key _ _ b⟩

/-- One identifier class per pair: the equality is trivial. -/
theorem quad {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃)
    (hc : n₁ % q ^ tE (act k 0) = n₂ % q ^ tE (act k 0) ∧
        n₄ % q ^ tE (act k 0) = n₃ % q ^ tE (act k 0))
    (hne : ¬ (n₁ = n₂ ∧ σ₁ = σ₂)) : n₁ = n₃ ∧ σ₁ = σ₃ ∧ n₂ = n₄ ∧ σ₂ = σ₄ :=
  core_same hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄
    (poly_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h)
    (int_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h) hc.1 hc.2.symm
    (sq_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h) hne

/-- **Exact separation at one level** (codes.md §4, same level). -/
theorem same_level_inj {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q k) (hn₄ : n₄ ∈ Lab q k)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₁₂ : n₁ ≠ n₂)
    (h : pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = pt q ω n₃ σ₃ - pt q ω n₄ σ₄) :
    pt q ω n₁ σ₁ = pt q ω n₃ σ₃ ∧ pt q ω n₂ σ₂ = pt q ω n₄ σ₄ := by
  have hs : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₂ σ₂ + pt q ω n₃ σ₃ := by linarith
  rcases class_four hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs with hc | hc
  · obtain ⟨a, b, c, d⟩ := quad hq hk ω hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs hc
      (fun e => h₁₂ e.1)
    subst a b c d
    exact ⟨rfl, rfl⟩
  · by_cases e : n₁ = n₃ ∧ σ₁ = σ₃
    · obtain ⟨a, b⟩ := e
      subst a b
      exact ⟨rfl, by linarith⟩
    · have hs' : pt q ω n₁ σ₁ + pt q ω n₄ σ₄ = pt q ω n₃ σ₃ + pt q ω n₂ σ₂ := by linarith
      obtain ⟨a, -, -, -⟩ := quad hq hk ω hn₁ hn₃ hn₂ hn₄ h₁ h₃ h₂ h₄ hs' hc e
      exact absurd a h₁₂

/-! ## The rows of one level satisfy `StageOK` -/

theorem mem_ends_row {k : ℕ} (ω : Om q k) {n : ℕ} (hn : n ∈ Lab q k) {x : ℤ}
    (hx : x ∈ ends (row q ω n)) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ x = pt q ω n σ := by
  rcases mem_ends.mp hx with h | h
  · exact ⟨-1, Or.inr rfl, h⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h, pt_one_sub hq ω hn]; rfl

/-- For any set `R` of labels of level `k` and any free digits, the primary rows of `R`
satisfy all conditions of `StageOK` at stage `2k`. -/
theorem stageOK_rows {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {R : Finset ℕ} (hR : R ⊆ Lab q k) :
    StageOK (9 * q) 20000 (2 * k) (rowsOf q ω R) := by
  have hk2 : 2 * k / 2 = k := by omega
  have hk4 : 40001 ≤ k := by have := B0_le_of_k0s hk; unfold B0 at this; omega
  have mem : ∀ r ∈ rowsOf q ω R, ∃ n ∈ R, r = row q ω n := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
    exact ⟨n, hn, rfl⟩
  constructor
  · intro r hr x hx
    obtain ⟨n, hn, rfl⟩ := mem r hr
    obtain ⟨σ, hσ, rfl⟩ := mem_ends_row hq ω (hR hn) hx
    exact pt_isEnd hq ω (hR hn) hσ
  · intro r hr x hx
    obtain ⟨n, hn, rfl⟩ := mem r hr
    obtain ⟨σ, hσ, rfl⟩ := mem_ends_row hq ω (hR hn) hx
    exact pt_pos hq hk4 ω (hR hn) hσ
  · intro r hr
    obtain ⟨n, hn, rfl⟩ := mem r hr
    exact lab_pos hq (hR hn)
  · intro r hr
    obtain ⟨n, hn, rfl⟩ := mem r hr
    rw [hk2]
    exact_mod_cast lab_lt hq (hR hn)
  · intro r hr r' hr' he
    obtain ⟨n, hn, rfl⟩ := mem r hr
    obtain ⟨n', hn', rfl⟩ := mem r' hr'
    have : n = n' := he
    rw [this]
  · intro r hr r' hr' hne x hx x' hx'
    obtain ⟨n, hn, rfl⟩ := mem r hr
    obtain ⟨n', hn', rfl⟩ := mem r' hr'
    obtain ⟨σ, hσ, rfl⟩ := mem_ends_row hq ω (hR hn) hx
    obtain ⟨σ', hσ', rfl⟩ := mem_ends_row hq ω (hR hn') hx'
    rw [hk2]
    exact cross_big_pt hq hk ω (hR hn) (hR hn') (fun e => hne (by rw [e])) hσ hσ'
  · intro r₁ hr₁ r₂ hr₂ h12 r₃ hr₃ r₄ hr₄ _ x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ _ h
    obtain ⟨n₁, hn₁, rfl⟩ := mem r₁ hr₁
    obtain ⟨n₂, hn₂, rfl⟩ := mem r₂ hr₂
    obtain ⟨n₃, hn₃, rfl⟩ := mem r₃ hr₃
    obtain ⟨n₄, hn₄, rfl⟩ := mem r₄ hr₄
    obtain ⟨σ₁, h₁, rfl⟩ := mem_ends_row hq ω (hR hn₁) hx₁
    obtain ⟨σ₂, h₂, rfl⟩ := mem_ends_row hq ω (hR hn₂) hx₂
    obtain ⟨σ₃, h₃, rfl⟩ := mem_ends_row hq ω (hR hn₃) hx₃
    obtain ⟨σ₄, h₄, rfl⟩ := mem_ends_row hq ω (hR hn₄) hx₄
    exact same_level_inj hq hk ω (hR hn₁) (hR hn₂) (hR hn₃) (hR hn₄) h₁ h₂ h₃ h₄
      (fun e => h12 (by rw [e])) h

end Final

end Erdos1194PerfectDifferences

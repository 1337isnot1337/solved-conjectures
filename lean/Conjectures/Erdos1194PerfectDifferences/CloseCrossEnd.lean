import Conjectures.Erdos1194PerfectDifferences.CloseCross

/-!
# Erdős #1194: exact separation between two close levels, conclusion

The data of a four-term equality `x₁ + x₄ = x₂ + x₃` with `x₁, x₂` endpoints of level `k`
and `x₃, x₄` endpoints of level `l`, `l ≤ k`, `100 (k - l + 1) ≤ l`, and the theorem
`close_cross_ne`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

section Mixed

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

variable {k l : ℕ} (hl : k0s ≤ l) (hlk : l ≤ k) (hc : 100 * (k - l + 1) ≤ l)
  (ωk : Om q k) (ωl : Om q l) {n₁ n₂ n₃ n₄ : ℕ}
  (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q l) (hn₄ : n₄ ∈ Lab q l)
  {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
  (h₄ : σ₄ = 1 ∨ σ₄ = -1)
  (h : pt q ωk n₁ σ₁ + pt q ωl n₄ σ₄ = pt q ωk n₂ σ₂ + pt q ωl n₃ σ₃)
include hl hlk hc hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h

theorem mix_dig_four : ∀ i, dig q ωk n₁ i + dig q ωl n₄ i = dig q ωk n₂ i + dig q ωl n₃ i := by
  have hk : k0s ≤ k := le_trans hl hlk
  have hB := B0_le_of_k0s hl
  have hp : 8 < 9 * q := by have := q_pos hq; omega
  have hHc : Hc l ≤ Hc k := Hc_mono hlk
  have hpk : ((9 * q : ℕ) : ℤ) ^ l ≤ ((9 * q : ℕ) : ℤ) ^ k :=
    pow_le_pow_right₀ (by have := q_pos hq; push_cast; omega) hlk
  have e3 : pt q ωl n₃ σ₃ = endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap l) σ₃ (tdig q n₃))
      (dig q ωl n₃) := (endpoint_extend _ hHc _ _ fun i hi => dig_eq_zero_of_ge ωl _ hi).symm
  have e4 : pt q ωl n₄ σ₄ = endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap l) σ₄ (tdig q n₄))
      (dig q ωl n₄) := (endpoint_extend _ hHc _ _ fun i hi => dig_eq_zero_of_ge ωl _ hi).symm
  rw [e3, e4] at h
  have hf := four_endpoint_digits_eq (9 * q) k (Hc k) hp _ _ _ _ _ _ _ _
    (lowPart_lt hq hn₁ h₁) (lowPart_lt hq hn₂ h₂)
    (lt_of_lt_of_le (lowPart_lt hq hn₃ h₃) (by linarith))
    (lt_of_lt_of_le (lowPart_lt hq hn₄ h₄) (by linarith))
    (dig_lt hq ωk n₁) (dig_lt hq ωk n₂) (dig_lt hq ωl n₃) (dig_lt hq ωl n₄) h
  have hk' : 100000 ≤ l := by unfold B0 at hB; omega
  intro i
  by_cases hi : i < Hc k
  · by_cases hi' : k + 2 ≤ i
    · exact hf i hi' hi
    · have hb : i < bnd l := by unfold bnd; omega
      have hb' : i < bnd k := by unfold bnd; omega
      simp [dig_eq_zero_of_lt hk' ωl _ hb, dig_eq_zero_of_lt (le_trans hk' hlk) ωk _ hb']
  · push Not at hi
    simp [dig_eq_zero_of_ge ωk _ hi, dig_eq_zero_of_ge ωl _ (le_trans hHc hi)]

theorem mix_low_four :
    lowPart (q : ℤ) (kap k) σ₁ (tdig q n₁) - lowPart (q : ℤ) (kap k) σ₂ (tdig q n₂) =
      lowPart (q : ℤ) (kap k) σ₃ (tdig q n₃) - lowPart (q : ℤ) (kap k) σ₄ (tdig q n₄) := by
  have hd := mix_dig_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h
  have hHc : Hc l ≤ Hc k := Hc_mono hlk
  have hkap : kap l ≤ kap k := by unfold kap; omega
  have e3 : pt q ωl n₃ σ₃ = endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap l) σ₃ (tdig q n₃))
      (dig q ωl n₃) := (endpoint_extend _ hHc _ _ fun i hi => dig_eq_zero_of_ge ωl _ hi).symm
  have e4 : pt q ωl n₄ σ₄ = endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap l) σ₄ (tdig q n₄))
      (dig q ωl n₄) := (endpoint_extend _ hHc _ _ fun i hi => dig_eq_zero_of_ge ωl _ hi).symm
  rw [lowPart_extend _ hkap _ _ fun j hj => tdig_zero_of_ge hq hn₃ hj,
    lowPart_extend _ hkap _ _ fun j hj => tdig_zero_of_ge hq hn₄ hj]
  have hs : ∑ i ∈ range (Hc k), (dig q ωk n₁ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i +
      ∑ i ∈ range (Hc k), (dig q ωl n₄ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i =
      ∑ i ∈ range (Hc k), (dig q ωk n₂ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i +
      ∑ i ∈ range (Hc k), (dig q ωl n₃ i : ℤ) * ((9 * q : ℕ) : ℤ) ^ i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← add_mul]
    have : (dig q ωk n₁ i : ℤ) + dig q ωl n₄ i = dig q ωk n₂ i + dig q ωl n₃ i := by
      exact_mod_cast hd i
    rw [this]
  rw [e3, e4] at h
  unfold pt endpoint at h
  linarith

theorem mix_testDig_four {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) {o : ℕ}
    (ho : o < tS (act k L)) :
    testDig q (act k L) k (shift q ωk L) n₁ o + testDig q (act k L) l (shift q ωl L) n₄ o =
      testDig q (act k L) k (shift q ωk L) n₂ o + testDig q (act k L) l (shift q ωl L) n₃ o := by
  have hk : k0s ≤ k := le_trans hl hlk
  have hd := mix_dig_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h
    (slotPos (tA (act k L) + o))
  have ho' : o < tS (act l L) := hsh ▸ ho
  rw [dig_test hk hL ωk n₁ o ho, dig_test hk hL ωk n₂ o ho] at hd
  rw [hsh] at hd ⊢
  rwa [dig_test hl hL ωl n₃ o ho', dig_test hl hL ωl n₄ o ho'] at hd

theorem mix_sq_four {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) :
    sv q (act k L) k (shift q ωk L) (lp q n₁) ^ 2 + sv q (act k L) l (shift q ωl L) (lp q n₄) ^ 2 =
      sv q (act k L) k (shift q ωk L) (lp q n₂) ^ 2 +
        sv q (act k L) l (shift q ωl L) (lp q n₃) ^ 2 := by
  have : NeZero q := ⟨by have := q_pos hq; omega⟩
  apply (bas q (act k L)).equivFun.injective
  rw [map_add, map_add]
  funext ⟨o, ho⟩
  have := mix_testDig_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL hsh (o := o)
    (by unfold tS; omega)
  unfold testDig at this
  simp only [ho, ↓reduceDIte] at this
  have h' := congrArg (Nat.cast : ℕ → ZMod q) this
  push_cast [ZMod.natCast_zmod_val] at h'
  simpa [crd] using h'

theorem mix_par_four {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) :
    ∀ j < kap k, par (tdig q n₁ j) - par (tdig q n₂ j) =
      par (tdig q n₃ j) - par (tdig q n₄ j) := by
  have hk : k0s ≤ k := le_trans hl hlk
  have hPV : PV q (act k L) n₁ + PV q (act k L) n₄ = PV q (act k L) n₂ + PV q (act k L) n₃ := by
    refine sum_eq_of_digits (PV_lt hq _ _) (PV_lt hq _ _) (PV_lt hq _ _) (PV_lt hq _ _)
      fun o ho => ?_
    have := mix_testDig_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL hsh
      (o := tM (act k L) + o) (by unfold tS; omega)
    unfold testDig at this
    have h1 : ¬ tM (act k L) + o < tM (act k L) := by omega
    have h2 : tM (act k L) + o < tM (act k L) + tPi (act k L) := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at this
    exact this
  set K := kap (Bk (act k L + 3))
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
    have := lt_Bk_act_add_three hk (L := L)
    show kap k ≤ kap (Bk (act k L + 3)); unfold kap; omega
  have := hd j (by omega)
  rw [hpe, hpe, hpe, hpe]
  have : (e n₁ j : ℤ) + e n₄ j = e n₂ j + e n₃ j := by exact_mod_cast this
  linarith

theorem mix_signed_four {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) :
    ∀ j, σ₁ * tdig q n₁ j - σ₂ * tdig q n₂ j = σ₃ * tdig q n₃ j - σ₄ * tdig q n₄ j := by
  have hq3 := three_le_q hq
  have hodd := q_odd hq
  have hkap : kap l ≤ kap k := by unfold kap; omega
  have hs := signed_digits_of_lowPart_eq (q : ℤ) (by exact_mod_cast hq3)
    (by exact_mod_cast hodd) (kap k) h₁ h₂ h₃ h₄ _ _ _ _
    (tdig_bound hq3 hodd _) (tdig_bound hq3 hodd _) (tdig_bound hq3 hodd _)
    (tdig_bound hq3 hodd _) (mix_low_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h)
    (mix_par_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL hsh)
  intro j
  by_cases hj : j < kap k
  · exact hs j hj
  · push Not at hj
    rw [tdig_zero_of_ge hq hn₁ hj, tdig_zero_of_ge hq hn₂ hj,
      tdig_zero_of_ge hq hn₃ (le_trans hkap hj), tdig_zero_of_ge hq hn₄ (le_trans hkap hj)]
    ring

theorem mix_poly_four {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) :
    poly q (σ₁ * n₁) - poly q (σ₂ * n₂) = poly q (σ₃ * n₃) - poly q (σ₄ * n₄) := by
  have hq3 := three_le_q hq
  have hodd := q_odd hq
  have hs := mix_signed_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL hsh
  ext j
  simp only [coeff_sub, coeff_poly hq3 hodd, tdig_sign hq h₁, tdig_sign hq h₂, tdig_sign hq h₃,
    tdig_sign hq h₄]
  have := congrArg (Int.cast : ℤ → ZMod q) (hs j)
  push_cast at this ⊢
  exact this

theorem mix_int_four {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) :
    σ₁ * n₁ - σ₂ * n₂ = σ₃ * n₃ - σ₄ * n₄ := by
  have hs := mix_signed_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL hsh
  have hkap : kap l ≤ kap k := by unfold kap; omega
  have v3 : digitValue q (kap k) (tdig q n₃) = n₃ := by
    calc digitValue q (kap k) (tdig q n₃) = digitValue q (kap l) (tdig q n₃) := by
          unfold digitValue
          exact (sum_subset (range_subset_range.mpr hkap) fun j _ hj => by
            rw [tdig_zero_of_ge hq hn₃ (by simpa using hj)]; simp).symm
      _ = n₃ := digitValue_lab hq hn₃
  have v4 : digitValue q (kap k) (tdig q n₄) = n₄ := by
    calc digitValue q (kap k) (tdig q n₄) = digitValue q (kap l) (tdig q n₄) := by
          unfold digitValue
          exact (sum_subset (range_subset_range.mpr hkap) fun j _ hj => by
            rw [tdig_zero_of_ge hq hn₄ (by simpa using hj)]; simp).symm
      _ = n₄ := digitValue_lab hq hn₄
  rw [← digitValue_lab hq hn₁, ← digitValue_lab hq hn₂, ← v3, ← v4]
  unfold digitValue
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := hs j
  linear_combination this * (q : ℤ) ^ j

/-- At distinct levels the identifiers force each pair into one class. -/
theorem mix_class {L : ℕ} (hL : L < 3) (hsh : act k L = act l L) (hkl : l < k) :
    n₁ % q ^ tE (act k L) = n₂ % q ^ tE (act k L) ∧
      n₄ % q ^ tE (act k L) = n₃ % q ^ tE (act k L) := by
  have hk : k0s ≤ k := le_trans hl hlk
  have hcd : cd q (act k L) k n₁ + cd q (act k L) l n₄ =
      cd q (act k L) k n₂ + cd q (act k L) l n₃ := by
    have l3 := cd_lt hq hl (L := L) n₃
    have l4 := cd_lt hq hl (L := L) n₄
    rw [← hsh] at l3 l4
    refine sum_eq_of_digits (cd_lt hq hk _) (cd_lt hq hk _) l3 l4 fun o ho => ?_
    have := mix_testDig_four hq hl hlk hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ h hL hsh
      (o := tM (act k L) + tPi (act k L) + o) (by unfold tS; omega)
    unfold testDig at this
    have h1 : ¬ tM (act k L) + tPi (act k L) + o < tM (act k L) := by omega
    have h2 : ¬ tM (act k L) + tPi (act k L) + o < tM (act k L) + tPi (act k L) := by omega
    have h3 : tM (act k L) + tPi (act k L) + o - tM (act k L) - tPi (act k L) = o := by omega
    simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at this
    exact this
  unfold cd at hcd
  have i3 := idn_le hq hl (L := L) n₃
  have i4 := idn_le hq hl (L := L) n₄
  rw [← hsh] at i3 i4
  have hm := sidonCode_add_eq_add (idn_le hq hk n₁) i4 (idn_le hq hk n₂) i3 hcd
  have hQ : 0 < q ^ tE (act k L) := by have := q_pos hq; positivity
  have hBk := Bk_act_le hk (L := L)
  have hBl := Bk_act_le hl (L := L)
  rw [← hsh] at hBl
  have key : ∀ a b, idn q (act k L) k a = idn q (act k L) k b →
      a % q ^ tE (act k L) = b % q ^ tE (act k L) := by
    intro a b hab; unfold idn at hab; omega
  have key' : ∀ a b, idn q (act k L) l a = idn q (act k L) l b →
      a % q ^ tE (act k L) = b % q ^ tE (act k L) := by
    intro a b hab; unfold idn at hab; omega
  have hne : ∀ a b, idn q (act k L) k a ≠ idn q (act k L) l b := by
    intro a b hab
    unfold idn at hab
    have ha := Nat.mod_lt a hQ
    have hb := Nat.mod_lt b hQ
    have : (k - Bk (act k L)) * q ^ tE (act k L) ≥ (l - Bk (act k L) + 1) * q ^ tE (act k L) :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (l - Bk (act k L) + 1) * q ^ tE (act k L) =
        (l - Bk (act k L)) * q ^ tE (act k L) + q ^ tE (act k L) := by ring
    generalize (k - Bk (act k L)) * q ^ tE (act k L) = X at hab this
    generalize (l - Bk (act k L) + 1) * q ^ tE (act k L) = Z at this e
    generalize (l - Bk (act k L)) * q ^ tE (act k L) = Y at hab e
    generalize a % q ^ tE (act k L) = A at hab ha
    generalize b % q ^ tE (act k L) = B' at hab hb
    generalize q ^ tE (act k L) = Q0 at *
    omega
  rcases hm with ⟨a, b⟩ | ⟨a, -⟩
  · exact ⟨key _ _ a, key' _ _ b⟩
  · exact absurd a (hne _ _)

end Mixed

section Conclusion

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- **Exact separation between two close levels** (codes.md §4, distinct levels): for
`l < k` with `100 (k - l + 1) ≤ l`, a difference of endpoints of two distinct level-`k` rows
is never a difference of two level-`l` endpoints. -/
theorem close_cross_ne {k l : ℕ} (hl : k0s ≤ l) (hlt : l < k) (hc : 100 * (k - l + 1) ≤ l)
    (ωk : Om q k) (ωl : Om q l) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q l) (hn₄ : n₄ ∈ Lab q l)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₁₂ : n₁ ≠ n₂)
    (h : pt q ωk n₁ σ₁ - pt q ωk n₂ σ₂ = pt q ωl n₃ σ₃ - pt q ωl n₄ σ₄) : False := by
  have hk : k0s ≤ k := le_trans hl hlt.le
  have hs : pt q ωk n₁ σ₁ + pt q ωl n₄ σ₄ = pt q ωk n₂ σ₂ + pt q ωl n₃ σ₃ := by linarith
  obtain ⟨L, L', hL, hL', hLL, e, e'⟩ := two_shared hl hlt.le hc
  have cls := mix_class hq hl hlt.le hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs hL e hlt
  have hU := mix_poly_four hq hl hlt.le hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs hL e
  have hint := mix_int_four hq hl hlt.le hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs hL e
  have s12 := sign_class hq hk hn₁ cls.1 h₁ h₂
  have c34 : n₃ % q ^ tE (act l L) = n₄ % q ^ tE (act l L) := by rw [← e]; exact cls.2.symm
  have s34 := sign_class hq hl hn₃ c34 h₃ h₄
  rw [← e, ← hint] at s34
  by_cases hs12 : σ₁ = σ₂
  · have hs34 : σ₃ = σ₄ := s34.mpr (s12.mp hs12)
    set U₁ := poly q (σ₁ * n₁)
    set U₂ := poly q (σ₂ * n₂)
    set U₃ := poly q (σ₃ * n₃)
    set U₄ := poly q (σ₄ * n₄)
    have l₁ : lp q n₁ = σ₁ • U₁ := lp_eq_sign hq h₁ n₁
    have l₂ : lp q n₂ = σ₂ • U₂ := lp_eq_sign hq h₂ n₂
    have l₃ : lp q n₃ = σ₃ • U₃ := lp_eq_sign hq h₃ n₃
    have l₄ : lp q n₄ = σ₄ • U₄ := lp_eq_sign hq h₄ n₄
    have hDd : (U₁ - U₂).degree < (kap k : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt (degree_signed_lt hq hn₁ h₁) (degree_signed_lt hq hn₂ h₂))
    have kD : ∀ M, M < 3 → act k M = act l M → proj q (act k M) (U₁ - U₂) = 0 := by
      intro M hM eM
      have hsq := mix_sq_four hq hl hlt.le hc ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs hM eM
      rw [l₁, l₂, l₃, l₄] at hsq
      have b1 := Bk_act_le hk (L := M)
      have b2 := Bk_act_le hl (L := M)
      have b3 := lt_Bk_act_add_three hk (L := M)
      rw [← eM] at b2
      subst hs12 hs34
      exact proj_EE2 hq (act k M) k l b1 b2 b3 (by omega) _ _ h₁ h₃ (fun x => by omega)
        U₁ U₂ U₃ U₄ hU hsq
    have hD := eq_zero_of_letters hq hk hDd hL hL' hLL (kD L hL e) (kD L' hL' e')
    have := sign_eq_of_mul h₁ h₂ (lab_pos hq hn₁) (lab_pos hq hn₂)
      (poly_injective (three_le_q hq) (q_odd hq) (sub_eq_zero.mp hD))
    exact h₁₂ this.2
  · have hs34 : σ₃ ≠ σ₄ := fun x => hs12 (s12.mpr (s34.mp x))
    have e2 : σ₂ = -σ₁ := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all
    have e4 : σ₄ = -σ₃ := by
      rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> simp_all
    rw [e2, e4] at hint
    have m1 := (mem_Lab hq hn₁).1
    have m2 := (mem_Lab hq hn₂).1
    have m3 := (mem_Lab hq hn₃).2.1
    have m4 := (mem_Lab hq hn₄).2.1
    have hpw : (9 * q) ^ l ≤ (9 * q) ^ (k - 1) :=
      Nat.pow_le_pow_right (by have := q_pos hq; omega) (by omega)
    have hsz : n₃ + n₄ < n₁ + n₂ := by omega
    have hsz' : ((n₃ : ℤ) + n₄) < (n₁ : ℤ) + n₂ := by exact_mod_cast hsz
    have p3 : (0 : ℤ) < n₃ := by exact_mod_cast lab_pos hq hn₃
    have p4 : (0 : ℤ) < n₄ := by exact_mod_cast lab_pos hq hn₄
    rcases h₁ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> linarith

end Conclusion

end Erdos1194PerfectDifferences

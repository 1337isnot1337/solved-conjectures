import Conjectures.NemethSeberryShuAlternativePairing
import Conjectures.NemethSeberryShuRookCoefficients
import Conjectures.NemethSeberryShuRookContractionBound
import Conjectures.NemethSeberryShuRookCycleCount
import Conjectures.NemethSeberryShuRookRateBounds

/-! Comparing the finite rook expansion to its pairing contribution. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private def cyclePairSum (B : Matrix α α ℝ) (m a b : ℕ) : ℝ :=
  (∑ σ ∈ rookDerangementsByCycles m a, ∑ τ ∈ rookDerangementsByCycles m b,
    realPermSign σ * realPermSign τ * rookContraction B σ τ) / (m.factorial : ℝ)

private theorem card_cycleType_le_half {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i, σ i ≠ i) : σ.cycleType.card ≤ m / 2 :=
  rookDerangementsByCycles_cycles_le (mem_rookDerangementsByCycles.mpr ⟨hσ, rfl⟩)

private theorem rookCoefficient_eq_sum_cyclePairSum (B : Matrix α α ℝ) (m : ℕ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) :
    rookCoefficient B m = ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), cyclePairSum B m a b := by
  classical
  rw [rookCoefficient_eq_sum_ite_injective, injective_rook_sum_eq_contractions]
  simp only [cyclePairSum, ← sum_div]
  congr 1
  let d := univ.filter fun σ : Equiv.Perm (Fin m) => ∀ i, σ i ≠ i
  let w (σ τ : Equiv.Perm (Fin m)) :=
    realPermSign σ * realPermSign τ * rookContraction B σ τ
  change (∑ σ, ∑ τ, w σ τ) = _
  have hgood : ∀ σ ∈ d, σ.cycleType.card ∈ range (m+1) := by
    intro σ hσ
    have h := card_cycleType_le_half (mem_filter.mp hσ).2
    exact mem_range.mpr (by omega)
  have hfiber (a : ℕ) : d.filter (fun σ => σ.cycleType.card = a) = rookDerangementsByCycles m a := by
    ext σ
    simp [d]
  have houter : (∑ σ, ∑ τ, w σ τ) = ∑ σ ∈ d, ∑ τ, w σ τ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro σ _ hσ
    have hbad : ¬ ∀ i, σ i ≠ i := by simpa [d] using hσ
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    apply sum_eq_zero
    intro τ _
    simp [w, rookContraction_eq_zero_of_left_fixed B hcol σ τ (not_not.mp hi)]
  rw [houter]
  have hinner (σ : Equiv.Perm (Fin m)) : (∑ τ, w σ τ) = ∑ τ ∈ d, w σ τ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro τ _ hτ
    have hbad : ¬ ∀ i, τ i ≠ i := by simpa [d] using hτ
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    simp [w, rookContraction_eq_zero_of_right_fixed B hrow σ τ (not_not.mp hi)]
  simp_rw [hinner]
  rw [← sum_fiberwise_of_maps_to hgood (fun σ => ∑ τ ∈ d, w σ τ)]
  apply sum_congr rfl
  intro a _
  rw [hfiber]
  simp_rw [← sum_fiberwise_of_maps_to hgood (w _), hfiber]
  exact sum_comm

private theorem abs_realPermSign {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    |realPermSign σ| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [realPermSign, hs]

private theorem cycle_pair_abs_le (B : Matrix α α ℝ) (m a b : ℕ)
    (hn : 0 < Fintype.card α)
    (hentry : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096)
    (hcol : ∀ j, ∑ i, |B i j| ≤ 1 / 4096) :
    |cyclePairSum B m a b| ≤
      4 ^ m * ((m : ℝ) / Fintype.card α) ^ (m - a - b) * (1/64 : ℝ) ^ (a+b) := by
  let n := Fintype.card α
  let l := (1/64 : ℝ) ^ (a+b) / (n : ℝ) ^ (m-a-b)
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have hsum : |∑ σ ∈ rookDerangementsByCycles m a, ∑ τ ∈ rookDerangementsByCycles m b,
        realPermSign σ * realPermSign τ * rookContraction B σ τ| ≤
      ((rookDerangementsByCycles m a).card : ℝ) * (rookDerangementsByCycles m b).card * l := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro σ hσ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro τ hτ
    rcases mem_rookDerangementsByCycles.mp hσ with ⟨hσf, hσc⟩
    rcases mem_rookDerangementsByCycles.mp hτ with ⟨hτf, hτc⟩
    have h := abs_rookContraction_le B σ τ hσf hτf hn (η := 1/64)
      (by norm_num) (by norm_num) hentry
      (by simpa only [show (1/64 : ℝ)^2 = 1/4096 by norm_num] using hrow)
      (by simpa only [show (1/64 : ℝ)^2 = 1/4096 by norm_num] using hcol)
    simpa only [abs_mul, abs_realPermSign, one_mul, hσc, hτc, l, n, Nat.sub_sub, Fintype.card_fin] using h
  rw [cyclePairSum, abs_div, abs_of_pos hfac]
  calc
    _ ≤ (((rookDerangementsByCycles m a).card : ℝ) *
          (rookDerangementsByCycles m b).card * l) / m.factorial :=
      div_le_div_of_nonneg_right hsum hfac.le
    _ = (((rookDerangementsByCycles m a).card : ℝ) *
          (rookDerangementsByCycles m b).card / m.factorial) * l := by ring
    _ ≤ (4 ^ m * (m : ℝ) ^ (m-a-b)) * l :=
      mul_le_mul_of_nonneg_right (rookDerangementsByCycles_pair_card_div_le m a b) (by positivity)
    _ = _ := by dsimp [l, n]; rw [div_pow]; ring

private theorem pairing_iff_maximal_cycles {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i, σ i ≠ i) :
    Function.Involutive σ ↔ 2 * σ.cycleType.card = m := by
  have hsum : σ.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, show σ.support = univ from by
      ext i
      simp [Equiv.Perm.mem_support, hσ i], card_univ, Fintype.card_fin]
  have hp : σ ^ 2 = 1 ↔ Function.Involutive σ := by
    rw [pow_two]
    constructor
    · intro h i
      exact congrArg (fun g : Equiv.Perm (Fin m) => g i) h
    · intro h
      apply Equiv.ext
      intro i
      exact h i
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← hp, Equiv.Perm.pow_prime_eq_one_iff]
  constructor
  · intro h
    have hr : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
      Multiset.eq_replicate.mpr ⟨rfl, h⟩
    conv at hsum => lhs; rw [hr]
    simpa [mul_comm] using hsum
  · intro h z hz
    have he := Multiset.cons_erase hz
    have hl : (σ.cycleType.erase z).card • (2 : ℕ) ≤ (σ.cycleType.erase z).sum :=
      Multiset.card_nsmul_le_sum (fun t ht => Equiv.Perm.two_le_of_mem_cycleType
        (Multiset.mem_of_mem_erase ht))
    have hh : z + (σ.cycleType.erase z).sum = m := by rw [← Multiset.sum_cons, he, hsum]
    have hc : (σ.cycleType.erase z).card + 1 = σ.cycleType.card := by
      rw [← Multiset.card_cons, he]
    have hl' : 2 * (σ.cycleType.erase z).card ≤ (σ.cycleType.erase z).sum := by
      simpa only [nsmul_eq_mul, Nat.cast_id, mul_comm] using hl
    have hz₂ := Equiv.Perm.two_le_of_mem_cycleType hz
    omega

private theorem maximal_group_sign_product {m a b : ℕ} {σ τ : Equiv.Perm (Fin m)}
    (hσ : σ ∈ rookDerangementsByCycles m a) (hτ : τ ∈ rookDerangementsByCycles m b)
    (hab : a+b=m) : realPermSign σ * realPermSign τ = 1 := by
  have hσb := rookDerangementsByCycles_cycles_le hσ
  have hτb := rookDerangementsByCycles_cycles_le hτ
  rcases mem_rookDerangementsByCycles.mp hσ with ⟨hσf, hσc⟩
  rcases mem_rookDerangementsByCycles.mp hτ with ⟨hτf, hτc⟩
  have hsum (g : Equiv.Perm (Fin m)) (hg : ∀ i, g i ≠ i) : g.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, show g.support = univ from by
      ext i
      simp [Equiv.Perm.mem_support, hg i], card_univ, Fintype.card_fin]
  have hs : σ.sign = τ.sign := by
    rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sign_of_cycleType, hsum σ hσf,
      hsum τ hτf, hσc, hτc, show a=b by omega]
  rw [show realPermSign σ = realPermSign τ by unfold realPermSign; rw [hs]]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;> simp [realPermSign, ht]

private theorem cyclePairSum_eq_zero_of_large {B : Matrix α α ℝ} {m a b : ℕ}
    (h : m / 2 < a ∨ m / 2 < b) : cyclePairSum B m a b = 0 := by
  have hempty (c) (hc : m / 2 < c) : rookDerangementsByCycles m c = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun σ hin =>
      (not_le_of_gt hc) (rookDerangementsByCycles_cycles_le hin))
  rcases h with ha | hb
  · simp [cyclePairSum, hempty a ha]
  · simp [cyclePairSum, hempty b hb]

private theorem pairingCoefficient_odd {B : Matrix α α ℝ} {m : ℕ} (hm : 2 * (m / 2) ≠ m) :
    pairingRookCoefficient B m = 0 := by
  unfold pairingRookCoefficient
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro σ _
  have hc := (pairing_iff_maximal_cycles σ.2.2).1 σ.2.1
  exact (hm (by omega)).elim

private theorem pairingCoefficient_even {B : Matrix α α ℝ} {m : ℕ} (hm : 2 * (m / 2) = m) :
    pairingRookCoefficient B m = cyclePairSum B m (m / 2) (m / 2) := by
  classical
  have hgroup (σ : Equiv.Perm (Fin m)) :
      σ ∈ rookDerangementsByCycles m (m / 2) ↔
        Function.Involutive σ ∧ ∀ i, σ i ≠ i := by
    rw [mem_rookDerangementsByCycles]
    constructor
    · rintro ⟨hf, hc⟩
      exact ⟨(pairing_iff_maximal_cycles hf).2 (by omega), hf⟩
    · rintro ⟨hi, hf⟩
      have hc := (pairing_iff_maximal_cycles hf).1 hi
      exact ⟨hf, by omega⟩
  let e : RookPairing (Fin m) ≃ ↥(rookDerangementsByCycles m (m/2)) := {
    toFun := fun σ => ⟨σ.1, (hgroup σ.1).mpr σ.2⟩
    invFun := fun σ => show RookPairing (Fin m) from
      ⟨σ.1, (hgroup σ.1).mp σ.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hs (f : Equiv.Perm (Fin m) → ℝ) :
      (∑ σ : RookPairing (Fin m), f σ.1) = ∑ σ ∈ rookDerangementsByCycles m (m/2), f σ := by
    calc
      _ = ∑ σ : ↥(rookDerangementsByCycles m (m/2)), f σ.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by exact sum_attach _ _
  unfold pairingRookCoefficient cyclePairSum
  congr 1
  calc
    _ = ∑ σ ∈ rookDerangementsByCycles m (m / 2),
        ∑ τ ∈ rookDerangementsByCycles m (m / 2), rookContraction B σ τ := by
      rw [hs (fun σ => ∑ τ : RookPairing (Fin m), rookContraction B σ τ.1)]
      apply sum_congr rfl
      intro σ _
      exact hs (rookContraction B σ)
    _ = _ := by
      apply sum_congr rfl
      intro σ hσ
      apply sum_congr rfl
      intro τ hτ
      rw [maximal_group_sign_product hσ hτ (by omega), one_mul]

/-- Uniform geometric bound for the leading coefficient at every degree. -/
theorem abs_pairingRookCoefficient_le (B : Matrix α α ℝ) (m : ℕ)
    (hn : 0 < Fintype.card α)
    (hentry : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096)
    (hcol : ∀ j, ∑ i, |B i j| ≤ 1 / 4096) :
    |pairingRookCoefficient B m| ≤ (1 / 16 : ℝ) ^ m := by
  by_cases hm : 2 * (m / 2) = m
  · rw [pairingCoefficient_even hm]
    have h := cycle_pair_abs_le B m (m/2) (m/2) hn hentry hrow hcol
    have hs : m - m / 2 - m / 2 = 0 := by omega
    rw [hs, pow_zero, mul_one, show m/2 + m/2 = m by omega, ← mul_pow] at h
    norm_num at h ⊢
    exact h
  · rw [pairingCoefficient_odd hm, abs_zero]
    positivity

/-- The positive-defect groups contribute at most the stated majorant. -/
theorem abs_rookCoefficient_sub_pairing_le (B : Matrix α α ℝ) (m : ℕ)
    (hn : 0 < Fintype.card α) (hm : m ≤ Fintype.card α / 64)
    (hentry : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096)
    (hcol : ∀ j, ∑ i, |B i j| ≤ 1 / 4096)
    (hr0 : ∀ i, ∑ j, B i j = 0) (hc0 : ∀ j, ∑ i, B i j = 0) :
    |rookCoefficient B m - pairingRookCoefficient B m| ≤
      ((m : ℝ) + 1) ^ 2 * (64 * ((m : ℝ) / Fintype.card α) * (1 / 16 : ℝ) ^ m) := by
  let c := 64 * ((m : ℝ) / Fintype.card α) * (1 / 16 : ℝ) ^ m
  have hpair : pairingRookCoefficient B m =
      ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
        if a+b=m then cyclePairSum B m a b else 0 := by
    by_cases he : 2*(m/2)=m
    · rw [pairingCoefficient_even he]
      symm
      rw [sum_eq_single (m/2)]
      · rw [sum_eq_single (m/2), ite_eq_left (by omega)]
        · intro b _ hb
          rw [ite_eq_right (by omega)]
        · intro hm
          exact (hm (mem_range.mpr (by omega))).elim
      · intro a _ ha
        apply sum_eq_zero
        intro b _
        by_cases hb : a+b=m
        · rw [ite_eq_left hb, cyclePairSum_eq_zero_of_large (by omega)]
        · rw [ite_eq_right hb]
      · intro hm
        exact (hm (mem_range.mpr (by omega))).elim
    · rw [pairingCoefficient_odd he]
      symm
      apply sum_eq_zero
      intro a _
      apply sum_eq_zero
      intro b _
      by_cases hab : a+b=m
      · rw [ite_eq_left hab, cyclePairSum_eq_zero_of_large (by omega)]
      · rw [ite_eq_right hab]
  rw [rookCoefficient_eq_sum_cyclePairSum B m hr0 hc0, hpair, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have ht (a b : ℕ) :
      |cyclePairSum B m a b - if a+b=m then cyclePairSum B m a b else 0| ≤ c := by
    by_cases hab : a+b=m
    · rw [ite_eq_left hab, sub_self, abs_zero]
      dsimp [c]
      positivity
    rw [ite_eq_right hab, sub_zero]
    by_cases hl : m/2 < a ∨ m/2 < b
    · rw [cyclePairSum_eq_zero_of_large hl, abs_zero]
      dsimp [c]
      positivity
    have h := cycle_pair_abs_le B m a b hn hentry hrow hcol
    have hd : 1 ≤ m - a - b := by omega
    have hdm : m-a-b ≤ m := by omega
    have hs : m - (m-a-b) = a+b := by omega
    exact h.trans (by simpa only [c, hs] using rook_defect_term_le hn hm hd hdm)
  calc
    _ ≤ ∑ a ∈ range (m+1), ∑ b ∈ range (m+1), c := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro a _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun b _ => ht a b))
    _ = _ := by simp [c, nsmul_eq_mul]; ring


end

end NemethSeberryShu

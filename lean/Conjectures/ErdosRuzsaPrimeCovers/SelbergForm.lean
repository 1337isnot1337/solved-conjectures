import Conjectures.ErdosRuzsaPrimeCovers.Selberg

/-!
# Selberg's weights and the value of the quadratic form

For a finite set `Q` of primes and `Y > 1` let `𝒟` be the subsets `S ⊆ Q` with `d(S) < Y`,
`G = ∑_{S ∈ 𝒟} 1/φ(S)` and
`λ_S = μ(S) d(S) / G · ∑_{T ∈ 𝒟, S ⊆ T} 1/φ(T)`.
Then `λ_∅ = 1` and `∑_{S,T ∈ 𝒟} λ_S λ_T / d(S ∪ T) = 1/G` (`form_eq`), by diagonalising the
form with `d(S ∩ T) = ∑_{R ⊆ S ∩ T} φ(R)`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The family `𝒟` of subsets of `Q` with product below `Y`. -/
noncomputable def Dset (Q : Finset ℕ) (Y : ℝ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => dS S < Y)

/-- `G = ∑_{S ∈ 𝒟} 1/φ(S)`. -/
noncomputable def Gsum (Q : Finset ℕ) (Y : ℝ) : ℝ := ∑ S ∈ Dset Q Y, 1 / phiS S

/-- Selberg's weights. -/
noncomputable def lam (Q : Finset ℕ) (Y : ℝ) (S : Finset ℕ) : ℝ :=
  (-1) ^ S.card * dS S / Gsum Q Y * ∑ T ∈ (Dset Q Y).filter (S ⊆ ·), 1 / phiS T

theorem dS_mono {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ q ∈ T, q.Prime) : dS S ≤ dS T := by
  unfold dS
  rw [← prod_sdiff hST]
  apply le_mul_of_one_le_left
  · exact prod_nonneg fun q _ => Nat.cast_nonneg q
  · exact one_le_prod₀ fun q hq => by
      exact_mod_cast (hT q (mem_sdiff.1 hq).1).one_lt.le

theorem mem_Dset_of_subset {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {Y : ℝ} {S T : Finset ℕ}
    (hT : T ∈ Dset Q Y) (hST : S ⊆ T) : S ∈ Dset Q Y := by
  unfold Dset at *
  rw [mem_filter, mem_powerset] at *
  exact ⟨hST.trans hT.1, lt_of_le_of_lt (dS_mono hST fun q hq => hQ q (hT.1 hq)) hT.2⟩

theorem empty_mem_Dset (Q : Finset ℕ) {Y : ℝ} (hY : 1 < Y) : ∅ ∈ Dset Q Y := by
  unfold Dset dS; simp [hY]

theorem one_le_Gsum (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {Y : ℝ} (hY : 1 < Y) :
    1 ≤ Gsum Q Y := by
  unfold Gsum
  have h := single_le_sum (f := fun S => 1 / phiS S)
    (fun S hS => by
      have : ∀ q ∈ S, q.Prime := fun q hq =>
        hQ q (mem_powerset.1 (mem_filter.1 hS).1 hq)
      exact (one_div_pos.2 (phiS_pos this)).le) (empty_mem_Dset Q hY)
  simpa [phiS] using h

theorem lam_empty (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {Y : ℝ} (hY : 1 < Y) :
    lam Q Y ∅ = 1 := by
  have hG := one_le_Gsum Q hQ hY
  unfold lam
  simp only [card_empty, pow_zero, dS, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  rw [← Gsum]; field_simp

theorem dS_eq_sum_phiS (U : Finset ℕ) : dS U = ∑ R ∈ U.powerset, phiS R := by
  unfold dS phiS
  have := prod_add (fun q : ℕ => (q : ℝ) - 1) (fun _ => (1 : ℝ)) U
  simp only [sub_add_cancel, prod_const_one, mul_one] at this
  exact this

theorem one_div_dS_union {S T : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (hT : ∀ q ∈ T, q.Prime) :
    1 / dS (S ∪ T) = 1 / (dS S * dS T) * ∑ R ∈ (S ∩ T).powerset, phiS R := by
  rw [← dS_eq_sum_phiS]
  have hu : dS (S ∪ T) * dS (S ∩ T) = dS S * dS T := by
    unfold dS; exact prod_union_inter
  have h1 := dS_pos hS
  have h2 := dS_pos hT
  have hUT : ∀ q ∈ S ∪ T, q.Prime := fun q hq => by
    rcases mem_union.1 hq with h | h
    · exact hS q h
    · exact hT q h
  have h3 := dS_pos hUT
  field_simp
  linarith [hu]

/-- The alternating sum over the interval `[R, T]` of the subset lattice. -/
theorem alt_sum {R T : Finset ℕ} (hRT : R ⊆ T) :
    ∑ S ∈ T.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ S.card = if R = T then (-1) ^ R.card else 0 := by
  have himage : T.powerset.filter (R ⊆ ·) = (T \ R).powerset.image (R ∪ ·) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hST, hRS⟩
      refine ⟨S \ R, sdiff_subset_sdiff hST le_rfl, ?_⟩
      exact union_sdiff_of_subset hRS
    · rintro ⟨S', hS', rfl⟩
      refine ⟨union_subset hRT (hS'.trans sdiff_subset), subset_union_left⟩
  rw [himage, sum_image]
  · have : ∀ S' ∈ (T \ R).powerset, (-1 : ℝ) ^ (R ∪ S').card =
        (-1) ^ R.card * (-1) ^ S'.card := by
      intro S' hS'
      rw [card_union_of_disjoint, pow_add]
      exact disjoint_of_subset_right (mem_powerset.1 hS') disjoint_sdiff
    rw [sum_congr rfl this, ← mul_sum]
    have h2 : ∑ S' ∈ (T \ R).powerset, (-1 : ℝ) ^ S'.card =
        ((∑ S' ∈ (T \ R).powerset, (-1 : ℤ) ^ S'.card : ℤ) : ℝ) := by push_cast; rfl
    rw [h2, sum_powerset_neg_one_pow_card]
    by_cases h : R = T
    · subst h; simp
    · have : T \ R ≠ ∅ := by
        intro h'
        exact h (le_antisymm hRT (sdiff_eq_empty_iff_subset.1 h'))
      simp [h, this]
  · intro S1 h1 S2 h2 heq
    have d1 := disjoint_of_subset_right (mem_powerset.1 h1) (disjoint_sdiff (s := R) (t := T))
    have d2 := disjoint_of_subset_right (mem_powerset.1 h2) (disjoint_sdiff (s := R) (t := T))
    simp only at heq
    have e1 : (R ∪ S1) \ R = S1 := by rw [union_sdiff_left]; exact d1.sdiff_eq_right
    have e2 : (R ∪ S2) \ R = S2 := by rw [union_sdiff_left]; exact d2.sdiff_eq_right
    rw [← e1, ← e2, heq]

/-- The values `u_R = ∑_{S ∈ 𝒟, R ⊆ S} λ_S / d(S)`. -/
theorem u_eq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (Y : ℝ) (R : Finset ℕ) :
    ∑ S ∈ (Dset Q Y).filter (R ⊆ ·), lam Q Y S / dS S =
      if R ∈ Dset Q Y then (-1) ^ R.card / (Gsum Q Y * phiS R) else 0 := by
  classical
  set D := Dset Q Y
  set G := Gsum Q Y
  have hDprime : ∀ S ∈ D, ∀ q ∈ S, q.Prime := fun S hS q hq =>
    hQ q (mem_powerset.1 (mem_filter.1 hS).1 hq)
  have step1 : ∀ S ∈ D.filter (R ⊆ ·), lam Q Y S / dS S =
      (-1) ^ S.card / G * ∑ T ∈ D.filter (S ⊆ ·), 1 / phiS T := by
    intro S hS
    have := dS_pos (hDprime S (mem_filter.1 hS).1)
    unfold lam; field_simp; rfl
  rw [sum_congr rfl step1]
  -- swap the sums
  have step2 : ∑ S ∈ D.filter (R ⊆ ·), (-1 : ℝ) ^ S.card / G * ∑ T ∈ D.filter (S ⊆ ·), 1 / phiS T
      = ∑ T ∈ D, 1 / phiS T / G *
          ∑ S ∈ D.filter (fun S => R ⊆ S ∧ S ⊆ T), (-1 : ℝ) ^ S.card := by
    calc ∑ S ∈ D.filter (R ⊆ ·), (-1 : ℝ) ^ S.card / G * ∑ T ∈ D.filter (S ⊆ ·), 1 / phiS T
        = ∑ S ∈ D, ∑ T ∈ D,
            (if R ⊆ S ∧ S ⊆ T then (-1 : ℝ) ^ S.card / G * (1 / phiS T) else 0) := by
          rw [sum_filter]; apply sum_congr rfl; intro S _
          by_cases h1 : R ⊆ S
          · simp only [h1, true_and, ↓reduceIte]
            rw [sum_filter, mul_sum]; apply sum_congr rfl; intro T _
            by_cases h2 : S ⊆ T <;> simp [h2]
          · simp [h1]
      _ = ∑ T ∈ D, ∑ S ∈ D,
            (if R ⊆ S ∧ S ⊆ T then (-1 : ℝ) ^ S.card / G * (1 / phiS T) else 0) := sum_comm
      _ = _ := by
          apply sum_congr rfl; intro T _
          rw [sum_filter, mul_sum]; apply sum_congr rfl; intro S _
          by_cases h : R ⊆ S ∧ S ⊆ T
          · have hc : (R ⊆ S ∧ S ⊆ T) = True := eq_true h
            simp only [hc, ↓reduceIte]; ring
          · simp [h]
  rw [step2]
  have step3 : ∀ T ∈ D, 1 / phiS T / G *
      ∑ S ∈ D.filter (fun S => R ⊆ S ∧ S ⊆ T), (-1 : ℝ) ^ S.card =
        if R = T then (-1) ^ R.card / (G * phiS R) else 0 := by
    intro T hT
    by_cases hRT : R ⊆ T
    · have hfilt : D.filter (fun S => R ⊆ S ∧ S ⊆ T) = T.powerset.filter (R ⊆ ·) := by
        ext S
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨mem_Dset_of_subset hQ hT h2, h1, h2⟩
      rw [hfilt, alt_sum hRT]
      by_cases h : R = T
      · subst h; simp only [eq_self, ↓reduceIte]; field_simp
      · simp [h]
    · have : D.filter (fun S => R ⊆ S ∧ S ⊆ T) = ∅ := by
        apply filter_eq_empty_iff.2
        rintro S _ ⟨h1, h2⟩; exact hRT (h1.trans h2)
      have hne : R ≠ T := fun h => hRT (h ▸ subset_refl _)
      simp [this, hne]
  rw [sum_congr rfl step3, sum_ite_eq]

/-- **The Selberg form equals `1/G`.** -/
theorem form_eq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {Y : ℝ} (hY : 1 < Y) :
    ∑ S ∈ Dset Q Y, ∑ T ∈ Dset Q Y, lam Q Y S * lam Q Y T / dS (S ∪ T) = 1 / Gsum Q Y := by
  classical
  set D := Dset Q Y
  set G := Gsum Q Y
  have hG := one_le_Gsum Q hQ hY
  have hDsub : ∀ S ∈ D, S ⊆ Q := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hDprime : ∀ S ∈ D, ∀ q ∈ S, q.Prime := fun S hS q hq => hQ q (hDsub S hS hq)
  set u : Finset ℕ → ℝ := fun R => ∑ S ∈ D.filter (R ⊆ ·), lam Q Y S / dS S
  have h1 : ∑ S ∈ D, ∑ T ∈ D, lam Q Y S * lam Q Y T / dS (S ∪ T) =
      ∑ R ∈ Q.powerset, phiS R * u R ^ 2 := by
    calc ∑ S ∈ D, ∑ T ∈ D, lam Q Y S * lam Q Y T / dS (S ∪ T)
        = ∑ S ∈ D, ∑ T ∈ D, ∑ R ∈ Q.powerset,
            (if R ⊆ S ∧ R ⊆ T then phiS R else 0) * (lam Q Y S / dS S) *
              (lam Q Y T / dS T) := by
          apply sum_congr rfl; intro S hS
          apply sum_congr rfl; intro T hT
          rw [div_eq_mul_one_div, one_div_dS_union (hDprime S hS) (hDprime T hT)]
          have hfilt : (S ∩ T).powerset = Q.powerset.filter (fun R => R ⊆ S ∧ R ⊆ T) := by
            ext R; simp only [mem_powerset, mem_filter, subset_inter_iff]
            constructor
            · intro h; exact ⟨h.1.trans (hDsub S hS), h⟩
            · intro h; exact h.2
          rw [hfilt, sum_filter, mul_sum, mul_sum]
          apply sum_congr rfl; intro R _
          have := dS_pos (hDprime S hS); have := dS_pos (hDprime T hT)
          by_cases h : R ⊆ S ∧ R ⊆ T
          · have hc : (R ⊆ S ∧ R ⊆ T) = True := eq_true h
            simp only [hc, ↓reduceIte]; field_simp
          · simp [h]
      _ = ∑ S ∈ D, ∑ R ∈ Q.powerset, ∑ T ∈ D,
            (if R ⊆ S ∧ R ⊆ T then phiS R else 0) * (lam Q Y S / dS S) *
              (lam Q Y T / dS T) := by
          apply sum_congr rfl; intro S _; exact sum_comm
      _ = ∑ R ∈ Q.powerset, ∑ S ∈ D, ∑ T ∈ D,
            (if R ⊆ S ∧ R ⊆ T then phiS R else 0) * (lam Q Y S / dS S) *
              (lam Q Y T / dS T) := sum_comm
      _ = ∑ R ∈ Q.powerset, phiS R * u R ^ 2 := by
          apply sum_congr rfl; intro R _
          have hu2 : u R ^ 2 = ∑ S ∈ D, ∑ T ∈ D, (if R ⊆ S then lam Q Y S / dS S else 0) *
              (if R ⊆ T then lam Q Y T / dS T else 0) := by
            simp only [u, sq, sum_filter]; rw [sum_mul_sum]
          rw [hu2, mul_sum]
          apply sum_congr rfl; intro S _
          rw [mul_sum]
          apply sum_congr rfl; intro T _
          by_cases h1 : R ⊆ S <;> by_cases h2 : R ⊆ T <;> simp [h1, h2, mul_assoc]
  rw [h1]
  have h2 : ∀ R ∈ Q.powerset, phiS R * u R ^ 2 =
      if R ∈ D then 1 / (G ^ 2 * phiS R) else 0 := by
    intro R hR
    simp only [u]
    rw [u_eq Q hQ Y R]
    by_cases h : R ∈ D
    · have hp := phiS_pos (hDprime R h)
      have h' : R ∈ Dset Q Y := h
      simp only [h', h, ↓reduceIte]
      have hG0 : Gsum Q Y ≠ 0 := by linarith
      have hsq : ((-1 : ℝ) ^ R.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [div_pow, hsq]
      field_simp
      exact (div_self (pow_ne_zero 2 hG0)).symm
    · have h' : R ∉ Dset Q Y := h
      simp [h', h]
  rw [sum_congr rfl h2, ← sum_filter]
  have hfilt : Q.powerset.filter (· ∈ D) = D := by
    ext R; simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(mem_filter.1 h).1, h⟩
  rw [hfilt]
  have : ∀ R ∈ D, 1 / (G ^ 2 * phiS R) = 1 / G ^ 2 * (1 / phiS R) := by
    intro R _; field_simp
  rw [sum_congr rfl this, ← mul_sum]
  change 1 / G ^ 2 * G = 1 / G
  have hG0 : G ≠ 0 := by linarith
  field_simp

end ErdosRuzsaPrimeCovers

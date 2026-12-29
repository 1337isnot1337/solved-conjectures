import Conjectures.UnitriangularCliques.Tangents

/-!
# The interpolating curve and a component of odd multiplicity
-/

namespace UnitriangularCliques

open Finset Polynomial

open scoped Polynomial.Bivariate

/-! ### A monic irreducible factor of odd multiplicity -/

section Odd

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

theorem exists_monic_irreducible_factor {P : R[X]} (hP : P.Monic) (hd : P.natDegree ≠ 0) :
    ∃ F : R[X], F.Monic ∧ Irreducible F ∧ F ∣ P := by
  have hu : ¬ IsUnit P := fun h => hd (natDegree_eq_zero_of_isUnit h)
  obtain ⟨F, hF, G, hG⟩ := WfDvdMonoid.exists_irreducible_factor hu hP.ne_zero
  have hl : F.leadingCoeff * G.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hG]; exact hP
  have hl' : IsUnit (C G.leadingCoeff : R[X]) :=
    (IsUnit.of_mul_eq_one_right _ hl).map C
  refine ⟨F * C G.leadingCoeff, ?_, (irreducible_mul_isUnit hl').2 hF, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hl]
  · rw [(associated_mul_unit_left F _ hl').dvd_iff_dvd_left, hG]
    exact dvd_mul_right _ _

/-- A monic polynomial is a square or has a monic irreducible factor of odd multiplicity. -/
theorem exists_odd_factor (n : ℕ) (P : R[X]) (hP : P.Monic) (hn : P.natDegree = n) :
    (∃ s : R[X], P = s ^ 2) ∨ ∃ (F G : R[X]) (e : ℕ), F.Monic ∧ G.Monic ∧ Irreducible F ∧
      Odd e ∧ P = F ^ e * G ∧ ¬ F ∣ G := by
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hd : P.natDegree = 0
    · left
      exact ⟨1, by rw [one_pow]; exact hP.natDegree_eq_zero.1 hd⟩
    obtain ⟨F, hF, hFi, hFP⟩ := exists_monic_irreducible_factor hP hd
    have hfin : FiniteMultiplicity F P := FiniteMultiplicity.of_not_isUnit hFi.not_isUnit hP.ne_zero
    obtain ⟨G, hG, hFG⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    set e := multiplicity F P
    have hGm : G.Monic := (hF.pow e).of_mul_monic_left (hG ▸ hP)
    rcases Nat.even_or_odd e with he | he
    · have he0 : e ≠ 0 := by
        intro h0
        rw [h0, pow_zero, one_mul] at hG
        exact hFG (hG ▸ hFP)
      have hFd : 0 < F.natDegree := hF.natDegree_pos_of_not_isUnit hFi.not_isUnit
      have hdeg : G.natDegree < n := by
        have := congrArg natDegree hG
        rw [hn, (hF.pow e).natDegree_mul hGm, hF.natDegree_pow] at this
        have := Nat.mul_pos (Nat.pos_of_ne_zero he0) hFd
        omega
      obtain ⟨j, hj⟩ := he
      rcases ih _ hdeg G hGm rfl with ⟨s, hs⟩ | ⟨F', G', e', h1, h2, h3, h4, h5, h6⟩
      · left
        exact ⟨F ^ j * s, by rw [hG, hs, hj]; ring⟩
      · right
        refine ⟨F', G' * F ^ e, e', h1, h2.mul (hF.pow e), h3, h4, by rw [hG, h5]; ring, ?_⟩
        intro hdvd
        rcases h3.prime.dvd_or_dvd hdvd with h | h
        · exact h6 h
        · have h7 : F ∣ F' := h3.dvd_symm hFi (h3.prime.dvd_of_dvd_pow h)
          apply hFG
          rw [h5]
          exact (h7.trans (dvd_pow_self F' h4.pos.ne')).mul_right G'
    · right
      exact ⟨F, G, e, hF, hGm, hFi, he, hG, hFG⟩

end Odd

/-! ### The curve -/

section Curve

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {S A : Finset (k × k)} {t : ℕ}

theorem monic_missPoly (S : Finset (k × k)) : (missPoly S).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_missPoly (h₁ : Set.InjOn Prod.fst (S : Set (k × k)))
    (ht : S.card + t = Fintype.card k) : (missPoly S).natDegree = t := by
  rw [missPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
  rw [card_compl, card_image_of_injOn h₁]
  omega

/-- The product of the linear factors of the tangents. -/
noncomputable def tangProd (S : Finset (k × k)) (b : k × k) : k[X] := ∏ τ ∈ tang S b, (X - C τ)

theorem monic_tangProd (S : Finset (k × k)) (b : k × k) : (tangProd S b).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_tangProd (S : Finset (k × k)) (b : k × k) :
    (tangProd S b).natDegree = (tang S b).card := by
  rw [tangProd, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem tangPoly_eq (b : k × k) : tangPoly S b = C ((missPoly S).eval b.1) * tangProd S b := rfl

omit [Fintype k] [DecidableEq k] in
theorem Simple.mono {S T : Finset (k × k)} {b : k × k} (h : Simple S b) (hT : T ⊆ S) :
    Simple T b := fun s hs s' hs' => h s (hT hs) s' (hT hs')

theorem slp_notMem_tang {b c : k × k} (hc : c ∈ S) (hbc : c ≠ b) : slp b c ∉ tang S b := by
  rw [tang, mem_compl, not_not]
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨hbc, hc⟩))

theorem tangPoly_eval_ne_zero (h₁ : Set.InjOn Prod.fst (S : Set (k × k))) {b : k × k}
    (hb : b ∈ S) {x : k} (hx : x ∉ tang S b) : (tangPoly S b).eval x ≠ 0 := by
  rw [eval_tangPoly]
  exact mul_ne_zero (missPoly_eval_ne_zero h₁ hb)
    (prod_ne_zero_iff.2 fun τ hτ => sub_ne_zero.2 fun e => hx (e ▸ hτ))

/-- The squares of the tangent polynomials are interpolated by one curve of degree `2t`, monic in
the second variable. -/
theorem exists_curve (h₁ : Set.InjOn Prod.fst (S : Set (k × k)))
    (h₂ : Set.InjOn Prod.snd (S : Set (k × k))) (ht : S.card + t = Fintype.card k) (hA : A ⊆ S)
    (hs : ∀ b ∈ A, Simple S b) (hAt : 2 * t < A.card) :
    ∃ h : k[X][Y], h.Monic ∧ h.natDegree = 2 * t ∧ Bivariate.WeightedDegreeLE 1 (2 * t) h ∧
      ∀ b ∈ A, h.eval (pencil b) = tangPoly S b ^ 2 := by
  have h₁A : Set.InjOn Prod.fst (A : Set (k × k)) := h₁.mono (coe_subset.2 hA)
  have hdeg : ∀ b ∈ A, (tangPoly S b).natDegree = t := fun b hb => by
    rw [tangPoly_eq, natDegree_C_mul (missPoly_eval_ne_zero h₁ (hA hb)), natDegree_tangProd]
    have := card_tang h₁ h₂ (hA hb) (hs b hb)
    omega
  obtain ⟨h, hh, hB⟩ := exists_interpolation (2 * t) (fun b => tangPoly S b ^ 2) A h₁A
    (fun b hb => (hs b hb).mono hA) (fun b hb => by rw [natDegree_pow, hdeg b hb])
    (fun b hb c hc hbc => by
      rw [eval_pow, eval_pow, tangPoly_eval_slp h₁ h₂ (hA hb) (hA hc) hbc (hs b hb) (hs c hc),
        neg_sq])
  have htop : topPoly (2 * t) h = missPoly S ^ 2 := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (A.image Prod.fst) (fun x hx => ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      rw [← coeff_eval_pencil hh, hB b hb, eval_pow, two_mul, ← two_mul]
      have h3 := coeff_pow_of_natDegree_le (m := 2) (hdeg b hb).le
      rw [h3, tangPoly_eq, coeff_C_mul]
      have h4 := card_tang h₁ h₂ (hA hb) (hs b hb)
      have h5 : (tangProd S b).coeff t = 1 := by
        have h6 := monic_tangProd S b
        rw [Monic, leadingCoeff, natDegree_tangProd, show (tang S b).card = t by omega] at h6
        exact h6
      rw [h5, mul_one]
    · rw [card_image_of_injOn h₁A]
      refine lt_of_le_of_lt (max_le (natDegree_topPoly_le _ _) ?_) hAt
      rw [natDegree_pow, natDegree_missPoly h₁ ht]
  have hc : (h.coeff (2 * t)).coeff 0 = 1 := by
    have h3 := coeff_topPoly (2 * t) h
    rw [pow_mul, neg_one_sq, one_pow, one_mul, htop,
      coeff_pow_of_natDegree_le (natDegree_missPoly h₁ ht).le] at h3
    have h4 := monic_missPoly S
    rw [Monic, leadingCoeff, natDegree_missPoly h₁ ht] at h4
    rw [← h3, h4, one_pow]
  have hne : h.coeff (2 * t) ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  have hone : h.coeff (2 * t) = 1 := by
    have h3 := hh _ hne
    rw [eq_C_of_natDegree_eq_zero (show (h.coeff (2 * t)).natDegree = 0 by omega), hc, C_1]
  have hnd : h.natDegree = 2 * t := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
    have h0 : h ≠ 0 := by rintro rfl; simp at hne
    have := hh h.natDegree (by simpa using h0)
    omega
  exact ⟨h, by rw [Monic, leadingCoeff, hnd, hone], hnd, hh, hB⟩

end Curve

end UnitriangularCliques

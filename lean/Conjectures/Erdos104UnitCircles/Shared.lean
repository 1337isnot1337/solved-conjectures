import Conjectures.Erdos104UnitCircles.Multiplicity
import Conjectures.Erdos104UnitCircles.RealTrace
import Conjectures.Erdos104UnitCircles.Support

/-!
# Trace curves with a common component
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

/-- A plane curve over the complex numbers has arbitrarily many points. -/
lemma exists_many_zeros {q : MvPolynomial (Fin 2) ℂ} (hq : Irreducible q) (M : ℕ) :
    ∃ Z : Finset (ℂ × ℂ), M < #Z ∧ ∀ v ∈ Z, eval ![v.1, v.2] q = 0 := by
  classical
  have hf := irreducible_toCurve hq
  have hev : ∀ x y : ℂ, eval ![x, y] q = ((toCurve q).map (Polynomial.evalRingHom x)).eval y := by
    intro x y
    rw [Polynomial.eval_map, ← aeval_eq_eval_self, ← ev_toCurve]
    congr 1
  by_cases h0 : (toCurve q).natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    have hcu : ¬ IsUnit c := fun h => hf.not_isUnit (hc ▸ h.map Polynomial.C)
    have hc0 : c ≠ 0 := by rintro rfl; rw [Polynomial.C_0] at hc; exact hf.ne_zero hc.symm
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root c fun h => hcu (Polynomial.isUnit_iff_degree_eq_zero.mpr h)
    refine ⟨(Finset.range (M + 1)).map ⟨fun i : ℕ => (a, (i : ℂ)), fun i j h => by simpa using h⟩, by simp, ?_⟩
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    change eval ![a, (i : ℂ)] q = 0
    rw [hev, ← hc, Polynomial.map_C, Polynomial.eval_C]
    exact ha
  · have hinf : ((toCurve q).leadingCoeff.roots.toFinset : Set ℂ)ᶜ.Infinite :=
      (Finset.finite_toSet _).infinite_compl
    obtain ⟨A, hA, hAc⟩ := hinf.exists_subset_card_eq (M + 1)
    have hroot : ∀ x ∈ A, ∃ y, eval ![x, y] q = 0 := by
      intro x hx
      have h1 : (toCurve q).leadingCoeff.eval x ≠ 0 := by
        intro h
        have := hA hx
        rw [Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero)] at this
        exact this h
      have h2 : ((toCurve q).map (Polynomial.evalRingHom x)).degree ≠ 0 := by
        intro h
        rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ h1] at h
        exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ h2
      exact ⟨y, by rw [hev]; exact hy⟩
    choose! y hy using hroot
    refine ⟨A.map ⟨fun x => (x, y x), fun x x' h => (Prod.mk.inj h).1⟩, by rw [Finset.card_map, hAc]; omega, ?_⟩
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact hy x hx

/-- Representatives of the irreducible factors of a nonzero polynomial. -/
lemma exists_factor_representatives {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin 2) ℂ), (∀ g ∈ S, Irreducible g) ∧ #S ≤ G.totalDegree ∧
      ∀ q, Irreducible q → q ∣ G → ∃ g ∈ S, g ∣ q := by
  classical
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hG
  | unit u hu => exact ⟨∅, by simp, by simp, fun q hq hqu => absurd (isUnit_of_dvd_unit hqu hu) hq.not_isUnit⟩
  | mul a i ha hi ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih ha
    refine ⟨insert i S, ?_, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hi
      · exact h1 g hg
    · rw [totalDegree_mul_of_isDomain hi.ne_zero ha]
      have := Finset.card_insert_le i S; have := totalDegree_pos hi; omega
    · intro q hq hqa
      rcases hq.prime.dvd_or_dvd hqa with h | h
      · exact ⟨i, Finset.mem_insert_self _ _, (hq.associated_of_dvd hi h).symm.dvd⟩
      · obtain ⟨g, hg, hx⟩ := h3 q hq h
        exact ⟨g, Finset.mem_insert_of_mem hg, hx⟩

lemma siteVec_injective : Function.Injective siteVec := by
  intro θ θ' h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp only [siteVec, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
  have a0 := congrArg Complex.re h0
  have a1 := congrArg Complex.im h0
  have a2 := congrArg Complex.re h2
  have a3 := congrArg Complex.im h2
  simp at a0 a1 a2 a3
  funext i; fin_cases i <;> assumption

/-- The conclusion of the multiplicity theorem for one pair of curves and the exceptional polynomial. -/
def FewTraces (T : MvPolynomial (Fin 6) ℂ) (Ex : MvPolynomial (Fin 4) ℂ) (M : ℕ) : Prop :=
  ∀ (Pts : Finset (Fin 4 → ℂ)) (Z : Finset (ℂ × ℂ)), M < #Pts → M < #Z → (∀ p ∈ Pts, eval p Ex ≠ 0) →
    ∃ p ∈ Pts, ∃ v ∈ Z, eval ![v.1, v.2, p 0, p 1, p 2, p 3] T ≠ 0

lemma FewTraces.card_le {T : MvPolynomial (Fin 6) ℂ} {Ex : MvPolynomial (Fin 4) ℂ} {M : ℕ} (h : FewTraces T Ex M)
    {Θ : Finset (Fin 4 → ℝ)} (hΘ : ∀ θ ∈ Θ, eval (siteVec θ) Ex ≠ 0) {q : MvPolynomial (Fin 2) ℂ}
    (hq : Irreducible q) (hdvd : ∀ θ ∈ Θ, q ∣ traceAt T θ) : #Θ ≤ M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Z, hZ, hZ0⟩ := exists_many_zeros hq M
  obtain ⟨p, hp, v, hv, h1⟩ := h (Θ.map ⟨siteVec, siteVec_injective⟩) Z (by rwa [Finset.card_map]) hZ (by
    intro p hp
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_map.mp hp
    exact hΘ θ hθ)
  obtain ⟨θ, hθ, rfl⟩ := Finset.mem_map.mp hp
  apply h1
  have h2 := eval_traceAt T θ ![v.1, v.2]
  obtain ⟨c, hc⟩ := hdvd θ hθ
  rw [hc, map_mul, hZ0 v hv, zero_mul] at h2
  exact h2.symm

lemma irreducible_map_conj {q : MvPolynomial (Fin 2) ℂ} (hq : Irreducible q) :
    Irreducible (map (starRingEnd ℂ) q) :=
  (MulEquiv.irreducible_iff (mapEquiv (Fin 2) (starRingAut : ℂ ≃+* ℂ))).mpr hq

/-- Each trace curve shares a component with boundedly many others. -/
theorem FewTraces.common {T : MvPolynomial (Fin 6) ℂ} {Ex : MvPolynomial (Fin 4) ℂ} {M E : ℕ} (h : FewTraces T Ex M)
    {N : (Fin 4 → ℝ) → MvPolynomial (Fin 2) ℝ} (hd : ∀ θ, (N θ).totalDegree ≤ E)
    (hN : ∀ θ, map Complex.ofRealHom (N θ) = traceAt T θ * map (starRingEnd ℂ) (traceAt T θ))
    {Θ : Finset (Fin 4 → ℝ)} (hΘ : ∀ θ ∈ Θ, eval (siteVec θ) Ex ≠ 0) {θ : Fin 4 → ℝ} (h0 : N θ ≠ 0) :
    ({θ' ∈ (Θ : Set (Fin 4 → ℝ)) | ¬ IsRelPrime (N θ) (N θ')}).ncard ≤ E * (2 * M) := by
  classical
  have hinj := map_injective (σ := Fin 2) Complex.ofRealHom Complex.ofRealHom.injective
  have h0' : map Complex.ofRealHom (N θ) ≠ 0 := (map_ne_zero_iff _ hinj).mpr h0
  obtain ⟨S, hS, hSc, hSd⟩ := exists_factor_representatives h0'
  have hcover : ({θ' ∈ (Θ : Set (Fin 4 → ℝ)) | ¬ IsRelPrime (N θ) (N θ')})
      ⊆ (S.biUnion fun q => {θ' ∈ Θ | q ∣ traceAt T θ'} ∪ {θ' ∈ Θ | map (starRingEnd ℂ) q ∣ traceAt T θ'} :
        Finset (Fin 4 → ℝ)) := by
    rintro θ' ⟨hθ', hrel⟩
    rw [IsRelPrime] at hrel
    push Not at hrel
    obtain ⟨d, hd1, hd2, hdu⟩ := hrel
    have hd0 : d ≠ 0 := fun hd0 => h0 (by rw [hd0] at hd1; exact zero_dvd_iff.mp hd1)
    have hdu' : ¬ IsUnit (map Complex.ofRealHom d) := by
      rintro ⟨u, hu⟩
      have h1 := totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv, totalDegree_one, hu, totalDegree, support_map_of_injective _ Complex.ofRealHom.injective,
        ← totalDegree] at h1
      have h2 : d = C (d.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      apply hdu
      rw [h2]
      refine (isUnit_iff_ne_zero.mpr fun h3 => hd0 ?_).map C
      rw [h2, h3, map_zero]
    obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hdu' ((map_ne_zero_iff _ hinj).mpr hd0)
    obtain ⟨g, hg, hgq⟩ := hSd q hq (hqd.trans (map_dvd _ hd1))
    have h3 : g ∣ traceAt T θ' * map (starRingEnd ℂ) (traceAt T θ') := by
      rw [← hN]; exact (hgq.trans hqd).trans (map_dvd _ hd2)
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_union.mpr ?_⟩)
    rcases (hS g hg).prime.dvd_or_dvd h3 with h4 | h4
    · exact Or.inl (Finset.mem_filter.mpr ⟨hθ', h4⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hθ', ?_⟩)
      have := map_dvd (map (starRingEnd ℂ)) h4
      rwa [map_conj_conj] at this
  refine (Set.ncard_le_ncard hcover (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  have hb : ∀ q ∈ S, #({θ' ∈ Θ | q ∣ traceAt T θ'} ∪ {θ' ∈ Θ | map (starRingEnd ℂ) q ∣ traceAt T θ'}) ≤ 2 * M := by
    intro q hq
    have h1 := h.card_le (Θ := {θ' ∈ Θ | q ∣ traceAt T θ'}) (fun θ hθ => hΘ θ (Finset.mem_filter.mp hθ).1)
      (hS q hq) fun θ hθ => (Finset.mem_filter.mp hθ).2
    have h2 := h.card_le (Θ := {θ' ∈ Θ | map (starRingEnd ℂ) q ∣ traceAt T θ'})
      (fun θ hθ => hΘ θ (Finset.mem_filter.mp hθ).1)
      (irreducible_map_conj (hS q hq)) fun θ hθ => (Finset.mem_filter.mp hθ).2
    have := Finset.card_union_le {θ' ∈ Θ | q ∣ traceAt T θ'} {θ' ∈ Θ | map (starRingEnd ℂ) q ∣ traceAt T θ'}
    omega
  refine (Finset.card_biUnion_le_card_mul _ _ _ hb).trans (Nat.mul_le_mul_right _ (hSc.trans ?_))
  rw [totalDegree, support_map_of_injective _ Complex.ofRealHom.injective]
  exact hd θ

/-- At most `M` traces fill the whole plane. -/
lemma FewTraces.card_zero_le {T : MvPolynomial (Fin 6) ℂ} {Ex : MvPolynomial (Fin 4) ℂ} {M : ℕ} (h : FewTraces T Ex M)
    {N : (Fin 4 → ℝ) → MvPolynomial (Fin 2) ℝ}
    (hN : ∀ θ, map Complex.ofRealHom (N θ) = traceAt T θ * map (starRingEnd ℂ) (traceAt T θ))
    {Θ : Finset (Fin 4 → ℝ)} (hΘ : ∀ θ ∈ Θ, eval (siteVec θ) Ex ≠ 0) (h0 : ∀ θ ∈ Θ, N θ = 0) : #Θ ≤ M := by
  refine h.card_le hΘ (q := X 0) (X_prime.irreducible) fun θ hθ => ?_
  have h1 := hN θ
  rw [h0 θ hθ, map_zero] at h1
  rcases mul_eq_zero.mp h1.symm with h2 | h2
  · rw [h2]; exact dvd_zero _
  · have := congrArg (map (starRingEnd ℂ)) h2
    rw [map_conj_conj, map_zero] at this
    rw [this]; exact dvd_zero _

end Erdos104UnitCircles

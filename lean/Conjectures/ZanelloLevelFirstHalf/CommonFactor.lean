import Conjectures.ZanelloLevelFirstHalf.Gauss
import Conjectures.ZanelloLevelFirstHalf.Generators
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The common factor

In the setting of `Generators` let `a` be the last degree without extra generators. The pieces of
the ideal up to degree `a` have a common factor `p`, and the degree of `p` is at least the first
difference of the Hilbert function in degree `a`.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol)

variable {K : Type*} [Field K]

/-- The field of rational functions in the last two variables. -/
abbrev Rat₂ (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 2) K)

/-- The space of residues modulo `q` over `Rat₂ K`. -/
abbrev Res (q : MvPolynomial (Fin 3) K) :=
  AdjoinRoot ((toPoly q).map (algebraMap (MvPolynomial (Fin 2) K) (Rat₂ K)))

/-- The residue of a polynomial modulo `q`. -/
noncomputable def res (q : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K →+* Res q :=
  (cls (toPoly q)).comp (toPoly (K := K)).toRingEquiv.toRingHom

variable {q : MvPolynomial (Fin 3) K}

theorem res_apply (f : MvPolynomial (Fin 3) K) : res q f = cls (toPoly q) (toPoly f) := rfl

theorem res_mul_of_eq_C {f : MvPolynomial (Fin 3) K} {r : MvPolynomial (Fin 2) K}
    (h : toPoly f = Polynomial.C r) (u : MvPolynomial (Fin 3) K) :
    res q (f * u) = algebraMap (MvPolynomial (Fin 2) K) (Rat₂ K) r • res q u := by
  rw [map_mul, res_apply f, h, cls, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_C, AdjoinRoot.mk_C, Algebra.smul_def]
  rfl

theorem res_smul (c : K) (u : MvPolynomial (Fin 3) K) :
    res q (c • u) = algebraMap (MvPolynomial (Fin 2) K) (Rat₂ K) (C c) • res q u := by
  rw [smul_eq_C_mul]
  refine res_mul_of_eq_C ?_ u
  rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply]
  rfl

theorem res_self : res q q = 0 := by
  rw [res_apply, cls, RingHom.comp_apply, Polynomial.coe_mapRingHom, AdjoinRoot.mk_self]

/-- The span of the residues of a space of polynomials. -/
noncomputable def resSpan (q : MvPolynomial (Fin 3) K)
    (P : Submodule K (MvPolynomial (Fin 3) K)) : Submodule (Rat₂ K) (Res q) :=
  span (Rat₂ K) (res q '' P)

theorem res_mem {P : Submodule K (MvPolynomial (Fin 3) K)} {f : MvPolynomial (Fin 3) K}
    (hf : f ∈ P) : res q f ∈ resSpan q P := subset_span ⟨f, hf, rfl⟩

theorem finrank_resSpan_le (P : Submodule K (MvPolynomial (Fin 3) K)) [FiniteDimensional K P] :
    finrank (Rat₂ K) (resSpan q P) ≤ finrank K P := by
  let β := finBasis K P
  let f : Fin (finrank K P) → Res q := fun j => res q (β j)
  have h : resSpan q P ≤ span (Rat₂ K) (Set.range f) := by
    rw [resSpan, span_le]
    rintro _ ⟨u, hu, rfl⟩
    have h1 := congrArg Subtype.val (β.sum_repr ⟨u, hu⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    change _ = u at h1
    rw [← h1, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Submodule.coe_smul, res_smul]
    exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
  have : FiniteDimensional (Rat₂ K) (span (Rat₂ K) (Set.range f)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range f)
  exact (finrank_mono h).trans ((finrank_range_le_card f).trans_eq (Fintype.card_fin _))

theorem toPoly_X_one : toPoly (X 1 : MvPolynomial (Fin 3) K) = Polynomial.C (X 0) :=
  finSuccEquiv_X_succ (j := 0)

theorem toPoly_X_two : toPoly (X 2 : MvPolynomial (Fin 3) K) = Polynomial.C (X 1) :=
  finSuccEquiv_X_succ (j := 1)

/-- Residues of products with the last two variables. -/
theorem res_yz_mem {P : Submodule K (MvPolynomial (Fin 3) K)} {f : MvPolynomial (Fin 3) K}
    (hf : f ∈ yz K * P) : res q f ∈ resSpan q P := by
  rw [yz_mul] at hf
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := mem_sup.1 hf
  rw [map_add, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    res_mul_of_eq_C toPoly_X_one, res_mul_of_eq_C toPoly_X_two]
  exact add_mem (smul_mem _ _ (res_mem hu)) (smul_mem _ _ (res_mem hv))

theorem dvd_iff_toPoly {p f : MvPolynomial (Fin 3) K} : p ∣ f ↔ toPoly p ∣ toPoly f :=
  (map_dvd_iff toPoly).symm

variable {J : Ideal (MvPolynomial (Fin 3) K)} {i d : ℕ}

/-- A divisor of all elements of one piece that is monic in the first variable divides the elements
of the pieces of smaller degree. -/
theorem dvd_of_dvd_piece {p : MvPolynomial (Fin 3) K} (hp : (toPoly p).Monic) (n : ℕ) :
    ∀ b, (∀ f ∈ piece J (b + n), p ∣ f) → ∀ f ∈ piece J b, p ∣ f := by
  induction n with
  | zero => exact fun b h => h
  | succ n ih =>
    intro b h
    refine ih b fun f hf => ?_
    have h1 : X 1 * f ∈ piece J (b + (n + 1)) := by
      refine ⟨?_, J.mul_mem_left _ hf.2⟩
      have := mul_mem_pol (isHomogeneous_X K (1 : Fin 3)) hf.1
      rwa [add_comm] at this
    have h2 := dvd_iff_toPoly.1 (h _ h1)
    rw [dvd_iff_toPoly]
    rw [map_mul, toPoly_X_one, ← Polynomial.smul_eq_C_mul,
      ← Polynomial.modByMonic_eq_zero_iff_dvd hp,
      Polynomial.smul_modByMonic, smul_eq_zero] at h2
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hp).1 (h2.resolve_left (X_ne_zero _))

namespace Setting

/-- The residues of the piece of degree `b` have dimension at most `d - (h_b - h_(b-1))`. -/
theorem finrank_res_le (h : Setting J i d q) (n : ℕ) (hn : d + n ≤ i + 2) :
    (finrank (Rat₂ K) (resSpan q (piece J (d + n - 1))) : ℤ) ≤ d - diff J (d + n - 1) := by
  have hd := h.pos
  induction n with
  | zero =>
    have h1 : piece J (d - 1) = ⊥ := h.low _ (by omega)
    have h2 : piece J (d - 1 - 1) = ⊥ := h.low _ (by omega)
    have h3 := finrank_resSpan_le (q := q) (piece J (d - 1))
    rw [h1, finrank_bot] at h3
    rw [add_zero, diff, h1, h2, finrank_bot]
    omega
  | succ n ih =>
    obtain ⟨b, hb⟩ : ∃ b, d + n = b + 1 := ⟨d + n - 1, by omega⟩
    have ih := ih (by omega)
    rw [show d + (n + 1) - 1 = b + 1 by omega]
    rw [hb, Nat.add_sub_cancel] at ih
    obtain ⟨G, hG, hsp, hdim⟩ := h.exists_extra (b := b + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hsp hdim
    have : FiniteDimensional K G := finiteDimensional_of_le hG
    have h1 : resSpan q (piece J (b + 1)) ≤ resSpan q (piece J b) ⊔ resSpan q G := by
      rw [resSpan, span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, hsp] at hf
      obtain ⟨_, hf', g, hg, rfl⟩ := mem_sup.1 hf
      obtain ⟨a, ha, _, hw, rfl⟩ := mem_sup.1 hf'
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
      rw [map_add, map_add, res_smul, map_mul _ _ q, res_self, mul_zero, smul_zero, add_zero]
      exact add_mem (mem_sup_left (res_yz_mem ha)) (mem_sup_right (res_mem hg))
    have hm := (toPoly_monic h.mem.1 h.eval).1
    have : FiniteDimensional (Rat₂ K) (Res q) := (AdjoinRoot.powerBasis' (hm.map _)).finite
    have h2 := finrank_mono h1
    have h3 := finrank_add_le_finrank_add_finrank (resSpan q (piece J b)) (resSpan q G)
    have h4 := finrank_resSpan_le (q := q) G
    omega

/-- **The common factor.** Let `a = d - 1`, or let `a ≥ d` be a degree without extra generators.
Then the elements of `J_a` have a common factor whose degree is at least `h_a - h_(a-1)`. -/
theorem exists_common_factor (h : Setting J i d q) {a : ℕ} (hai : a ≤ i + 1)
    (ha : a + 1 = d ∨ d ≤ a ∧ diff J (a - 1) = diff J a) :
    ∃ p, (toPoly p).Monic ∧ p ∣ q ∧ (∀ f ∈ piece J a, p ∣ f) ∧
      diff J a ≤ (toPoly p).natDegree := by
  have hd := h.pos
  obtain ⟨hm, hdeg⟩ := toPoly_monic h.mem.1 h.eval
  rcases ha with ha | ⟨hda, ha⟩
  · refine ⟨q, hm, dvd_rfl, fun f hf => ?_, ?_⟩
    · rw [h.low a (by omega), mem_bot] at hf
      rw [hf]
      exact dvd_zero q
    · rw [hdeg]
      rw [diff, h.low a (by omega), h.low (a - 1) (by omega), finrank_bot]
      omega
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ha
    obtain ⟨G, hG, hsp, hdim⟩ := h.exists_extra hda hai
    rw [Nat.add_sub_cancel] at hsp hdim
    have : FiniteDimensional K G := finiteDimensional_of_le hG
    have hG0 : G = ⊥ := finrank_eq_zero.1 (by omega)
    rw [hG0, sup_bot_eq] at hsp
    have hstable : ∀ v ∈ resSpan q (piece J b), cls (toPoly q) Polynomial.X * v ∈
        resSpan q (piece J b) := by
      intro v hv
      induction hv using span_induction with
      | mem v hv =>
        obtain ⟨f, hf, rfl⟩ := hv
        have h1 : X 0 * f ∈ piece J (b + 1) :=
          ⟨by rw [add_comm]; exact mul_mem_pol (isHomogeneous_X K _) hf.1, J.mul_mem_left _ hf.2⟩
        rw [hsp] at h1
        obtain ⟨g, hg, _, hw, h2⟩ := mem_sup.1 h1
        obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
        have h3 : cls (toPoly q) Polynomial.X = res q (X 0) := by
          rw [res_apply, toPoly, finSuccEquiv_X_zero]
        rw [h3, ← map_mul, ← h2, map_add, res_smul, map_mul _ _ q, res_self, mul_zero, smul_zero,
          add_zero]
        exact res_yz_mem hg
      | zero => rw [mul_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
      | smul c v _ hv => rw [mul_smul_comm]; exact smul_mem _ _ hv
    obtain ⟨p, hp, hpq, hpd, hpf⟩ := exists_factor hm _ hstable
    have h1 := h.finrank_res_le (b + 1 - d) (by omega)
    rw [show d + (b + 1 - d) - 1 = b by omega] at h1
    have hpq' : toPoly.symm p ∣ q := by rwa [dvd_iff_toPoly, AlgEquiv.apply_symm_apply]
    refine ⟨toPoly.symm p, ?_, hpq', fun f hf => ?_, ?_⟩
    · rwa [AlgEquiv.apply_symm_apply]
    · have hb : ∀ g ∈ piece J b, toPoly.symm p ∣ g := fun g hg => by
        rw [dvd_iff_toPoly, AlgEquiv.apply_symm_apply]
        exact hpf _ (res_mem (q := q) hg)
      rw [hsp, yz_mul] at hf
      obtain ⟨_, hf', _, hw, rfl⟩ := mem_sup.1 hf
      obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := mem_sup.1 hf'
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
      refine dvd_add (dvd_add ((hb u hu).mul_left _) ((hb v hv).mul_left _)) ?_
      rw [smul_eq_C_mul]
      exact (hpq'.mul_left _).mul_left _
    · rw [AlgEquiv.apply_symm_apply]
      have h2 : (toPoly q).natDegree ≤ p.natDegree +
        finrank (Rat₂ K) (resSpan q (piece J b)) := hpd
      omega

end Setting

end ZanelloLevelFirstHalf

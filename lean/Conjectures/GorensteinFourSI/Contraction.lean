import Conjectures.GorensteinFourSI.Profile
import Conjectures.GorensteinFourSI.Numerics

/-!
# Contraction by a general linear form

Let `W` be a space of elements of a Gorenstein algebra that are killed by the variable `X 3`. If `W`
does not depend on the general linear form `X μ`, the ranks of the powers of `X μ` on `W` are the
partial sums of the Hilbert function of an algebra in two variables.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply hilbertFunction)
open ZanelloLevelFirstHalf (quo ker_quo finrank_quo_add finrank_map_add rk orth mem_orth rk_add_orth
  rk_comm mul_mem_pol)

variable {F : Type*} [Field F]

section Restriction

/-- The variables `X α` and `X β` of the polynomial ring in four variables. -/
noncomputable def incl (α β : Fin 4) : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 4) F :=
  aeval ![X α, X β]

/-- The restriction to the line on which all variables other than `X α` and `X β` vanish. -/
noncomputable def restr (α β : Fin 4) : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 2) F :=
  aeval fun i => if i = α then X 0 else if i = β then X 1 else 0

theorem restr_incl {α β : Fin 4} (h : α ≠ β) (u : MvPolynomial (Fin 2) F) :
    restr α β (incl α β u) = u := by
  have h1 : (restr (F := F) α β).comp (incl α β) = AlgHom.id F _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · simp [restr, incl]
    · simp [restr, incl, h.symm]
  exact DFunLike.congr_fun h1 u

theorem incl_mem {α β : Fin 4} {j : ℕ} {u : MvPolynomial (Fin 2) F} (hu : u ∈ Pol (Fin 2) F j) :
    incl α β u ∈ Pol (Fin 4) F j :=
  ZanelloLevelInterval.map_mem_pol (fun i => by
    fin_cases i
    · simpa [incl] using isHomogeneous_X F α
    · simpa [incl] using isHomogeneous_X F β) hu

theorem restr_mem {α β : Fin 4} {j : ℕ} {f : MvPolynomial (Fin 4) F} (hf : f ∈ Pol (Fin 4) F j) :
    restr α β f ∈ Pol (Fin 2) F j :=
  ZanelloLevelInterval.map_mem_pol (fun i => by
    rw [restr, aeval_X]
    split_ifs
    · exact isHomogeneous_X F 0
    · exact isHomogeneous_X F 1
    · exact zero_mem _) hf

/-- The remaining two variables generate the kernel of the restriction. -/
theorem sub_incl_restr_mem {α β μ ν : Fin 4} (hall : ∀ i, i = α ∨ i = β ∨ i = μ ∨ i = ν)
    (f : MvPolynomial (Fin 4) F) :
    f - incl α β (restr α β f) ∈ Ideal.span {(X μ : MvPolynomial (Fin 4) F), X ν} := by
  rw [← Ideal.Quotient.eq]
  have h1 : (Ideal.Quotient.mkₐ F (Ideal.span {(X μ : MvPolynomial (Fin 4) F), X ν})) =
      (Ideal.Quotient.mkₐ F _).comp ((incl α β).comp (restr α β)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restr, aeval_X]
    split_ifs with h h'
    · simp [incl, h]
    · simp [incl, h']
    · rw [map_zero, map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rcases hall i with rfl | rfl | rfl | rfl
      · exact absurd rfl h
      · exact absurd rfl h'
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  exact DFunLike.congr_fun h1 f

theorem restr_eq_zero {α β μ ν : Fin 4} (hall : ∀ i, i = α ∨ i = β ∨ i = μ ∨ i = ν)
    (hμα : μ ≠ α) (hμβ : μ ≠ β) (hνα : ν ≠ α) (hνβ : ν ≠ β) {f : MvPolynomial (Fin 4) F} :
    restr α β f = 0 ↔ f ∈ Ideal.span {(X μ : MvPolynomial (Fin 4) F), X ν} := by
  constructor
  · intro h
    have := sub_incl_restr_mem hall f
    rwa [h, map_zero, sub_zero] at this
  · intro h
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
    simp [restr, hμα, hμβ, hνα, hνβ]

end Restriction

theorem colon_zero {σ : Type*} {U : Submodule F (MvPolynomial σ F)} {n : ℕ} (hU : U ≤ Pol σ F n) :
    colon U n 0 = U := by
  apply le_antisymm
  · intro f hf
    have := hf.2 1 (isHomogeneous_one σ F)
    rwa [one_mul] at this
  · intro f hf
    refine ⟨hU hf, fun g hg => ?_⟩
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hg
    rw [hg, ← smul_eq_C_mul]
    exact smul_mem _ _ hf

/-- A nonzero space of binary forms grows by at least one under multiplication by the variables. -/
theorem finrank_lt_of_mul {n : ℕ} {U V : Submodule F (MvPolynomial (Fin 2) F)}
    (hU : U ≤ Pol (Fin 2) F n) [FiniteDimensional F V] (h0 : 0 < finrank F U)
    (hV : ∀ f ∈ U, X 0 * f ∈ V ∧ X 1 * f ∈ V) : finrank F U + 1 ≤ finrank F V := by
  have h1 := two_mul_colonDim_le (n := n) (U := U) (V := V) (by rwa [colon_zero hU])
  obtain ⟨s, hs, hsa⟩ := exists_colon_profile U n
  have h2 : colonDim U n 0 = finrank F U := by
    rw [colonDim, ite_eq_left (Nat.zero_le n), colon_zero hU]
  have h3 : ∀ s : Multiset ℕ, (∀ q ∈ s, 1 ≤ q) → 0 < (s.map fun q => q - 0).sum →
      (s.map fun q => q - 1).sum < (s.map fun q => q - 0).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs _
      have ha := hs a (Multiset.mem_cons_self a s)
      have hs' := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      rcases Nat.eq_zero_or_pos (s.map fun q => q - 0).sum with h | h
      · have h4 := multiset_sum_mono s (f := fun q => q - 1) (g := fun q => q - 0)
          fun q _ => by omega
        omega
      · have := ih hs' h
        omega
  have h4 := h3 s hs (by rw [← hsa, h2]; exact h0)
  rw [← hsa, ← hsa] at h4
  omega

section Binary

variable {Φ : Fun (Fin 4) F} {e : ℕ} {α β μ : Fin 4}

/-- The binary forms orthogonal to `E`. -/
noncomputable def binOrth (Φ : Fun (Fin 4) F) (α β : Fin 4) (E : Submodule F (MvPolynomial (Fin 4) F))
    (l : ℕ) : Submodule F (MvPolynomial (Fin 2) F) :=
  Pol (Fin 2) F l ⊓ (orth Φ ⊤ E).comap (incl α β).toLinearMap

theorem mem_binOrth {E : Submodule F (MvPolynomial (Fin 4) F)} {l : ℕ}
    {u : MvPolynomial (Fin 2) F} :
    u ∈ binOrth Φ α β E l ↔ u ∈ Pol (Fin 2) F l ∧ ∀ g ∈ E, Φ (incl α β u * g) = 0 := by
  refine and_congr_right fun _ => ?_
  change incl α β u ∈ orth Φ ⊤ E ↔ _
  rw [mem_orth]
  exact ⟨fun h => h.2, fun h => ⟨mem_top, h⟩⟩

/-- Elements killed by two of the variables are dual to binary forms. -/
theorem finrank_add_binOrth (hαβ : α ≠ β) (hall : ∀ i, i = α ∨ i = β ∨ i = μ ∨ i = 3)
    (hΦ : Φ ∈ Form (Fin 4) F e) {l : ℕ} (hl : l ≤ e) {E : Submodule F (MvPolynomial (Fin 4) F)}
    (hE : E ≤ Pol (Fin 4) F (e - l)) (h3 : ∀ g ∈ E, X 3 * g ∈ kerIdeal Φ)
    (hμ : ∀ g ∈ E, X μ * g ∈ kerIdeal Φ) :
    finrank F (E.map (quo (kerIdeal Φ))) + finrank F (binOrth Φ α β E l) = l + 1 := by
  set R := (Pol (Fin 2) F l).map (incl (F := F) α β).toLinearMap
  have hinj : Function.Injective (incl (F := F) α β).toLinearMap :=
    Function.LeftInverse.injective (restr_incl hαβ)
  have hR : R ≤ Pol (Fin 4) F l := by
    rintro _ ⟨u, hu, rfl⟩
    exact incl_mem hu
  have : FiniteDimensional F E := finite_of_le_pol hE
  have : FiniteDimensional F R := finite_of_le_pol hR
  have h1 := rk_add_orth (F := Φ) (P := E) (Q := R)
  have h2 := rk_add_orth (F := Φ) (P := R) (Q := E)
  rw [rk_comm] at h2
  have h4 := finrank_quo_add (kerIdeal Φ) E
  have h5 : orth Φ E R = E ⊓ (kerIdeal Φ).restrictScalars F := by
    ext g
    rw [mem_orth]
    refine and_congr_right fun hg => ⟨fun h => ?_, fun h u _ => mem_kerIdeal.1 h u⟩
    refine mem_kerIdeal_of_pol hΦ (Nat.sub_add_cancel hl) (hE hg) fun u hu => ?_
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (sub_incl_restr_mem hall u)
    have h6 := h _ (mem_map_of_mem (f := (incl (F := F) α β).toLinearMap) (restr_mem (α := α)
      (β := β) hu))
    have h7 := mem_kerIdeal.1 (h3 g hg) b
    have h8 := mem_kerIdeal.1 (hμ g hg) a
    have h9 : g * u = X μ * g * a + (X 3 * g * b + g * incl α β (restr α β u)) := by
      linear_combination -g * hab
    rw [h9, map_add, map_add, h8, h7, zero_add, zero_add]
    exact h6
  have h6 : (binOrth Φ α β E l).map (incl (F := F) α β).toLinearMap = orth Φ R E := by
    ext f
    rw [mem_orth]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mem_map_of_mem hu.1, (mem_binOrth.1 hu).2⟩
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      exact ⟨u, mem_binOrth.2 ⟨hu, h⟩, rfl⟩
  have h7 := (equivMapOfInjective _ hinj (binOrth Φ α β E l)).finrank_eq
  have h8 := (equivMapOfInjective _ hinj (Pol (Fin 2) F l)).finrank_eq
  rw [h6] at h7
  rw [ZanelloLevelInterval.finrank_pol, Fintype.card_fin, mc_two_eq] at h8
  rw [h5] at h1
  change _ = finrank F R at h8
  omega

theorem binary_step (hαβ : α ≠ β) (hall : ∀ i, i = α ∨ i = β ∨ i = μ ∨ i = 3)
    (hΦ : Φ ∈ Form (Fin 4) F e) {l : ℕ} (hl : l + 1 ≤ e)
    {E E' : Submodule F (MvPolynomial (Fin 4) F)} (hE : E ≤ Pol (Fin 4) F (e - l))
    (hE' : E' ≤ Pol (Fin 4) F (e - (l + 1))) (h3 : ∀ g ∈ E, X 3 * g ∈ kerIdeal Φ)
    (hμ : ∀ g ∈ E, X μ * g ∈ kerIdeal Φ) (h3' : ∀ g ∈ E', X 3 * g ∈ kerIdeal Φ)
    (hμ' : ∀ g ∈ E', X μ * g ∈ kerIdeal Φ)
    (hα : ∀ g ∈ E', ∃ g' ∈ E, X α * g - g' ∈ kerIdeal Φ)
    (hβ : ∀ g ∈ E', ∃ g' ∈ E, X β * g - g' ∈ kerIdeal Φ) :
    min (l + 1) (finrank F (E'.map (quo (kerIdeal Φ)))) ≤ finrank F (E.map (quo (kerIdeal Φ))) := by
  have h1 := finrank_add_binOrth hαβ hall hΦ (by omega) hE h3 hμ
  have h2 := finrank_add_binOrth hαβ hall hΦ hl hE' h3' hμ'
  rcases Nat.eq_zero_or_pos (finrank F (binOrth Φ α β E l)) with h | h
  · omega
  · have : FiniteDimensional F (binOrth Φ α β E' (l + 1)) := finite_of_le_pol inf_le_left
    have hstep : ∀ (i : Fin 2) (γ : Fin 4), incl (F := F) α β (X i) = X γ →
        (∀ g ∈ E', ∃ g' ∈ E, X γ * g - g' ∈ kerIdeal Φ) → ∀ u ∈ binOrth Φ α β E l,
          X i * u ∈ binOrth Φ α β E' (l + 1) := by
      intro i γ hi hγ u hu
      obtain ⟨hu1, hu2⟩ := mem_binOrth.1 hu
      refine mem_binOrth.2 ⟨?_, fun g hg => ?_⟩
      · rw [add_comm]
        exact mul_mem_pol (isHomogeneous_X F i) hu1
      · obtain ⟨g', hg', hgg⟩ := hγ g hg
        have h4 := mem_kerIdeal.1 hgg (incl α β u)
        have h5 := hu2 g' hg'
        rw [map_mul (incl α β), hi, show X γ * incl α β u * g =
          (X γ * g - g') * incl α β u + incl α β u * g' by ring, map_add, h4, h5, add_zero]
    have h4 := finrank_lt_of_mul (U := binOrth Φ α β E l) (V := binOrth Φ α β E' (l + 1))
      inf_le_left h fun u hu => ⟨hstep 0 α (by simp [incl]) hα u hu,
        hstep 1 β (by simp [incl]) hβ u hu⟩
    omega

end Binary

/-- Differentiation of `H ^ (j + 1) w ∈ I` in a direction in which the linear form `H` moves. -/
theorem contraction_step [CharZero F] {σ : Type*} {I : Ideal (MvPolynomial σ F)}
    {W : Submodule F (MvPolynomial σ F)} {H Y : MvPolynomial σ F}
    {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)} (hD : D H = Y)
    (hDI : ∀ f ∈ I, D f ∈ I) (hDW : ∀ f ∈ W, D f ∈ W) {w : MvPolynomial σ F} (hw : w ∈ W) {j : ℕ}
    (hg : H * (H ^ j * w) ∈ I) :
    ∃ w' ∈ W, H * (H ^ (j + 1) * w') ∈ I ∧ Y * (H ^ j * w) - H ^ (j + 1) * w' ∈ I := by
  have h1 : H ^ (j + 1) * w ∈ I := by
    rw [pow_succ', mul_assoc]
    exact hg
  have h0 : ((j + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
  have h2 := hDI _ h1
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD] at h2
  have h4 : Y * (H ^ j * w) - H ^ (j + 1) * (-((j + 1 : ℕ) : F)⁻¹ • D w) ∈ I := by
    have h3 := (I.restrictScalars F).smul_mem ((j + 1 : ℕ) : F)⁻¹ h2
    have h5 : ((j + 1 : ℕ) : F)⁻¹ • (H ^ (j + 1) • D w + w • (j + 1) • H ^ (j + 1 - 1) • Y) =
        Y * (H ^ j * w) - H ^ (j + 1) * (-((j + 1 : ℕ) : F)⁻¹ • D w) := by
      simp only [smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul, smul_add]
      rw [show w * (((j + 1 : ℕ) : MvPolynomial σ F) * (H ^ j * Y)) =
        ((j + 1 : ℕ) : F) • (Y * (H ^ j * w)) by rw [smul_eq_C_mul, map_natCast]; ring,
        smul_smul, inv_mul_cancel₀ h0, one_smul, mul_smul_comm, neg_smul]
      ring
    rwa [h5] at h3
  refine ⟨_, smul_mem _ _ (hDW w hw), ?_, h4⟩
  have h5 := I.mul_mem_left H h4
  have h6 : H * (Y * (H ^ j * w)) ∈ I := by
    rw [mul_left_comm]
    exact I.mul_mem_left _ hg
  rw [mul_sub] at h5
  exact (I.sub_mem_iff_right h6).1 h5

/-- The multiples `H ^ j w` with `w ∈ W` that are killed by `H` modulo `I`. -/
noncomputable def powKer {σ : Type*} (I : Ideal (MvPolynomial σ F))
    (W : Submodule F (MvPolynomial σ F)) (H : MvPolynomial σ F) (j : ℕ) :
    Submodule F (MvPolynomial σ F) :=
  W.map (LinearMap.mulLeft F (H ^ j)) ⊓ (I.restrictScalars F).comap (LinearMap.mulLeft F H)

theorem mem_powKer {σ : Type*} {I : Ideal (MvPolynomial σ F)}
    {W : Submodule F (MvPolynomial σ F)} {H g : MvPolynomial σ F} {j : ℕ} :
    g ∈ powKer I W H j ↔ (∃ w ∈ W, H ^ j * w = g) ∧ H * g ∈ I := Iff.rfl

/-- **The contraction lemma.** The ranks `x l` of `X μ ^ (k - l)` on a space `W` of elements of
degree `n = e - k` killed by `X 3` are the partial sums of a sequence `δ` with
`δ l ≥ min (l + 1) (δ (l + 1))`. -/
theorem exists_contraction [CharZero F] {Φ : Fun (Fin 4) F} {e n k : ℕ} {α β μ : Fin 4}
    (hαβ : α ≠ β) (hall : ∀ i, i = α ∨ i = β ∨ i = μ ∨ i = 3) (hΦ : Φ ∈ Form (Fin 4) F e)
    (h : n + k = e) {Dα Dβ : Derivation ℤ (MvPolynomial (Fin 4) F) (MvPolynomial (Fin 4) F)}
    (hα : Dα (X μ) = X α) (hβ : Dβ (X μ) = X β) (hαI : ∀ f ∈ kerIdeal Φ, Dα f ∈ kerIdeal Φ)
    (hβI : ∀ f ∈ kerIdeal Φ, Dβ f ∈ kerIdeal Φ) {W : Submodule F (MvPolynomial (Fin 4) F)}
    (hW : W ≤ Pol (Fin 4) F n) (hαW : ∀ f ∈ W, Dα f ∈ W) (hβW : ∀ f ∈ W, Dβ f ∈ W)
    (h3 : ∀ f ∈ W, X 3 * f ∈ kerIdeal Φ) :
    ∃ δ : ℕ → ℕ, (∀ l ≤ k, finrank F ((W.map (LinearMap.mulLeft F (X μ ^ (k - l)))).map
        (quo (kerIdeal Φ))) = ∑ v ∈ Finset.range (l + 1), δ v) ∧
      (∀ l ≤ k, δ l ≤ l + 1) ∧ ∀ l < k, min (l + 1) (δ (l + 1)) ≤ δ l := by
  let I := kerIdeal Φ
  let C : ℕ → Submodule F (MvPolynomial (Fin 4) F) := fun l =>
    W.map (LinearMap.mulLeft F (X μ ^ (k - l)))
  let E : ℕ → Submodule F (MvPolynomial (Fin 4) F) := fun l => powKer I W (X μ) (k - l)
  have hC : ∀ l ≤ k, C l ≤ Pol (Fin 4) F (e - l) := by
    intro l hl
    have h1 := map_mul_le (IsHomogeneous.pow (isHomogeneous_X F μ) (k - l)) hW
    rwa [one_mul, show k - l + n = e - l by omega] at h1
  have hE : ∀ l ≤ k, E l ≤ Pol (Fin 4) F (e - l) := fun l hl => inf_le_left.trans (hC l hl)
  have hE3 : ∀ l, ∀ g ∈ E l, X 3 * g ∈ I := by
    intro l g hg
    obtain ⟨⟨w, hw, rfl⟩, -⟩ := mem_powKer.1 hg
    rw [mul_left_comm]
    exact I.mul_mem_left _ (h3 w hw)
  have hEμ : ∀ l, ∀ g ∈ E l, X μ * g ∈ I := fun l g hg => (mem_powKer.1 hg).2
  have hstep : ∀ (γ : Fin 4) (D : Derivation ℤ (MvPolynomial (Fin 4) F) (MvPolynomial (Fin 4) F)),
      D (X μ) = X γ → (∀ f ∈ I, D f ∈ I) → (∀ f ∈ W, D f ∈ W) → ∀ l < k, ∀ g ∈ E (l + 1),
        ∃ g' ∈ E l, X γ * g - g' ∈ I := by
    intro γ D hD hDI hDW l hl g hg
    obtain ⟨⟨w, hw, rfl⟩, hg⟩ := mem_powKer.1 hg
    obtain ⟨w', hw', h1, h2⟩ := contraction_step hD hDI hDW hw (j := k - (l + 1)) hg
    have hj : k - l = k - (l + 1) + 1 := by omega
    exact ⟨X μ ^ (k - l) * w', mem_powKer.2 ⟨⟨w', hw', rfl⟩, by rw [hj]; exact h1⟩, by rw [hj]; exact h2⟩
  refine ⟨fun l => finrank F ((E l).map (quo I)), ?_, ?_, ?_⟩
  · have hrank : ∀ l ≤ k, finrank F (((C l).map (quo I)).map
        (LinearMap.mulLeft F (Ideal.Quotient.mk I (X μ)))) + finrank F ((E l).map (quo I)) =
        finrank F ((C l).map (quo I)) := by
      intro l hl
      have : FiniteDimensional F (C l) := finite_of_le_pol (hC l hl)
      have h1 := finrank_map_add ((C l).map (quo I))
        (LinearMap.mulLeft F (Ideal.Quotient.mk I (X μ)))
      have h2 : (C l).map (quo I) ⊓ LinearMap.ker (LinearMap.mulLeft F
          (Ideal.Quotient.mk I (X μ))) = (E l).map (quo I) := by
        apply le_antisymm
        · rintro _ ⟨⟨g, hg, rfl⟩, h4⟩
          refine ⟨g, ⟨hg, ?_⟩, rfl⟩
          change Ideal.Quotient.mk I (X μ) * Ideal.Quotient.mk I g = 0 at h4
          rw [← map_mul] at h4
          exact Ideal.Quotient.eq_zero_iff_mem.1 h4
        · rintro _ ⟨g, hg, rfl⟩
          refine ⟨mem_map_of_mem hg.1, ?_⟩
          change Ideal.Quotient.mk I (X μ) * Ideal.Quotient.mk I g = 0
          rw [← map_mul]
          exact Ideal.Quotient.eq_zero_iff_mem.2 hg.2
      rwa [h2] at h1
    intro l
    induction l with
    | zero =>
      intro _
      rw [Finset.sum_range_one, ← hrank 0 (Nat.zero_le k)]
      have h1 : ((C 0).map (quo I)).map (LinearMap.mulLeft F (Ideal.Quotient.mk I (X μ))) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        change Ideal.Quotient.mk I (X μ) * Ideal.Quotient.mk I g = 0
        rw [← map_mul]
        refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_kerIdeal_of_lt hΦ (a := 1 + (e - 0)) (by omega)
          (mul_mem_pol (isHomogeneous_X F μ) (hC 0 (Nat.zero_le k) hg)))
      rw [h1, finrank_bot, zero_add]
    | succ l ih =>
      intro hl
      have hj : k - l = k - (l + 1) + 1 := by omega
      have hC1 : ((C (l + 1)).map (quo I)).map
          (LinearMap.mulLeft F (Ideal.Quotient.mk I (X μ))) = (C l).map (quo I) := by
        ext x
        constructor
        · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
          refine ⟨X μ ^ (k - l) * w, ⟨w, hw, rfl⟩, ?_⟩
          change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I (X μ) * Ideal.Quotient.mk I _
          rw [← map_mul, hj, pow_succ', mul_assoc]
          rfl
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
          change Ideal.Quotient.mk I (X μ) * Ideal.Quotient.mk I _ = Ideal.Quotient.mk I _
          rw [← map_mul, hj]
          change _ = Ideal.Quotient.mk I (X μ ^ (k - (l + 1) + 1) * w)
          rw [pow_succ', mul_assoc]
          rfl
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact (hrank (l + 1) hl).symm.trans (by rw [hC1])
  · intro l hl
    have := finrank_add_binOrth hαβ hall hΦ (by omega : l ≤ e) (hE l hl) (hE3 l) (hEμ l)
    exact (Nat.le_add_right _ _).trans this.le
  · intro l hl
    exact binary_step hαβ hall hΦ (by omega) (hE l hl.le) (hE (l + 1) hl) (hE3 l) (hEμ l)
      (hE3 (l + 1)) (hEμ (l + 1)) (hstep α Dα hα hαI hαW l hl) (hstep β Dβ hβ hβI hβW l hl)

end GorensteinFourSI

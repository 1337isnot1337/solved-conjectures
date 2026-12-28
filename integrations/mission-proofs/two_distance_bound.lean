-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdos503.Proof_two_distance_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Proves the mission statement from solved-conjectures (MIT).
-/
import Mathlib

namespace Prove2MeErdos503.Proof_two_distance_bound

open Polynomial in
lemma pert {F M I : Type*} [Field F] [AddCommGroup M] [Module F M] [Fintype I] [DecidableEq I]
    (u w : I → M) (hu : LinearIndependent F u) :
    ∃ s : Finset F, ∀ t ∉ s, LinearIndependent F (fun i => u i + t • w i) := by
  obtain ⟨L, hL⟩ : ∃ L : M →ₗ[F] (I → F), ∀ i, L (u i) = Pi.single i 1 := by
    obtain ⟨g, hg⟩ := (Fintype.linearCombination F u).exists_leftInverse_of_injective
      (by
        rw [LinearMap.ker_eq_bot']
        intro m hm
        funext i
        exact (Fintype.linearIndependent_iff.1 hu) m (by simpa [Fintype.linearCombination_apply] using hm) i)
    refine ⟨g, fun i => ?_⟩
    have := LinearMap.congr_fun hg (Pi.single i 1)
    simpa [Fintype.linearCombination_apply_single] using this
  let A : Matrix I I F := fun i j => L (w i) j
  let P : F[X] := ((1 : Matrix I I F[X]) + (X : F[X]) • A.map C).det
  have hev : ∀ t, P.eval t = (1 + t • A).det := by
    intro t
    have := RingHom.map_det (Polynomial.evalRingHom t) ((1 : Matrix I I F[X]) + (X : F[X]) • A.map C)
    simp only [Polynomial.coe_evalRingHom] at this
    show Polynomial.eval t (Matrix.det _) = _
    rw [this]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h] <;> ring
  have hP : P ≠ 0 := by
    intro h
    have := hev 0
    simp [h] at this
  classical
  refine ⟨P.roots.toFinset, fun t ht => ?_⟩
  have h1 : (1 + t • A).det ≠ 0 := by
    rw [← hev]
    intro h
    exact ht (by simp [hP, h])
  have h2 : LinearIndependent F (1 + t • A).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero h1
  apply LinearIndependent.of_comp L
  convert h2 using 1
  ext i j
  have : (t • A) i j = t * L (w i) j := rfl
  simp [hL, Matrix.row, Matrix.one_apply, Pi.single_apply, eq_comm, this]

lemma gen1 {F K M : Type*} [Field F] [Infinite F] [AddCommGroup M] [Module F M]
    [AddCommGroup K] [Module F K] [FiniteDimensional F K] (φ ψ : K →ₗ[F] M)
    (hmax : ∀ t : F, Module.finrank F (LinearMap.range (φ + t • ψ)) ≤ Module.finrank F (LinearMap.range φ))
    (f : K) (hf : φ f = 0) : ψ f ∈ LinearMap.range φ := by
  classical
  by_contra hn
  let β := Module.finBasis F (LinearMap.range φ)
  have hg : ∀ i, ∃ g, φ g = (β i : M) := fun i => (β i).2
  choose g hg using hg
  let u : Option (Fin (Module.finrank F (LinearMap.range φ))) → M := fun o => o.elim (ψ f) (fun i => (β i : M))
  have hu : LinearIndependent F u := by
    rw [linearIndependent_option]
    constructor
    · exact β.linearIndependent.map' (LinearMap.range φ).subtype (by simp)
    · intro h
      apply hn
      refine (Submodule.span_le.2 ?_) h
      rintro _ ⟨i, rfl⟩
      exact (β i).2
  obtain ⟨s, hs⟩ := pert u (fun o => o.elim 0 (fun i => ψ (g i))) hu
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 s)
  simp only [Finset.mem_insert, not_or] at ht
  have h1 := hs t ht.2
  have h2 : ∀ o, u o + t • (o.elim 0 (fun i => ψ (g i)) : M) ∈ LinearMap.range (φ + t • ψ) := by
    rintro (_ | i)
    · refine ⟨t⁻¹ • f, ?_⟩
      simp [u, hf, smul_smul, ht.1]
    · exact ⟨g i, by simp [u, hg]⟩
  have h3 : LinearIndependent F (fun o => (⟨_, h2 o⟩ : LinearMap.range (φ + t • ψ))) :=
    LinearIndependent.of_comp (LinearMap.range (φ + t • ψ)).subtype h1
  have h4 := h3.fintype_card_le_finrank
  have h5 := hmax t
  simp at h4
  omega

lemma gen2 {F K M : Type*} [Field F] [Infinite F] [AddCommGroup M] [Module F M]
    [AddCommGroup K] [Module F K] [FiniteDimensional F K] (φ ψ : K →ₗ[F] M) :
    ∃ t : F, t ≠ 0 ∧ Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (LinearMap.range (φ + t • ψ)) := by
  classical
  let β := Module.finBasis F (LinearMap.range φ)
  have hg : ∀ i, ∃ g, φ g = (β i : M) := fun i => (β i).2
  choose g hg using hg
  obtain ⟨s, hs⟩ := pert (fun i => (β i : M)) (fun i => ψ (g i))
    (β.linearIndependent.map' (LinearMap.range φ).subtype (by simp))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 s)
  simp only [Finset.mem_insert, not_or] at ht
  refine ⟨t, ht.1, ?_⟩
  have h1 := hs t ht.2
  have h2 : ∀ i, (β i : M) + t • ψ (g i) ∈ LinearMap.range (φ + t • ψ) :=
    fun i => ⟨g i, by simp [hg]⟩
  have h3 : LinearIndependent F (fun o => (⟨_, h2 o⟩ : LinearMap.range (φ + t • ψ))) :=
    LinearIndependent.of_comp (LinearMap.range (φ + t • ψ)).subtype h1
  simpa using h3.fintype_card_le_finrank

lemma dualperp {F n : Type*} [Field F] [Fintype n] (C : Submodule F (n → F)) (x : n → F)
    (h : ∀ l : n → F, (∀ c ∈ C, ∑ i, c i * l i = 0) → ∑ i, x i * l i = 0) : x ∈ C := by
  classical
  by_contra hx
  obtain ⟨φ, hφ, hC⟩ := Submodule.exists_le_ker_of_notMem hx
  have hr : ∀ y : n → F, φ y = ∑ i, y i * φ (Pi.single i 1) := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp [map_sum]
  apply hφ
  rw [hr]
  apply h
  intro c hc
  rw [← hr]
  exact hC hc

lemma core {F K n : Type*} [Field F] [Infinite F] [Fintype n]
    [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    (E : (n → F) →ₗ[F] K →ₗ[F] Matrix n n F) (S : Submodule F (Matrix n n F))
    (hS : ∀ v f, E v f ∈ S) (hsym : ∀ v l f, (E v f).mulVec l = (E l f).mulVec v)
    (halt : ∀ v f, (E v f).mulVec v = 0) (hT : ∀ v f i j, E v f i j = E v f j i)
    (b : K →ₗ[F] (n → F)) (hb : Function.Injective b) (v0 : n → F)
    (hmax : ∀ v, Module.finrank F (LinearMap.range (E v)) ≤ Module.finrank F (LinearMap.range (E v0)))
    (hkey : ∀ f, E v0 f = 0 → (∀ l, E l f ∈ LinearMap.range (E v0)) → ∀ l, E l f = 0 → ∑ i, b f i * l i = 0) :
    ∃ C : Submodule F (n → F), (∀ h l, (E v0 h).mulVec l ∈ C) ∧
      (∀ (P : (n → F) → Prop), (∀ h l, P ((E v0 h).mulVec l)) → P 0 → (∀ x y, P x → P y → P (x+y)) →
        (∀ (a : F) x, P x → P (a • x)) → ∀ c ∈ C, P c) ∧
      Submodule.map b (LinearMap.ker (E v0)) ≤ C ∧
      Module.finrank F (LinearMap.ker (E v0)) + Module.finrank F (LinearMap.range (E v0)) = Module.finrank F K ∧
      Module.finrank F (Submodule.map b (LinearMap.ker (E v0))) = Module.finrank F (LinearMap.ker (E v0)) ∧
      Module.finrank F C + Module.finrank F (LinearMap.range (E v0)) ≤ Module.finrank F S := by
  have hG : ∀ f, E v0 f = 0 → ∀ l, E l f ∈ LinearMap.range (E v0) := by
    intro f hf l
    refine gen1 (E v0) (E l) (fun t => ?_) f hf
    rw [← map_smul, ← map_add]
    exact hmax _
  refine ⟨Submodule.span F (Set.range fun p : K × (n → F) => (E v0 p.1).mulVec p.2),
    fun h l => Submodule.subset_span ⟨(h, l), rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro P h1 h2 h3 h4 c hc
    induction hc using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact h1 _ _
    | zero => exact h2
    | add x y _ _ hx hy => exact h3 _ _ hx hy
    | smul a x _ hx => exact h4 _ _ hx
  · rintro _ ⟨f, hf, rfl⟩
    have hf : E v0 f = 0 := hf
    apply dualperp
    intro l hl
    apply hkey f hf (hG f hf)
    ext i j
    -- E l f e_j = E e_j f l = 0
    classical
    have h1 : (E l f).mulVec (Pi.single j 1) = (E (Pi.single j 1) f).mulVec l := hsym _ _ _
    obtain ⟨h, hh⟩ := hG f hf (Pi.single j 1)
    have h2 : (E (Pi.single j 1) f).mulVec l i = 0 := by
      rw [← hh]
      have := hl _ (Submodule.subset_span ⟨(h, Pi.single i 1), rfl⟩)
      simp only [Matrix.mulVec_single_one, Matrix.col_apply] at this
      rw [← this]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by rw [hT v0 h i k]
    have h3 := congrFun h1 i
    rw [h2] at h3
    simpa using h3
  · rw [add_comm]; exact LinearMap.finrank_range_add_finrank_ker _
  · exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective b hb _)).symm
  · let ev : S →ₗ[F] (n → F) :=
      { toFun := fun B => (B : Matrix n n F).mulVec v0
        map_add' := fun A B => by simp [Matrix.add_mulVec]
        map_smul' := fun a B => by simp [Matrix.smul_mulVec] }
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    have h2 : Submodule.span F (Set.range fun p : K × (n → F) => (E v0 p.1).mulVec p.2) ≤ LinearMap.range ev := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨⟨E p.2 p.1, hS _ _⟩, (hsym _ _ _)⟩
    have h3 : LinearMap.range (E v0) ≤ Submodule.map S.subtype (LinearMap.ker ev) := by
      rintro _ ⟨f, rfl⟩
      exact ⟨⟨E v0 f, hS _ _⟩, halt _ _, rfl⟩
    have h4 := Submodule.finrank_mono h2
    have h5 := Submodule.finrank_mono h3
    rw [Submodule.finrank_map_subtype_eq] at h5
    omega

lemma exmax {F K n : Type*} [Field F] [Fintype n]
    [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    (E : (n → F) →ₗ[F] K →ₗ[F] Matrix n n F) : ∃ v0,
    ∀ v, Module.finrank F (LinearMap.range (E v)) ≤ Module.finrank F (LinearMap.range (E v0)) := by
  have hbd : ∀ v, Module.finrank F (LinearMap.range (E v)) ≤ Module.finrank F K := fun v => LinearMap.finrank_range_le _
  have hB : BddAbove (Set.range fun v => Module.finrank F (LinearMap.range (E v))) := ⟨_, by rintro _ ⟨v, rfl⟩; exact hbd v⟩
  obtain ⟨v0, h0⟩ := Nat.sSup_mem (Set.range_nonempty _) hB
  refine ⟨v0, fun v => ?_⟩
  try simp only at h0
  rw [h0]
  exact le_csSup hB ⟨v, rfl⟩

lemma caseTwo {F K n : Type*} [Field F] [Infinite F] [Fintype n]
    [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    (E : (n → F) →ₗ[F] K →ₗ[F] Matrix n n F) (S : Submodule F (Matrix n n F))
    (hS : ∀ v f, E v f ∈ S) (hsym : ∀ v l f, (E v f).mulVec l = (E l f).mulVec v)
    (halt : ∀ v f, (E v f).mulVec v = 0) (hT : ∀ v f i j, E v f i j = E v f j i)
    (b : K →ₗ[F] (n → F)) (hb : Function.Injective b)
    (hkey : ∀ v0 f, E v0 f = 0 → (∀ l, E l f ∈ LinearMap.range (E v0)) → ∀ l, E l f = 0 → ∑ i, b f i * l i = 0) :
    Module.finrank F K ≤ Module.finrank F S := by
  obtain ⟨v0, hmax⟩ := exmax E
  obtain ⟨C, _, _, h1, h2, h3, h4⟩ := core E S hS hsym halt hT b hb v0 hmax (hkey v0)
  have := Submodule.finrank_mono h1
  omega

lemma ellzero {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    (C : Submodule F (Fin m ⊕ Fin m → F))
    (hiso : ∀ c ∈ C, ∀ c' ∈ C, ∑ k : Fin m, (c (.inl k) * c' (.inr k) + c (.inr k) * c' (.inl k)) = 0)
    (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) (hT : ∀ i j, B i j = B j i) (h0 : ∀ i, B i i = 0)
    (hC : ∀ l, B.mulVec l ∈ C) : ∑ k : Fin m, B (.inl k) (.inr k) = 0 := by
  classical
  obtain ⟨π, hπ⟩ := Submodule.exists_isCompl C
  obtain ⟨g, hg⟩ := C.subtype.exists_leftInverse_of_injective (by simp)
  let Pm : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → F := fun a k => (g (Pi.single a 1) : Fin m ⊕ Fin m → F) k
  have hPm : ∀ c ∈ C, ∀ k, c k = ∑ a, c a * Pm a k := by
    intro c hc k
    have h1 : g c = ⟨c, hc⟩ := LinearMap.congr_fun hg ⟨c, hc⟩
    have h2 : (g c : Fin m ⊕ Fin m → F) k = c k := by rw [h1]
    rw [← h2]
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp [map_sum, Pm]
  have hcol : ∀ j, (fun i => B i j) ∈ C := by
    intro j
    have := hC (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at this
    exact this
  have h2 : ∀ i j, B i j = ∑ a, ∑ c, B a c * (Pm a i * Pm c j) := by
    intro i j
    rw [hPm _ (hcol j) i]
    apply Finset.sum_congr rfl
    intro a _
    try simp only
    rw [hT a j, hPm _ (hcol a) j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    try simp only
    rw [hT c a]; ring
  let W : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → F := fun a c => ∑ k : Fin m, Pm a (.inl k) * Pm c (.inr k)
  have hW : ∀ a c, W a c = W c a := by
    intro a c
    have := hiso _ (g (Pi.single a 1)).2 _ (g (Pi.single c 1)).2
    rw [Finset.sum_add_distrib] at this
    have h3 := CharTwo.add_eq_zero.1 this
    show ∑ k : Fin m, Pm a (.inl k) * Pm c (.inr k) = ∑ k : Fin m, Pm c (.inl k) * Pm a (.inr k)
    rw [show ∑ k : Fin m, Pm c (.inl k) * Pm a (.inr k) = ∑ k : Fin m, Pm a (.inr k) * Pm c (.inl k) from
      Finset.sum_congr rfl fun k _ => mul_comm _ _]
    exact h3
  have h4 : ∑ k : Fin m, B (.inl k) (.inr k) = ∑ p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m), B p.1 p.2 * W p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [W, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => h2 (.inl k) (.inr k)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
  rw [h4]
  apply Finset.sum_involution (fun p _ => (p.2, p.1))
  · rintro ⟨a, c⟩ _
    try simp only
    rw [hT c a, hW c a]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨a, c⟩ _ h h'
    simp only [Prod.mk.injEq] at h'
    apply h
    simp [h'.1, h0]
  · simp
  · simp

lemma caseOne {F K : Type*} [Field F] [CharP F 2] [Infinite F] {m : ℕ}
    [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    (E : (Fin m ⊕ Fin m → F) →ₗ[F] K →ₗ[F] Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F)
    (S : Submodule F (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F))
    (hS : ∀ v f, E v f ∈ S) (hsym : ∀ v l f, (E v f).mulVec l = (E l f).mulVec v)
    (halt : ∀ v f, (E v f).mulVec v = 0) (hT : ∀ v f i j, E v f i j = E v f j i)
    (h0 : ∀ v f i, E v f i i = 0)
    (b : K →ₗ[F] (Fin m ⊕ Fin m → F)) (hb : Function.Injective b)
    (hkey : ∀ f l, E l f = 0 → ∑ i, b f i * l i = 0)
    (hbb : ∀ f h, E (fun k => b f k.swap) h = E (fun k => b h k.swap) f)
    (hdim : Module.finrank F S ≤ Module.finrank F K) :
    ∀ v f, ∑ k : Fin m, E v f (.inl k) (.inr k) = 0 := by
  have main : ∀ v0, (∀ v, Module.finrank F (LinearMap.range (E v)) ≤ Module.finrank F (LinearMap.range (E v0))) →
      ∀ f, ∑ k : Fin m, E v0 f (.inl k) (.inr k) = 0 := by
    intro v0 hmax f
    obtain ⟨C, h1, hind, h2, h3, h4, h5⟩ := core E S hS hsym halt hT b hb v0 hmax (fun f _ _ l => hkey f l)
    have hCeq : Submodule.map b (LinearMap.ker (E v0)) = C :=
      Submodule.eq_of_le_of_finrank_le h2 (by omega)
    refine ellzero C ?_ (E v0 f) (hT _ _) (h0 _ _) (h1 f)
    intro c hc
    rw [← hCeq] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    have hg : E v0 g = 0 := hg
    have key : ∀ x : Fin m ⊕ Fin m → F, ∑ k : Fin m, (b g (.inl k) * x (.inr k) + b g (.inr k) * x (.inl k))
        = ∑ k, x k * b g k.swap := by
      intro x
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring
    refine hind _ ?_ ?_ ?_ ?_
    · intro h l
      rw [key]
      have e1 : (E v0 h).mulVec (fun k => b g k.swap) = 0 := by
        rw [hsym, hbb, hsym, hg]; simp
      have e2 : ∑ k, (E v0 h).mulVec l k * b g k.swap = ∑ j, l j * (E v0 h).mulVec (fun k => b g k.swap) j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hT v0 h i j]; ring
      rw [e2, e1]; simp
    · simp
    · intro x y hx hy
      rw [key] at *
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro a x hx
      rw [key] at *
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  obtain ⟨v0, hmax⟩ := exmax E
  intro v f
  obtain ⟨t, ht, hr⟩ := gen2 (E v0) (E v)
  rw [← map_smul, ← map_add] at hr
  have h6 := main (v0 + t • v) (fun w => (hmax w).trans hr) f
  have h7 := main v0 hmax f
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Finset.sum_add_distrib, h7, zero_add, smul_eq_mul, ← Finset.mul_sum] at h6
  exact (mul_eq_zero.1 h6).resolve_left ht

lemma symm_sum {n : Type*} [Fintype n] [LinearOrder n] (F : n → n → ℤ) (h : ∀ k l, F k l = F l k) :
    ∑ k, ∑ l, F k l = ∑ k, F k k + 2 * ∑ k, ∑ l, if k < l then F k l else 0 := by
  have h1 : ∀ k l, F k l = (if k = l then F k l else 0) + (if k < l then F k l else 0) + (if l < k then F l k else 0) := by
    intro k l
    rcases lt_trichotomy k l with h' | h' | h'
    · simp [h', h'.ne, h'.not_gt]
    · simp [h']
    · simp [h', h'.ne', h'.not_gt, h k l]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h1 k l]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if l < k then F l k else 0)]
  simp; ring

lemma dsum {A B K L : Type*} [Fintype A] [Fintype B] [Fintype K] [Fintype L] (c : A → ℤ) (c' : B → ℤ) (a : A → K → ℤ) (b : B → K → ℤ)
    (a2 : A → L → ℤ) (b2 : B → L → ℤ) :
    ∑ i, ∑ j, c i * c' j * ((∑ k, a i k * b j k) * (∑ l, a2 i l * b2 j l)) =
    ∑ k, ∑ l, (∑ i, c i * (a i k * a2 i l)) * (∑ j, c' j * (b j k * b2 j l)) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  have e1 : ∀ i, ∑ j, ∑ k, ∑ l, c i * c' j * (a i l * b j l * (a2 i k * b2 j k)) =
     ∑ l, ∑ k, ∑ j, c i * c' j * (a i l * b j l * (a2 i k * b2 j k)) := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => e1 i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma base {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℤ) (g : ι → ι → ℤ) (σ lam : ℤ)
    (rel : ∀ i j, (q i + q j - g i j)^2 - σ * (q i + q j - g i j) = if i = j then 0 else -2*lam)
    (c : ι → ℤ) (hc : ∑ i, c i = 0) (i : ι) :
    2 * lam * c i = 2 * q i * (∑ j, c j * q j) - 2 * q i * (∑ j, c j * g i j) + ∑ j, c j * (q j ^2 - σ * q j)
      + σ * (∑ j, c j * g i j) - 2 * (∑ j, c j * q j * g i j) + ∑ j, c j * g i j ^ 2 := by
  have h1 : ∑ j, c j * ((q i + q j - g i j)^2 - σ * (q i + q j - g i j)) = 2 * lam * c i := by
    have : ∀ j, c j * ((q i + q j - g i j)^2 - σ * (q i + q j - g i j)) = (-2*lam) * c j + (if i = j then 2 * lam * c j else 0) := by
      intro j
      rw [rel]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
    simp
  have h2 : ∑ j, c j * ((q i + q j - g i j)^2 - σ * (q i + q j - g i j)) = (q i ^2 - σ * q i) * (∑ j, c j) +
     (2 * q i * (∑ j, c j * q j) - 2 * q i * (∑ j, c j * g i j) + ∑ j, c j * (q j ^2 - σ * q j)
      + σ * (∑ j, c j * g i j) - 2 * (∑ j, c j * q j * g i j) + ∑ j, c j * g i j ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← h1, h2, hc]; ring

def epsG {ι n : Type*} [Fintype n] (G' : n → n → ℤ) (x : ι → n → ℤ) (i j : ι) : ℤ :=
  ∑ k, x i k * ∑ l, G' k l * x j l

def sJ {ι n : Type*} {m : ℕ} (P R : Fin m → n) (x : ι → n → ℤ) (i j : ι) : ℤ :=
  ∑ k, x i (P k) * x j (R k) + ∑ k, x i (R k) * x j (P k)

def gG {ι n : Type*} [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ) (x : ι → n → ℤ) (i j : ι) : ℤ :=
  sJ P R x i j + 2 * epsG G' x i j

def qG {ι n : Type*} [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ) (x : ι → n → ℤ) (i : ι) : ℤ :=
  ∑ k, x i (P k) * x i (R k) + epsG G' x i i

def Tm {ι n α : Type*} [Fintype ι] [CommRing α] (x : ι → n → α) (w : ι → α) (k l : n) : α :=
  ∑ i, w i * (x i k * x i l)

lemma eps_lin {ι n : Type*} [Fintype ι] [Fintype n] (G' : n → n → ℤ) (x : ι → n → ℤ) (c : ι → ℤ) (i : ι) :
    ∑ j, c j * epsG G' x i j = ∑ k, x i k * ∑ l, G' k l * ∑ j, c j * x j l := by
  simp only [epsG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma s_lin {ι n : Type*} [Fintype ι] {m : ℕ} (P R : Fin m → n) (x : ι → n → ℤ) (c : ι → ℤ) (i : ι) :
    ∑ j, c j * sJ P R x i j = ∑ k, x i (P k) * (∑ j, c j * x j (R k)) + ∑ k, x i (R k) * (∑ j, c j * x j (P k)) := by
  simp only [sJ, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma g_lin {ι n : Type*} [Fintype ι] [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ) (x : ι → n → ℤ) (c : ι → ℤ) (i : ι) :
    ∑ j, c j * gG P R G' x i j = ∑ k, x i (P k) * (∑ j, c j * x j (R k)) + ∑ k, x i (R k) * (∑ j, c j * x j (P k))
      + 2 * ∑ k, x i k * ∑ l, G' k l * ∑ j, c j * x j l := by
  rw [← eps_lin, ← s_lin]
  simp only [gG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

lemma eps_symm {ι n : Type*} [Fintype n] (G' : n → n → ℤ) (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (i j : ι) :
    epsG G' x i j = epsG G' x j i := by
  simp only [epsG, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hG l k]; ring

lemma s_symm {ι n : Type*} {m : ℕ} (P R : Fin m → n) (x : ι → n → ℤ) (i j : ι) :
    sJ P R x i j = sJ P R x j i := by
  simp only [sJ]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

lemma g_symm {ι n : Type*} [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ) (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (i j : ι) :
    gG P R G' x i j = gG P R G' x j i := by
  rw [gG, gG, s_symm, eps_symm G' hG]

lemma ssq {ι n : Type*} [Fintype ι] {m : ℕ} (P R : Fin m → n) (x : ι → n → ℤ) (c c' : ι → ℤ) :
    ∑ i, ∑ j, c i * c' j * sJ P R x i j ^ 2 =
      ∑ k, ∑ l, (Tm x c (P k) (P l) * Tm x c' (R k) (R l) + Tm x c (R k) (R l) * Tm x c' (P k) (P l))
      + 2 * ∑ k, ∑ l, Tm x c (P k) (R l) * Tm x c' (P l) (R k) := by
  have h : ∀ i j, c i * c' j * sJ P R x i j ^ 2 =
     c i * c' j * ((∑ k, x i (P k) * x j (R k)) * (∑ k, x i (P k) * x j (R k)))
     + c i * c' j * ((∑ k, x i (R k) * x j (P k)) * (∑ k, x i (R k) * x j (P k)))
     + 2 * (c i * c' j * ((∑ k, x i (P k) * x j (R k)) * (∑ k, x i (R k) * x j (P k)))) := by
    intro i j; simp only [sJ]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dsum c c' (fun i k => x i (P k)) (fun i k => x i (R k)) (fun i k => x i (P k)) (fun i k => x i (R k)),
    dsum c c' (fun i k => x i (R k)) (fun i k => x i (P k)) (fun i k => x i (R k)) (fun i k => x i (P k)),
    dsum c c' (fun i k => x i (P k)) (fun i k => x i (R k)) (fun i k => x i (R k)) (fun i k => x i (P k))]
  simp only [Tm]
  congr 2
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

lemma sq_even (a : ℤ) : (2:ℤ) ∣ a * a - a := by
  have := Int.even_mul_pred_self a
  have h := this.two_dvd
  rwa [show a * (a-1) = a * a - a by ring] at h

lemma Tdiag_even {ι n : Type*} [Fintype ι] (x : ι → n → ℤ) (c : ι → ℤ) (k : n) (h : (2:ℤ) ∣ ∑ i, c i * x i k) :
    (2:ℤ) ∣ Tm x c k k := by
  have : Tm x c k k = ∑ i, c i * (x i k * x i k - x i k) + ∑ i, c i * x i k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact dvd_add (Finset.dvd_sum fun i _ => (sq_even _).mul_left _) h

lemma Tsymm {ι n α : Type*} [Fintype ι] [CommRing α] (x : ι → n → α) (c : ι → α) (k l : n) : Tm x c k l = Tm x c l k :=
  Finset.sum_congr rfl fun i _ => by ring

lemma epsdiag_even {ι n : Type*} [Fintype ι] [Fintype n] [LinearOrder n] (G' : n → n → ℤ) (hG : ∀ k l, G' k l = G' l k)
    (x : ι → n → ℤ) (c : ι → ℤ) (h : ∀ k, (2:ℤ) ∣ ∑ i, c i * x i k) :
    (2:ℤ) ∣ ∑ i, c i * epsG G' x i i := by
  have h1 : ∑ i, c i * epsG G' x i i = ∑ k, ∑ l, G' k l * Tm x c k l := by
    simp only [epsG, Tm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, symm_sum _ (fun k l => by rw [hG, Tsymm])]
  exact dvd_add (Finset.dvd_sum fun i _ => (Tdiag_even x c _ (h _)).mul_left _) (dvd_mul_right _ _)

lemma Pint {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (σ lam : ℤ)
    (rel : ∀ i j, (qG P R G' x i + qG P R G' x j - gG P R G' x i j)^2 - σ * (qG P R G' x i + qG P R G' x j - gG P R G' x i j) = if i = j then 0 else -2*lam)
    (c c' : ι → ℤ) (hc : ∑ i, c i = 0) (hc' : ∑ i, c' i = 0) (hx : ∀ k, ∑ i, c i * x i k = 0) (hx' : ∀ k, ∑ i, c' i * x i k = 0) :
    2 * lam * ∑ i, c' i * c i = 2 * (∑ i, c' i * qG P R G' x i) * (∑ i, c i * qG P R G' x i) +
      ∑ i, ∑ j, c' i * c j * sJ P R x i j ^ 2 + 4 * (∑ i, ∑ j, c' i * c j * (sJ P R x i j * epsG G' x i j)
        + ∑ i, ∑ j, c' i * c j * (epsG G' x i j * epsG G' x i j)) := by
  have h0 : ∀ i, ∑ j, c j * gG P R G' x i j = 0 := by
    intro i; rw [g_lin]; simp [hx]
  have h0' : ∀ j, ∑ i, c' i * gG P R G' x i j = 0 := by
    intro j
    rw [Finset.sum_congr rfl fun i _ => by rw [g_symm P R G' hG x i j], g_lin]; simp [hx']
  have h1 := fun i => base _ _ σ lam rel c hc i
  have h2 : ∑ i, c' i * (2 * lam * c i) = ∑ i, c' i * (2 * qG P R G' x i * (∑ j, c j * qG P R G' x j)
      + ∑ j, c j * (qG P R G' x j ^2 - σ * qG P R G' x j) - 2 * (∑ j, c j * qG P R G' x j * gG P R G' x i j) + ∑ j, c j * gG P R G' x i j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, h0 i]; ring
  have h3 : ∑ i, c' i * (∑ j, c j * qG P R G' x j * gG P R G' x i j) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_congr rfl fun i _ => show c' i * (c j * qG P R G' x j * gG P R G' x i j) = (c j * qG P R G' x j) * (c' i * gG P R G' x i j) by ring,
      ← Finset.mul_sum, h0' j, mul_zero]
  have h4 : ∑ i, c' i * (∑ j, c j * gG P R G' x i j ^ 2) = ∑ i, ∑ j, c' i * c j * sJ P R x i j ^ 2 + 4 * (∑ i, ∑ j, c' i * c j * (sJ P R x i j * epsG G' x i j)
        + ∑ i, ∑ j, c' i * c j * (epsG G' x i j * epsG G' x i j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [gG]; ring
  have h5 : ∑ i, c' i * (2 * lam * c i) = 2 * lam * ∑ i, c' i * c i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h6 : ∑ i, c' i * (2 * qG P R G' x i * (∑ j, c j * qG P R G' x j)
      + ∑ j, c j * (qG P R G' x j ^2 - σ * qG P R G' x j) - 2 * (∑ j, c j * qG P R G' x j * gG P R G' x i j) + ∑ j, c j * gG P R G' x i j ^ 2)
      = 2 * (∑ i, c' i * qG P R G' x i) * (∑ i, c i * qG P R G' x i) + (∑ i, c' i) * (∑ j, c j * (qG P R G' x j ^2 - σ * qG P R G' x j))
       - 2 * (∑ i, c' i * (∑ j, c j * qG P R G' x j * gG P R G' x i j)) + ∑ i, c' i * (∑ j, c j * gG P R G' x i j ^ 2) := by
    generalize (∑ j, c j * qG P R G' x j) = A
    generalize (∑ j, c j * (qG P R G' x j ^2 - σ * qG P R G' x j)) = B
    simp only [Finset.sum_mul, Finset.mul_sum (Finset.univ : Finset ι) (fun i => c' i * _), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← h5, h2, h6, hc', h3, h4]; ring

/-- the polar form -/
def Pf {n α : Type*} [CommRing α] {m : ℕ} (P R : Fin m → n) (A B : n → n → α) : α :=
  (∑ k, A (P k) (R k)) * (∑ k, B (P k) (R k)) + ∑ k, ∑ l, A (P k) (R l) * B (P l) (R k)
   + ∑ k, ∑ l, if k < l then A (P k) (P l) * B (R k) (R l) + A (R k) (R l) * B (P k) (P l) else 0

def Qf {n α : Type*} [CommRing α] {m : ℕ} (P R : Fin m → n) (A : n → n → α) : α :=
  ∑ k, A (P k) (R k) + ∑ k, ∑ l, if k < l then A (P k) (R k) * A (P l) (R l) + A (P k) (R l) * A (P l) (R k)
     + A (P k) (P l) * A (R k) (R l) else 0

lemma hq_split {ι n : Type*} [Fintype ι] [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ) (x : ι → n → ℤ) (c : ι → ℤ) :
    ∑ i, c i * qG P R G' x i = ∑ k, Tm x c (P k) (R k) + ∑ i, c i * epsG G' x i i := by
  simp only [qG, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Tm]
  rw [Finset.sum_comm]

lemma Pmod {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [LinearOrder n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1)
    (rel : ∀ i j, (qG P R G' x i + qG P R G' x j - gG P R G' x i j)^2 - σ * (qG P R G' x i + qG P R G' x j - gG P R G' x i j) = if i = j then 0 else -2*lam)
    (c c' : ι → ℤ) (hc : ∑ i, c i = 0) (hc' : ∑ i, c' i = 0) (hx : ∀ k, ∑ i, c i * x i k = 0) (hx' : ∀ k, ∑ i, c' i * x i k = 0) :
    (2:ℤ) ∣ ∑ i, c' i * c i - Pf P R (Tm x c') (Tm x c) := by
  have h := Pint P R G' hG x σ lam rel c c' hc hc' hx hx'
  rw [ssq, hq_split, hq_split] at h
  obtain ⟨e1, he1⟩ := epsdiag_even G' hG x c (fun k => by rw [hx k]; exact dvd_zero _)
  obtain ⟨e2, he2⟩ := epsdiag_even G' hG x c' (fun k => by rw [hx' k]; exact dvd_zero _)
  rw [symm_sum _ (fun k l => by rw [Tsymm x c' (P k), Tsymm x c (R k), Tsymm x c' (R k), Tsymm x c (P k)])] at h
  have h4 : (4:ℤ) ∣ ∑ k, (Tm x c' (P k) (P k) * Tm x c (R k) (R k) + Tm x c' (R k) (R k) * Tm x c (P k) (P k)) := by
    refine Finset.dvd_sum fun k _ => ?_
    have a1 := fun k => Tdiag_even x c k (by rw [hx k]; exact dvd_zero _)
    have a2 := fun k => Tdiag_even x c' k (by rw [hx' k]; exact dvd_zero _)
    exact dvd_add (mul_dvd_mul (a2 (P k)) (a1 (R k))) (mul_dvd_mul (a2 (R k)) (a1 (P k)))
  obtain ⟨e3, he3⟩ := h4
  obtain ⟨u, hu⟩ : ∃ u, lam = 2 * u + 1 := ⟨lam / 2, by omega⟩
  rw [he1, he2, he3, hu] at h
  simp only [Pf]
  generalize (∑ i, ∑ j, c' i * c j * (sJ P R x i j * epsG G' x i j)
        + ∑ i, ∑ j, c' i * c j * (epsG G' x i j * epsG G' x i j)) = Z at h
  generalize ∑ i, c' i * c i = S at *
  generalize ∑ k, Tm x c' (P k) (R k) = a at *
  generalize ∑ k, Tm x c (P k) (R k) = b at *
  refine ⟨-(u * S) + a * e1 + b * e2 + 2 * e1 * e2 + e3 + Z, ?_⟩
  linarith

lemma symm_par {ι : Type*} [Fintype ι] [LinearOrder ι] (c : ι → ℤ) (S : ι → ι → ℤ) (hS : ∀ i j, S i j = S j i)
   (h : (2:ℤ) ∣ ∑ i, c i * S i i) : (2:ℤ) ∣ ∑ i, ∑ j, c i * c j * S i j := by
  rw [symm_sum _ (fun i j => by rw [hS i j]; ring)]
  refine dvd_add ?_ (dvd_mul_right _ _)
  have : ∑ i, c i * c i * S i i = ∑ i, (c i * c i - c i) * S i i + ∑ i, c i * S i i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact dvd_add (Finset.dvd_sum fun i _ => (sq_even _).mul_right _) h

lemma eps_par {ι n : Type*} [Fintype n] [LinearOrder n] (G' : n → n → ℤ) (hG : ∀ k l, G' k l = G' l k)
    (x : ι → n → ℤ) (i : ι) : (2:ℤ) ∣ epsG G' x i i - ∑ k, G' k k * x i k := by
  have h1 : epsG G' x i i = ∑ k, ∑ l, G' k l * (x i k * x i l) := by
    simp only [epsG, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, symm_sum _ (fun k l => by rw [hG]; ring), add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun k _ => ?_) (dvd_mul_right _ _)
  rw [← mul_sub]
  exact (sq_even _).mul_left _

lemma Qmod {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1)
    (rel : ∀ i j, (qG P R G' x i + qG P R G' x j - gG P R G' x i j)^2 - σ * (qG P R G' x i + qG P R G' x j - gG P R G' x i j) = if i = j then 0 else -2*lam)
    (c : ι → ℤ) (hc : ∑ i, c i = 0) (hx : ∀ k, ∑ i, c i * x i k = 0) :
    (4:ℤ) ∣ ∑ i, c i * c i - 2 * Qf P R (Tm x c) := by
  have h := Pint P R G' hG x σ lam rel c c hc hc hx hx
  have b1 : (2:ℤ) ∣ ∑ i, ∑ j, c i * c j * (sJ P R x i j * epsG G' x i j) := by
    apply symm_par c _ (fun i j => by rw [s_symm, eps_symm G' hG])
    refine Finset.dvd_sum fun i _ => ?_
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _
    refine ⟨∑ k, x i (P k) * x i (R k), ?_⟩
    simp only [sJ, two_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have b2 : (2:ℤ) ∣ ∑ i, ∑ j, c i * c j * (epsG G' x i j * epsG G' x i j) := by
    apply symm_par c _ (fun i j => by rw [eps_symm G' hG])
    have := epsdiag_even G' hG x c (fun k => by rw [hx k]; exact dvd_zero _)
    have e : ∑ i, c i * (epsG G' x i i * epsG G' x i i) = ∑ i, c i * (epsG G' x i i * epsG G' x i i - epsG G' x i i) + ∑ i, c i * epsG G' x i i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact dvd_add (Finset.dvd_sum fun i _ => (sq_even _).mul_left _) this
  have b3 : (2:ℤ) ∣ ∑ i, c i * c i := by
    have e : ∑ i, c i * c i = ∑ i, (c i * c i - c i) + ∑ i, c i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hc, add_zero]
    exact Finset.dvd_sum fun i _ => sq_even _
  rw [ssq, hq_split] at h
  obtain ⟨e1, he1⟩ := epsdiag_even G' hG x c (fun k => by rw [hx k]; exact dvd_zero _)
  obtain ⟨z1, hz1⟩ := b1
  obtain ⟨z2, hz2⟩ := b2
  obtain ⟨s, hs⟩ := b3
  obtain ⟨u, hu⟩ : ∃ u, lam = 2 * u + 1 := ⟨lam / 2, by omega⟩
  have h4 : (4:ℤ) ∣ ∑ k, (Tm x c (P k) (P k) * Tm x c (R k) (R k)) := by
    refine Finset.dvd_sum fun k _ => ?_
    have a1 := fun k => Tdiag_even x c k (by rw [hx k]; exact dvd_zero _)
    exact (mul_dvd_mul (a1 (P k)) (a1 (R k)))
  obtain ⟨e3, he3⟩ := h4
  have k1 : (∑ k, Tm x c (P k) (R k)) * (∑ k, Tm x c (P k) (R k)) = ∑ k, ∑ l, Tm x c (P k) (R k) * Tm x c (P l) (R l) := by
    rw [Finset.sum_mul_sum]
  have k2 : (∑ k, Tm x c (P k) (R k)) * (∑ k, Tm x c (P k) (R k)) + ∑ k, ∑ l, Tm x c (P k) (R l) * Tm x c (P l) (R k)
     + ∑ k, ∑ l, Tm x c (P k) (P l) * Tm x c (R k) (R l) =
      2 * ∑ k, (Tm x c (P k) (R k) * Tm x c (P k) (R k)) + 4 * e3 + 2 * ∑ k, ∑ l, if k < l then Tm x c (P k) (R k) * Tm x c (P l) (R l) + Tm x c (P k) (R l) * Tm x c (P l) (R k)
     + Tm x c (P k) (P l) * Tm x c (R k) (R l) else 0 := by
    rw [k1]
    simp only [← Finset.sum_add_distrib]
    rw [symm_sum _ (fun k l => by rw [Tsymm x c (P k) (P l), Tsymm x c (R k) (R l)]; ring)]
    rw [← he3]
    simp only [Finset.sum_add_distrib]
    ring
  have k3 : (2:ℤ) ∣ ∑ k, (Tm x c (P k) (R k) * Tm x c (P k) (R k)) - ∑ k, Tm x c (P k) (R k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => sq_even _
  obtain ⟨e4, he4⟩ := k3
  have k4 : ∑ k, ∑ l, (Tm x c (P k) (P l) * Tm x c (R k) (R l) + Tm x c (R k) (R l) * Tm x c (P k) (P l)) =
      2 * ∑ k, ∑ l, Tm x c (P k) (P l) * Tm x c (R k) (R l) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [k4, he1, hz1, hz2, hs, hu] at h
  rw [hs]
  simp only [Qf]
  generalize (∑ k, ∑ l, if k < l then Tm x c (P k) (R k) * Tm x c (P l) (R l) + Tm x c (P k) (R l) * Tm x c (P l) (R k)
     + Tm x c (P k) (P l) * Tm x c (R k) (R l) else 0) = V at *
  generalize ∑ k, Tm x c (P k) (R k) = a at *
  refine ⟨-(u * s) + a * e1 + e1 * e1 + e3 + e4 + z1 + z2, ?_⟩
  linarith

lemma bil {ι n : Type*} [Fintype ι] [Fintype n] (x : ι → n → ℤ) (c : ι → ℤ) (a b : n → ℤ) :
    ∑ j, c j * ((∑ k, a k * x j k) * (∑ l, b l * x j l)) = ∑ k, ∑ l, a k * b l * Tm x c k l := by
  have := dsum (fun _ : Unit => (1:ℤ)) c (fun _ k => a k) x (fun _ k => b k) x
  simpa [Tm] using this

lemma lin1 {ι n : Type*} [Fintype ι] [Fintype n] (x : ι → n → ℤ) (c : ι → ℤ) (a : n → ℤ) :
    ∑ j, c j * (∑ k, a k * x j k) = ∑ k, a k * ∑ j, c j * x j k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_even {n : Type*} [Fintype n] [LinearOrder n] (H : n → n → ℤ) (hH : ∀ k l, H k l = H l k) (hd : ∀ k, (2:ℤ) ∣ H k k)
    (S : n → n → ℤ) (hS : ∀ k l, S k l = S l k) : (2:ℤ) ∣ ∑ k, ∑ l, S k l * H k l := by
  rw [symm_sum _ (fun k l => by rw [hH, hS])]
  exact dvd_add (Finset.dvd_sum fun i _ => (hd _).mul_left _) (dvd_mul_right _ _)

lemma C2 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (G' : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → (Fin m ⊕ Fin m) → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1) (hσ : σ % 2 = 1)
    (rel : ∀ i j, (qG .inl .inr G' x i + qG .inl .inr G' x j - gG .inl .inr G' x i j)^2 - σ * (qG .inl .inr G' x i + qG .inl .inr G' x j - gG .inl .inr G' x i j) = if i = j then 0 else -2*lam)
    (c : ι → ℤ) (u : (Fin m ⊕ Fin m) → ℤ) (H : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ) (hc : ∑ i, c i = 0) (hx : ∀ k, ∑ i, c i * x i k = 2 * u k)
    (hH : ∀ k l, Tm x c k l = 2 * H k l) (hd : ∀ k, (2:ℤ) ∣ H k k)
    (α : ℤ) (β : (Fin m ⊕ Fin m) → ℤ) (hq : ∀ i, (2:ℤ) ∣ qG .inl .inr G' x i - (α + ∑ k, β k * x i k)) :
    (∀ i, (2:ℤ) ∣ c i - (∑ k : Fin m, H (.inl k) (.inr k) + ∑ k, u k.swap * x i k)) ∧
    ∀ v : (Fin m ⊕ Fin m) → ℤ, (4:ℤ) ∣ ∑ i, (c i * ∑ k, v k * x i k)^2 - 2 * (∑ k, v k * u k
      + (∑ k : Fin m, H (.inl k) (.inr k)) * (∑ k, v k * u k) + ∑ k, ∑ l, v k * u l.swap * H k l
      + (∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inl k) (.inl l) * Tm x (fun i => c i * ∑ k, v k * x i k) (.inr k) (.inr l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inr k) (.inr l) * Tm x (fun i => c i * ∑ k, v k * x i k) (.inl k) (.inl l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, H (.inl k) (.inr l) * Tm x (fun i => c i * ∑ k, v k * x i k) (.inr k) (.inl l))) := by
  letI : LinearOrder (Fin m ⊕ Fin m) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have hHs : ∀ k l, H k l = H l k := by
    intro k l
    have := hH k l; rw [Tsymm, hH] at this; omega
  have hsJ : ∀ i j, sJ .inl .inr x i j = ∑ k, x i k.swap * x j k := by
    intro i j
    rw [Fintype.sum_sum_type, sJ, add_comm]; rfl
  have heps : ∀ i j, epsG G' x i j = ∑ l, (∑ k, x i k * G' k l) * x j l := by
    intro i j
    simp only [epsG, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  choose w hw using hq
  have hq' : ∀ i, qG .inl .inr G' x i = α + ∑ k, β k * x i k + 2 * w i := fun i => by have := hw i; linarith
  have bilH : ∀ a b : (Fin m ⊕ Fin m) → ℤ, ∑ j, c j * ((∑ k, a k * x j k) * (∑ l, b l * x j l)) = 2 * ∑ k, ∑ l, a k * b l * H k l := by
    intro a b
    rw [bil]
    simp only [hH, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have linu : ∀ a : (Fin m ⊕ Fin m) → ℤ, ∑ j, c j * (∑ k, a k * x j k) = 2 * ∑ k, a k * u k := by
    intro a
    rw [lin1]
    simp only [hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  set jj := ∑ k : Fin m, H (.inl k) (.inr k) with hjj
  -- h
  obtain ⟨e, he⟩ : ∃ e, ∑ i, c i * qG .inl .inr G' x i = 2 * jj + 4 * e := by
    obtain ⟨e, he⟩ := quad_even H hHs hd G' hG
    refine ⟨e, ?_⟩
    rw [hq_split]
    have h1 : ∑ i, c i * epsG G' x i i = 2 * ∑ k, ∑ l, G' k l * H k l := by
      have : ∀ i, c i * epsG G' x i i = ∑ k, ∑ l, G' k l * (c i * (x i k * x i l)) := by
        intro i
        simp only [epsG, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      have := hH k l
      simp only [Tm] at this
      rw [this]; ring
    rw [h1, he, hjj, Finset.mul_sum]
    simp only [hH]; ring
  obtain ⟨s', hs'⟩ : ∃ u, σ = 2 * u + 1 := ⟨σ / 2, by omega⟩
  obtain ⟨l', hl'⟩ : ∃ u, lam = 2 * u + 1 := ⟨lam / 2, by omega⟩
  obtain ⟨j2, hj2⟩ : ∃ j2, ∑ j, c j * (qG .inl .inr G' x j ^2 - σ * qG .inl .inr G' x j) = 2 * (jj + 2 * j2) := by
    obtain ⟨y, hy⟩ := quad_even H hHs hd (fun k l => β k * β l) (fun k l => by ring)
    have h1 : ∑ j, c j * (qG .inl .inr G' x j ^2 - σ * qG .inl .inr G' x j) = ∑ j, c j * (qG .inl .inr G' x j ^2) - σ * ∑ j, c j * qG .inl .inr G' x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ j, c j * (qG .inl .inr G' x j ^2) = α^2 * (∑ j, c j) + 2 * α * ∑ j, c j * (∑ k, β k * x j k) +
       ∑ j, c j * ((∑ k, β k * x j k) * (∑ k, β k * x j k)) + 4 * ∑ j, c j * ((α + ∑ k, β k * x j k) * w j + w j ^ 2) := by
      simp only [hq', Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine ⟨α * (∑ k, β k * u k) + y + (∑ j, c j * ((α + ∑ k, β k * x j k) * w j + w j ^ 2)) - s' * jj - σ * e - jj, ?_⟩
    rw [h1, h2, hc, linu, bilH, hy, he, hs']; ring
  obtain ⟨L, hL⟩ : ∃ L : (Fin m ⊕ Fin m) → ℤ, ∀ i, ∑ j, c j * qG .inl .inr G' x j * gG .inl .inr G' x i j = 2 * ∑ k, L k * x i k := by
    have h1 : ∀ k, ∃ r, ∑ j, c j * qG .inl .inr G' x j * x j k = 2 * r := by
      intro k
      refine ⟨α * u k + ∑ l, β l * H l k + ∑ j, c j * w j * x j k, ?_⟩
      have h2 : ∑ j, c j * ((∑ l, β l * x j l) * x j k) = 2 * ∑ l, β l * H l k := by
        have := bilH β (Pi.single k 1)
        simpa [Pi.single_apply] using this
      have h3 : ∑ j, c j * qG .inl .inr G' x j * x j k = α * ∑ j, c j * x j k + ∑ j, c j * ((∑ l, β l * x j l) * x j k) + 2 * ∑ j, c j * w j * x j k := by
        simp only [hq', Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3, h2, hx]; ring
    choose r hr using h1
    refine ⟨fun k => r k.swap + 2 * ∑ l, G' k l * r l, fun i => ?_⟩
    rw [g_lin]
    simp only [hr]
    have e1 : ∑ k, (r k.swap + 2 * ∑ l, G' k l * r l) * x i k = ∑ k : Fin m, x i (.inl k) * r (.inr k) + ∑ k : Fin m, x i (.inr k) * r (.inl k)
        + 2 * ∑ k, x i k * ∑ l, G' k l * r l := by
      have : ∑ k : (Fin m ⊕ Fin m), x i k * r k.swap = ∑ k : Fin m, x i (.inl k) * r (.inr k) + ∑ k : Fin m, x i (.inr k) * r (.inl k) := by
        rw [Fintype.sum_sum_type]; rfl
      rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    have e2 : ∀ k, ∑ l, G' k l * (2 * r l) = 2 * ∑ l, G' k l * r l := by
      intro k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e2]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨B, hB⟩ : ∃ B : (Fin m ⊕ Fin m) → ℤ, ∀ i, ∑ j, c j * gG .inl .inr G' x i j = 2 * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k) := by
    refine ⟨fun k => ∑ l, G' k l * u l, fun i => ?_⟩
    rw [g_lin]
    simp only [hx]
    have : ∑ k : (Fin m ⊕ Fin m), u k.swap * x i k = ∑ k : Fin m, x i (.inl k) * u (.inr k) + ∑ k : Fin m, x i (.inr k) * u (.inl k) := by
      rw [Fintype.sum_sum_type]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this]
    have e2 : ∀ k, ∑ l, G' k l * (2 * u l) = 2 * ∑ l, G' k l * u l := by
      intro k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e2]
    simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨Z, hZ⟩ : ∃ Z : ι → ℤ, ∀ i, ∑ j, c j * gG .inl .inr G' x i j ^ 2 = 2 * (∑ k, ∑ l, x i k.swap * x i l.swap * H k l) + 8 * Z i := by
    refine ⟨fun i => ∑ k, ∑ l, x i k.swap * (∑ k', x i k' * G' k' l) * H k l + ∑ k, ∑ l, (∑ k', x i k' * G' k' k) * (∑ k', x i k' * G' k' l) * H k l, fun i => ?_⟩
    have h1 : ∑ j, c j * gG .inl .inr G' x i j ^ 2 = ∑ j, c j * ((∑ k, x i k.swap * x j k) * (∑ k, x i k.swap * x j k))
       + 4 * ∑ j, c j * ((∑ k, x i k.swap * x j k) * (∑ l, (∑ k, x i k * G' k l) * x j l)) + 4 * ∑ j, c j * ((∑ l, (∑ k, x i k * G' k l) * x j l) * (∑ l, (∑ k, x i k * G' k l) * x j l)) := by
      simp only [gG, hsJ, heps]
      simp only [Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, bilH (fun k => x i k.swap) (fun k => x i k.swap), bilH (fun k => x i k.swap), bilH]; ring
  have main : ∀ i, lam * c i = qG .inl .inr G' x i * (2 * jj + 4 * e) - 2 * (qG .inl .inr G' x i * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k))
      + (jj + 2 * j2) + σ * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k) - 2 * ∑ k, L k * x i k + ∑ k, ∑ l, x i k.swap * x i l.swap * H k l + 4 * Z i := by
    intro i
    have := base _ _ σ lam rel c hc i
    rw [he, hB, hj2, hL, hZ] at this
    linarith
  have first : ∀ i, (2:ℤ) ∣ c i - (jj + ∑ k, u k.swap * x i k) := by
    intro i
    obtain ⟨y, hy⟩ := quad_even H hHs hd (fun k l => x i k.swap * x i l.swap) (fun k l => by ring)
    have := main i
    rw [hy, hl', hs'] at this
    refine ⟨-(l' * c i) + qG .inl .inr G' x i * (jj + 2 * e) - (qG .inl .inr G' x i * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k)) + j2 + s' * (∑ k, u k.swap * x i k) + (2 * s' + 1) * (∑ k, B k * x i k)
       - ∑ k, L k * x i k + y + 2 * Z i, ?_⟩
    linarith
  refine ⟨first, fun v => ?_⟩
  choose f hf using first
  have hsq : ∀ a : ℤ, ∃ s, a * a - a = 2 * s := fun a => sq_even a
  choose s hs using fun i => hsq (c i)
  choose t2 ht2 using fun i => hsq (∑ k, v k * x i k)
  obtain ⟨b, hb⟩ : ∃ b, ∑ i, c i * (∑ k, v k * x i k) * qG .inl .inr G' x i = 2 * b := by
    refine ⟨α * (∑ k, v k * u k) + ∑ k, ∑ l, v k * β l * H k l + ∑ i, c i * (∑ k, v k * x i k) * w i, ?_⟩
    have : ∑ i, c i * (∑ k, v k * x i k) * qG .inl .inr G' x i = α * ∑ i, c i * (∑ k, v k * x i k)
       + ∑ i, c i * ((∑ k, v k * x i k) * (∑ k, β k * x i k)) + 2 * ∑ i, c i * (∑ k, v k * x i k) * w i := by
      simp only [hq', Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, linu, bilH]; ring
  obtain ⟨d, hd'⟩ : ∃ d, ∑ i, c i * (∑ k, v k * x i k) * (qG .inl .inr G' x i * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k)) = 2 * d := by
    refine ⟨∑ i, s i * (∑ k, v k * x i k) * qG .inl .inr G' x i + (1 - jj) * b +
      ∑ i, c i * (∑ k, v k * x i k) * qG .inl .inr G' x i * (∑ k, B k * x i k - f i), ?_⟩
    have : ∑ i, c i * (∑ k, v k * x i k) * (qG .inl .inr G' x i * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k))
       = 2 * ∑ i, s i * (∑ k, v k * x i k) * qG .inl .inr G' x i + (1 - jj) * ∑ i, c i * (∑ k, v k * x i k) * qG .inl .inr G' x i
         + 2 * ∑ i, c i * (∑ k, v k * x i k) * qG .inl .inr G' x i * (∑ k, B k * x i k - f i) := by
      simp only [Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := hf i
      have h2 := hs i
      have h3 : ∑ k, u k.swap * x i k = c i - jj - 2 * f i := by linarith
      rw [h3]
      linear_combination ((∑ k, v k * x i k) * qG .inl .inr G' x i) * h2
    rw [this, hb]; ring
  obtain ⟨a, ha⟩ : ∃ a, ∑ i, c i * c i * (∑ k, v k * x i k) = 2 * a := by
    refine ⟨∑ i, s i * (∑ k, v k * x i k) + ∑ k, v k * u k, ?_⟩
    have : ∑ i, c i * c i * (∑ k, v k * x i k) = 2 * ∑ i, s i * (∑ k, v k * x i k) + ∑ i, c i * (∑ k, v k * x i k) := by
      simp only [Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (∑ k, v k * x i k) * hs i
    rw [this, linu]; ring
  obtain ⟨y, hy⟩ := quad_even H hHs hd (fun k l => v k * v l) (fun k l => by ring)
  have hS2 : ∑ i, (c i * ∑ k, v k * x i k)^2 = 2 * a + 4 * (∑ i, s i * t2 i) + 4 * y - 2 * ∑ k, v k * u k := by
    have : ∑ i, (c i * ∑ k, v k * x i k)^2 = ∑ i, c i * c i * (∑ k, v k * x i k) + 4 * (∑ i, s i * t2 i) +
       ∑ i, c i * ((∑ k, v k * x i k) * (∑ k, v k * x i k)) - ∑ i, c i * (∑ k, v k * x i k) := by
      simp only [Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := hs i
      have h2 := ht2 i
      generalize (∑ k, v k * x i k) = T at *
      linear_combination (T * T - T) * h1 + 2 * s i * h2
    rw [this, ha, bilH, hy, linu]; ring
  have hτ : ∑ i, c i * (∑ k, v k * x i k) * (∑ k, ∑ l, x i k.swap * x i l.swap * H k l) =
      ∑ k, ∑ l, H k l * Tm x (fun i => c i * ∑ k, v k * x i k) k.swap l.swap := by
    simp only [Tm, Finset.mul_sum (Finset.univ : Finset ι)]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize (∑ k, v k * x i k) = T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hct : ∀ k, (2:ℤ) ∣ Tm x (fun i => c i * ∑ k, v k * x i k) k k := by
    intro k
    apply Tdiag_even
    refine ⟨∑ l, v l * H l k, ?_⟩
    have := bilH v (Pi.single k 1)
    simpa [Pi.single_apply, mul_assoc] using this
  have hτs : ∀ k l, Tm x (fun i => c i * ∑ k, v k * x i k) k l = Tm x (fun i => c i * ∑ k, v k * x i k) l k := fun k l => Tsymm _ _ _ _
  set τ := Tm x (fun i => c i * ∑ k, v k * x i k) with hτdef
  obtain ⟨f1, hf1⟩ : (4:ℤ) ∣ ∑ k : Fin m, H (.inl k) (.inl k) * τ (.inr k) (.inr k) :=
    Finset.dvd_sum fun k _ => mul_dvd_mul (hd _) (hct _)
  obtain ⟨f2, hf2⟩ : (4:ℤ) ∣ ∑ k : Fin m, H (.inr k) (.inr k) * τ (.inl k) (.inl k) :=
    Finset.dvd_sum fun k _ => mul_dvd_mul (hd _) (hct _)
  have hblock : ∑ k, ∑ l, H k l * τ k.swap l.swap = 4 * (f1 + f2) + 2 *
      (∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inl k) (.inl l) * τ (.inr k) (.inr l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inr k) (.inr l) * τ (.inl k) (.inl l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, H (.inl k) (.inr l) * τ (.inr k) (.inl l)) := by
    simp only [Fintype.sum_sum_type, Sum.swap_inl, Sum.swap_inr, Finset.sum_add_distrib]
    rw [symm_sum (fun k l : Fin m => H (.inl k) (.inl l) * τ (.inr k) (.inr l)) (fun k l => by rw [hHs, hτs]),
      symm_sum (fun k l : Fin m => H (.inr k) (.inr l) * τ (.inl k) (.inl l)) (fun k l => by rw [hHs, hτs]), hf1, hf2]
    have : ∑ k : Fin m, ∑ l : Fin m, H (.inr k) (.inl l) * τ (.inl k) (.inr l) = ∑ k : Fin m, ∑ l : Fin m, H (.inl k) (.inr l) * τ (.inr k) (.inl l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hHs, hτs]
    rw [this]; ring
  generalize (∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inl k) (.inl l) * τ (.inr k) (.inr l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inr k) (.inr l) * τ (.inl k) (.inl l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, H (.inl k) (.inr l) * τ (.inr k) (.inl l)) = Th at *
  have hsum : lam * ∑ i, c i * c i * (∑ k, v k * x i k) = (2 * jj + 4 * e) * (∑ i, c i * (∑ k, v k * x i k) * qG .inl .inr G' x i)
     - 2 * (∑ i, c i * (∑ k, v k * x i k) * (qG .inl .inr G' x i * (∑ k, u k.swap * x i k + 2 * ∑ k, B k * x i k)))
     + (jj + 2 * j2) * (∑ i, c i * (∑ k, v k * x i k)) + σ * (∑ i, c i * ((∑ k, v k * x i k) * (∑ k, u k.swap * x i k)))
     + 2 * σ * (∑ i, c i * ((∑ k, v k * x i k) * (∑ k, B k * x i k))) - 2 * (∑ i, c i * ((∑ k, v k * x i k) * (∑ k, L k * x i k)))
     + ∑ i, c i * (∑ k, v k * x i k) * (∑ k, ∑ l, x i k.swap * x i l.swap * H k l) + 4 * ∑ i, c i * (∑ k, v k * x i k) * Z i := by
    simp only [Finset.mul_sum (Finset.univ : Finset ι), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (c i * ∑ k, v k * x i k) * main i
  rw [ha, hb, hd', linu, bilH, bilH, bilH, hτ, hblock, hl', hs'] at hsum
  rw [hS2]
  refine ⟨-(l' * a) + jj * b + 2 * e * b - d + j2 * (∑ k, v k * u k) + s' * (∑ k, ∑ l, v k * u l.swap * H k l) + (2 * s' + 1) * (∑ k, ∑ l, v k * B l * H k l)
    - (∑ k, ∑ l, v k * L l * H k l) + (f1 + f2) + ∑ i, c i * (∑ k, v k * x i k) * Z i + ∑ i, s i * t2 i + y - ∑ k, v k * u k, ?_⟩
  linear_combination hsum

lemma dvd2_cast {a b : ℤ} (h : (2:ℤ) ∣ a - b) : (a : ZMod 2) = b := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).2 (by exact_mod_cast h)
  push_cast at this
  exact sub_eq_zero.1 this

lemma cast_dvd2 {a b : ℤ} (h : (a : ZMod 2) = b) : (2:ℤ) ∣ a - b := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).1 (by push_cast; rw [h, sub_self])
  exact_mod_cast this

lemma Tm_cast {ι n : Type*} [Fintype ι] (x : ι → n → ℤ) (c : ι → ℤ) (w : ι → ZMod 2) (h : ∀ i, (c i : ZMod 2) = w i) (k l : n) :
    ((Tm x c k l : ℤ) : ZMod 2) = Tm (fun i k => (x i k : ZMod 2)) w k l := by
  simp only [Tm]; push_cast; simp only [h]

lemma liftP {ι n : Type*} [Fintype ι] (x : ι → n → ℤ)
    (gen : ∀ (a0 : ℤ) (a : n → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : ι → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k)
    (w : ι → ZMod 2) (h0 : ∑ i, w i = 0) (h1 : ∀ k, ∑ i, w i * (x i k : ZMod 2) = 0) :
    ∃ c : ι → ℤ, (∀ i, (c i : ZMod 2) = w i) ∧ ∑ i, c i = 0 ∧ ∀ k, ∑ i, c i * x i k = 0 := by
  have hz : ∀ a : ZMod 2, ((a.val : ℤ) : ZMod 2) = a := by decide
  obtain ⟨a0, ha0⟩ := cast_dvd2 (a := ∑ i, ((w i).val : ℤ)) (b := 0) (by push_cast [hz]; simpa using h0)
  have h2 := fun k => cast_dvd2 (a := ∑ i, ((w i).val : ℤ) * x i k) (b := 0) (by push_cast; simpa using h1 k)
  choose a ha using h2
  obtain ⟨D, hD, e, he0, he⟩ := gen a0 a
  refine ⟨fun i => D * ((w i).val : ℤ) - 2 * e i, ?_, ?_, ?_⟩
  · intro i
    have hD' : (D : ZMod 2) = 1 := by
      have := dvd2_cast (a := D) (b := 1) (by omega)
      simpa using this
    have h20 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [hD', h20]; simp
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he0]
    linear_combination D * ha0
  · intro k
    have : ∑ i, (D * ((w i).val : ℤ) - 2 * e i) * x i k = D * ∑ i, ((w i).val : ℤ) * x i k - 2 * ∑ i, e i * x i k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, he]
    linear_combination D * ha k

lemma liftK {ι n : Type*} [Fintype ι] (x : ι → n → ℤ)
    (gen : ∀ (a0 : ℤ) (a : n → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : ι → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k)
    (w : ι → ZMod 2) (h0 : ∑ i, w i = 0) (h1 : ∀ k, ∑ i, w i * (x i k : ZMod 2) = 0)
    (h2 : ∀ k l, Tm (fun i k => (x i k : ZMod 2)) w k l = 0) :
    ∃ (c : ι → ℤ) (u : n → ℤ) (H : n → n → ℤ), (∀ i, (c i : ZMod 2) = w i) ∧ ∑ i, c i = 0 ∧ (∀ k, ∑ i, c i * x i k = 2 * u k) ∧
      (∀ k l, Tm x c k l = 2 * H k l) ∧ ∀ k, (2:ℤ) ∣ H k k := by
  obtain ⟨c, hc, hc0, hc1⟩ := liftP x gen w h0 h1
  have h3 : ∀ k l, ∃ H, Tm x c k l = 2 * H := by
    intro k l
    have := cast_dvd2 (a := Tm x c k l) (b := 0) (by rw [Tm_cast x c w hc, h2]; simp)
    obtain ⟨H, hH⟩ := this
    exact ⟨H, by simpa using hH⟩
  choose H0 hH0 using h3
  obtain ⟨D, hD, e, he0, he⟩ := gen 0 (fun k => H0 k k)
  refine ⟨fun i => c i + 2 * e i, fun k => D * H0 k k, fun k l => H0 k l + Tm x e k l, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h20 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h20, hc]; simp
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc0, he0]; ring
  · intro k
    have : ∑ i, (c i + 2 * e i) * x i k = ∑ i, c i * x i k + 2 * ∑ i, e i * x i k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hc1, he]; ring
  · intro k l
    rw [mul_add, ← hH0]
    simp only [Tm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro k
    have h4 : Tm x e k k = ∑ i, e i * (x i k * x i k - x i k) + D * H0 k k := by
      rw [← he k, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨y, hy⟩ : (2:ℤ) ∣ ∑ i, e i * (x i k * x i k - x i k) := Finset.dvd_sum fun i _ => (sq_even _).mul_left _
    obtain ⟨D', hD'⟩ : ∃ u, D = 2 * u + 1 := ⟨D / 2, by omega⟩
    refine ⟨y + (D' + 1) * H0 k k, ?_⟩
    simp only
    rw [h4, hy, hD']; ring

lemma P2 {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [LinearOrder n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1)
    (rel : ∀ i j, (qG P R G' x i + qG P R G' x j - gG P R G' x i j)^2 - σ * (qG P R G' x i + qG P R G' x j - gG P R G' x i j) = if i = j then 0 else -2*lam)
    (gen : ∀ (a0 : ℤ) (a : n → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : ι → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k)
    (w w' : ι → ZMod 2) (h0 : ∑ i, w i = 0) (h1 : ∀ k, ∑ i, w i * (x i k : ZMod 2) = 0)
    (h0' : ∑ i, w' i = 0) (h1' : ∀ k, ∑ i, w' i * (x i k : ZMod 2) = 0) :
    ∑ i, w' i * w i = Pf P R (Tm (fun i k => (x i k : ZMod 2)) w') (Tm (fun i k => (x i k : ZMod 2)) w) := by
  obtain ⟨c, hc, hc0, hc1⟩ := liftP x gen w h0 h1
  obtain ⟨c', hc', hc0', hc1'⟩ := liftP x gen w' h0' h1'
  have := dvd2_cast (Pmod P R G' hG x σ lam hlam rel c c' hc0 hc0' hc1 hc1')
  simp only [Pf] at this ⊢
  push_cast [Tm_cast x c w hc, Tm_cast x c' w' hc', hc, hc'] at this
  exact this

lemma Q2 {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1)
    (rel : ∀ i j, (qG P R G' x i + qG P R G' x j - gG P R G' x i j)^2 - σ * (qG P R G' x i + qG P R G' x j - gG P R G' x i j) = if i = j then 0 else -2*lam)
    (gen : ∀ (a0 : ℤ) (a : n → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : ι → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k)
    (w : ι → ZMod 2) (h0 : ∑ i, w i = 0) (h1 : ∀ k, ∑ i, w i * (x i k : ZMod 2) = 0)
    (c0 : ι → ℤ) (hc0 : ∀ i, (c0 i : ZMod 2) = w i) (q : ℤ) (hq : (4:ℤ) ∣ ∑ i, c0 i ^ 2 - 2 * q) :
    (q : ZMod 2) = Qf P R (Tm (fun i k => (x i k : ZMod 2)) w) := by
  obtain ⟨c, hc, hc0', hc1⟩ := liftP x gen w h0 h1
  have h2 := Qmod P R G' hG x σ lam hlam rel c hc0' hc1
  have h3 := fun i => cast_dvd2 ((hc0 i).trans (hc i).symm)
  choose t ht using h3
  have h4 : ∑ i, c0 i ^ 2 = ∑ i, c i * c i + 4 * ∑ i, (c i * t i + t i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : c0 i = c i + 2 * t i := by linarith [ht i]
    rw [this]; ring
  have h5 : (2:ℤ) ∣ q - Qf P R (Tm x c) := by
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := hq
    refine ⟨a - b + ∑ i, (c i * t i + t i ^ 2), ?_⟩
    rw [h4] at hb
    linarith
  rw [dvd2_cast h5]
  simp only [Qf]
  push_cast [Tm_cast x c w hc]
  try rfl

lemma z2 : (2 : ZMod 2) = 0 := by decide

def psiF {α : Type*} [CommRing α] {m : ℕ} (H τ : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → α) : α :=
  ∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inl k) (.inl l) * τ (.inl k) (.inl l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, (if k < l then H (.inr k) (.inr l) * τ (.inr k) (.inr l) else 0)
      + ∑ k : Fin m, ∑ l : Fin m, H (.inl k) (.inr l) * τ (.inl k) (.inr l)

lemma C3 {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ} (G' : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → (Fin m ⊕ Fin m) → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1) (hσ : σ % 2 = 1)
    (rel : ∀ i j, (qG .inl .inr G' x i + qG .inl .inr G' x j - gG .inl .inr G' x i j)^2 - σ * (qG .inl .inr G' x i + qG .inl .inr G' x j - gG .inl .inr G' x i j) = if i = j then 0 else -2*lam)
    (gen : ∀ (a0 : ℤ) (a : (Fin m ⊕ Fin m) → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : ι → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k)
    (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (hy : y = fun i k => (x i k : ZMod 2))
    (c : ι → ℤ) (u : (Fin m ⊕ Fin m) → ℤ) (H : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ) (hc : ∑ i, c i = 0) (hx : ∀ k, ∑ i, c i * x i k = 2 * u k)
    (hH : ∀ k l, Tm x c k l = 2 * H k l) (hd : ∀ k, (2:ℤ) ∣ H k k)
    (f : ι → ZMod 2) (hf : ∀ i, (c i : ZMod 2) = f i)
    (α : ZMod 2) (β : (Fin m ⊕ Fin m) → ZMod 2) (hq : ∀ i, ∑ k : Fin m, y i (.inl k) * y i (.inr k) = α + ∑ k, β k * y i k) :
    (∀ i, f i = (∑ k : Fin m, (H (.inl k) (.inr k) : ZMod 2) + ∑ k, (u k.swap : ZMod 2) * y i k)) ∧
    ∀ v : (Fin m ⊕ Fin m) → ZMod 2, Qf .inl .inr (Tm y (fun i => f i * ∑ k, v k * y i k)) = (∑ k, v k * u k
      + (∑ k : Fin m, (H (.inl k) (.inr k) : ZMod 2)) * (∑ k, v k * u k) + ∑ k, ∑ l, v k * u l.swap * H k l
      + psiF (fun k l => (H k l : ZMod 2)) (fun k l => Tm y (fun i => f i * ∑ k, v k * y i k) k.swap l.swap)) := by
  letI : LinearOrder (Fin m ⊕ Fin m) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have hz : ∀ a : ZMod 2, ((a.val : ℤ) : ZMod 2) = a := by decide
  have hq' : ∀ i, (2:ℤ) ∣ qG .inl .inr G' x i - ((α.val : ℤ) + ∑ k, ((β k).val + G' k k) * x i k) := by
    intro i
    apply cast_dvd2
    have h1 := dvd2_cast (eps_par G' hG x i)
    have h2 := hq i
    simp only [qG]
    push_cast at h1 ⊢
    rw [h1]
    simp only [hy] at h2
    rw [h2]
    simp [add_mul, Finset.sum_add_distrib, add_assoc]
  obtain ⟨h1, h2⟩ := C2 G' hG x σ lam hlam hσ rel c u H hc hx hH hd _ _ hq'
  constructor
  · intro i
    have := dvd2_cast (h1 i)
    rw [← hf, this, hy]
    push_cast; try rfl
  · intro v
    have h3 := h2 (fun k => ((v k).val : ℤ))
    have hw : ∀ i, ((c i * ∑ k, ((v k).val : ℤ) * x i k : ℤ) : ZMod 2) = f i * ∑ k, v k * y i k := by
      intro i; push_cast; rw [hf]; simp [hy]
    have hfy : ∀ k, ∑ i, f i * y i k = 0 := by
      intro k
      have := congrArg (Int.cast : ℤ → ZMod 2) (hx k)
      push_cast at this
      simpa [hf, hy, z2] using this
    have hT : ∀ k l, ∑ i, f i * (y i k * y i l) = 0 := by
      intro k l
      have := congrArg (Int.cast : ℤ → ZMod 2) (hH k l)
      rw [Tm_cast x c f hf] at this
      push_cast at this
      simpa [Tm, hy, z2] using this
    have s1 : ∑ i, f i * ∑ k, v k * y i k = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_congr rfl fun i _ => show f i * (v k * y i k) = v k * (f i * y i k) by ring, ← Finset.mul_sum, hfy, mul_zero]
    have s2 : ∀ l, ∑ i, f i * (∑ k, v k * y i k) * (x i l : ZMod 2) = 0 := by
      intro l
      have e : ∀ i, f i * (∑ k, v k * y i k) * (x i l : ZMod 2) = ∑ k, v k * (f i * (y i k * y i l)) := by
        intro i
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [hy]; ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, hT, mul_zero]
    beta_reduce at h3
    have h4 := Q2 (Sum.inl : Fin m → Fin m ⊕ Fin m) Sum.inr G' hG x σ lam hlam rel gen (fun i => f i * ∑ k, v k * y i k) s1 s2
      (fun i => c i * ∑ k, ((v k).val : ℤ) * x i k) hw
    have h5 := h4 _ h3
    rw [← hy] at h5
    rw [← h5]
    simp only [psiF, Sum.swap_inl, Sum.swap_inr]
    push_cast [Tm_cast x _ _ hw, hz]
    rw [← hy]
    try rfl

lemma lattice {ι : Type} [Fintype ι] [LinearOrder ι] {d : ℕ} (v : ι → EuclideanSpace ℝ (Fin d)) (N : ι → ι → ℤ)
    (hN : ∀ i j, inner ℝ (v i) (v j) = (N i j : ℝ)) (hNd : ∀ i, (2:ℤ) ∣ N i i) :
    ∃ r ≤ d, ∃ (y : ι → Fin r → ℤ) (G : Fin r → Fin r → ℤ), (∀ k l, G k l = G l k) ∧ (∀ k, (2:ℤ) ∣ G k k) ∧
      (∀ i j, N i j = ∑ k, ∑ l, G k l * (y i k * y j l)) ∧ (∀ i, v i = 0 → y i = 0) ∧
      (∀ a : Fin r → ℤ, ∃ e : ι → ℤ, ∀ k, ∑ i, e i * y i k = a k) := by
  classical
  have hNs : ∀ i j, N i j = N j i := by
    intro i j
    have := real_inner_comm (v i) (v j)
    rw [hN, hN] at this
    exact_mod_cast this.symm
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range v)
  haveI : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  haveI : Module.IsTorsionFree ℤ (EuclideanSpace ℝ (Fin d)) := Equiv.moduleIsTorsionFree ℤ (WithLp.equiv 2 ((i : Fin d) → (fun x => ℝ) i))
  haveI : Module.IsTorsionFree ℤ L := Submodule.instIsTorsionFree L
  haveI : Module.Free ℤ L := inferInstance
  let β := Module.finBasis ℤ L
  set r := Module.finrank ℤ L with hr
  have hA : ∀ k, ∃ A : ι → ℤ, ∑ i, A i • v i = (β k : EuclideanSpace ℝ (Fin d)) := by
    intro k
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).1 (β k).2
  choose A hA using hA
  have inn : ∀ a b : ι → ℤ, inner ℝ (∑ i, a i • v i) (∑ i, b i • v i) = ((∑ i, ∑ j, a i * b j * N i j : ℤ) : ℝ) := by
    intro a b
    rw [sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, inner_smul_right, hN]
    simp; ring
  let G : Fin r → Fin r → ℤ := fun k l => ∑ i, ∑ j, A k i * A l j * N i j
  have hG : ∀ k l, inner ℝ (β k : EuclideanSpace ℝ (Fin d)) (β l : EuclideanSpace ℝ (Fin d)) = (G k l : ℝ) := by
    intro k l
    rw [← hA, ← hA, inn]
  have hy : ∀ i, v i = ∑ k, (β.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ k) • (β k : EuclideanSpace ℝ (Fin d)) := by
    intro i
    have := congrArg (Subtype.val) (β.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have inn2 : ∀ a b : Fin r → ℤ, inner ℝ (∑ i, a i • (β i : EuclideanSpace ℝ (Fin d))) (∑ i, b i • (β i : EuclideanSpace ℝ (Fin d))) = ((∑ i, ∑ j, G i j * (a i * b j) : ℤ) : ℝ) := by
    intro a b
    rw [sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, inner_smul_right, hG]
    simp; ring
  have hGs : ∀ k l, G k l = G l k := by
    intro k l
    have := real_inner_comm (β k : EuclideanSpace ℝ (Fin d)) (β l : EuclideanSpace ℝ (Fin d))
    rw [hG, hG] at this
    exact_mod_cast this.symm
  refine ⟨r, ?_, fun i k => β.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ k, G, hGs, ?_, ?_, ?_, ?_⟩
  · -- rank bound
    have hdet : (Matrix.of G).det ≠ 0 := by
      intro h0
      obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      apply hw
      have h1 : inner ℝ (∑ i, w i • (β i : EuclideanSpace ℝ (Fin d))) (∑ i, w i • (β i : EuclideanSpace ℝ (Fin d))) = (0:ℝ) := by
        rw [inn2]
        have : ∑ i, ∑ j, G i j * (w i * w j) = ∑ i, w i * (Matrix.of G).mulVec w i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.of_apply]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [this, hw0]; simp
      have h2 := inner_self_eq_zero.1 h1
      have h3 : ∑ i, w i • β i = 0 := by
        apply Subtype.ext
        simpa using h2
      funext i
      exact (Fintype.linearIndependent_iff.1 β.linearIndependent) w h3 i
    have hli : LinearIndependent ℝ (fun k => (β k : EuclideanSpace ℝ (Fin d))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 : ((Matrix.of G).map (Int.cast : ℤ → ℝ)).mulVec g = 0 := by
        funext k
        have : inner ℝ (β k : EuclideanSpace ℝ (Fin d)) (∑ i, g i • (β i : EuclideanSpace ℝ (Fin d))) = (0:ℝ) := by rw [hg, inner_zero_right]
        rw [inner_sum] at this
        simp only [inner_smul_right, hG] at this
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ((Matrix.of G).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
        have := (Int.castRingHom ℝ).map_det (Matrix.of G)
        have h3 : ((Matrix.of G).map (Int.cast : ℤ → ℝ)).det = ((Matrix.of G).det : ℝ) := this.symm
        rw [h3]
        exact_mod_cast hdet
      intro i
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h2 h1) i
    simpa using hli.fintype_card_le_finrank
  · intro k
    exact (by
      have : G k k = ∑ i, ∑ j, A k i * A k j * N i j := rfl
      rw [this]
      exact quad_even N hNs hNd (fun i j => A k i * A k j) (fun i j => by ring))
  · intro i j
    have h1 := hN i j
    rw [hy i, hy j, inn2] at h1
    exact_mod_cast h1.symm
  · intro i hi
    funext k
    have : (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : L) = 0 := Subtype.ext hi
    simp only [this]; simp
  · intro a
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (∑ k, a k • β k : L).2
    refine ⟨e, fun k => ?_⟩
    have h1 : ∑ i, e i • (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : L) = ∑ k, a k • β k := by
      apply Subtype.ext
      simpa using he
    have h2 := congrArg (β.coord k) h1
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] at h2
    rw [h2]
    simp [Finsupp.single_apply]

lemma sympl {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (B : V →ₗ[F] V →ₗ[F] F)
    (halt : ∀ v, B v v = 0) (n : ℕ) : ∀ W : Submodule F V, Module.finrank F W ≤ n →
    ∃ (m e : ℕ) (p r : Fin m → V) (z : Fin e → V), 2 * m + e ≤ n ∧
      W ≤ Submodule.span F (Set.range p ∪ Set.range r ∪ Set.range z) ∧ (∀ i, p i ∈ W) ∧ (∀ i, r i ∈ W) ∧ (∀ i, z i ∈ W) ∧
      (∀ i j, B (p i) (p j) = 0) ∧ (∀ i j, B (r i) (r j) = 0) ∧ (∀ i j, B (p i) (r j) = if i = j then 1 else 0) ∧
      (∀ i j, B (p i) (z j) = 0) ∧ (∀ i j, B (r i) (z j) = 0) ∧ (∀ i j, B (z i) (z j) = 0) := by
  have hsk : ∀ u v, B u v = - B v u := by
    intro u v
    have := halt (u + v)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW
  by_cases h0 : ∀ u ∈ W, ∀ v ∈ W, B u v = 0
  · let β := Module.finBasis F W
    refine ⟨0, _, Fin.elim0, Fin.elim0, fun i => (β i : V), by simpa using hW, ?_, fun i => i.elim0, fun i => i.elim0, fun i => (β i).2,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i j => h0 _ (β i).2 _ (β j).2⟩
    intro w hw
    have h1 := congrArg Subtype.val (β.sum_repr ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [← h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  · push Not at h0
    obtain ⟨u, hu, v', hv', huv'⟩ := h0
    obtain ⟨v, hv, huv⟩ : ∃ v ∈ W, B u v = 1 := ⟨(B u v')⁻¹ • v', W.smul_mem _ hv', by simp [huv']⟩
    have hvu : B v u = -1 := by rw [hsk, huv]
    let W' : Submodule F V := W ⊓ LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
    have hW'mem : ∀ w, w ∈ W' ↔ (w ∈ W ∧ B u w = 0) ∧ B v w = 0 := fun w => Iff.rfl
    have hlt1 : W' < W ⊓ LinearMap.ker (B u) := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have : u ∈ W' := by rw [h]; exact ⟨hu, halt u⟩
      have := this.2
      simp [hvu] at this
    have hlt2 : W ⊓ LinearMap.ker (B u) < W := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have : v ∈ W ⊓ LinearMap.ker (B u) := by rw [h]; exact hv
      have := this.2
      simp [huv] at this
    have f1 := Submodule.finrank_lt_finrank_of_lt hlt1
    have f2 := Submodule.finrank_lt_finrank_of_lt hlt2
    obtain ⟨m, e, p, r, z, hc, hsp, hp, hr, hz, h1, h2, h3, h4, h5, h6⟩ := ih (n - 2) (by omega) W' (by omega)
    have pu : ∀ i, B u (p i) = 0 := fun i => (hp i).1.2
    have ru : ∀ i, B u (r i) = 0 := fun i => (hr i).1.2
    have zu : ∀ i, B u (z i) = 0 := fun i => (hz i).1.2
    have pv : ∀ i, B v (p i) = 0 := fun i => (hp i).2
    have rv : ∀ i, B v (r i) = 0 := fun i => (hr i).2
    have zv : ∀ i, B v (z i) = 0 := fun i => (hz i).2
    refine ⟨m + 1, e, Fin.cons u p, Fin.cons v r, z, by omega, ?_, ?_, ?_, fun i => (hz i).1.1, ?_, ?_, ?_, ?_, ?_, h6⟩
    · intro w hw
      have hw' : w - (B u w) • v + (B v w) • u ∈ W' := by
        rw [hW'mem]
        refine ⟨⟨W.add_mem (W.sub_mem hw (W.smul_mem _ hv)) (W.smul_mem _ hu), ?_⟩, ?_⟩
        · simp [huv, halt]
        · simp [hvu, halt]
      have hmono : Submodule.span F (Set.range p ∪ Set.range r ∪ Set.range z) ≤
          Submodule.span F (Set.range (Fin.cons u p : Fin (m+1) → V) ∪ Set.range (Fin.cons v r : Fin (m+1) → V) ∪ Set.range z) := by
        apply Submodule.span_mono
        rw [Fin.range_cons, Fin.range_cons]
        gcongr <;> exact Set.subset_insert _ _
      have hw2 := hmono (hsp hw')
      have hu2 : u ∈ Submodule.span F (Set.range (Fin.cons u p : Fin (m+1) → V) ∪ Set.range (Fin.cons v r : Fin (m+1) → V) ∪ Set.range z) :=
        Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
      have hv2 : v ∈ Submodule.span F (Set.range (Fin.cons u p : Fin (m+1) → V) ∪ Set.range (Fin.cons v r : Fin (m+1) → V) ∪ Set.range z) :=
        Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
      have : w = (w - (B u w) • v + (B v w) • u) + (B u w) • v - (B v w) • u := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.add_mem _ hw2 (Submodule.smul_mem _ _ hv2)) (Submodule.smul_mem _ _ hu2)
    · intro i; refine Fin.cases hu (fun i => (hp i).1.1) i
    · intro i; refine Fin.cases hv (fun i => (hr i).1.1) i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [halt]
      · simp [pu]
      · simp [hsk (p i) u, pu]
      · simp [h1]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [halt]
      · simp [rv]
      · simp [hsk (r i) v, rv]
      · simp [h2]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [huv]
      · simp [ru, (Fin.succ_ne_zero _).symm]
      · simp [hsk (p i) v, pv]
      · simp [h3]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [zu]
      · simp [h4]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [zv]
      · simp [h5]

def Jn {m e : ℕ} : ((Fin m ⊕ Fin m) ⊕ Fin e) → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ
  | .inl (.inl a), .inl (.inr b) => if a = b then 1 else 0
  | .inl (.inr a), .inl (.inl b) => if b = a then 1 else 0
  | _, _ => 0

lemma normalizeLat {ι : Type} [Fintype ι] {r : ℕ} (y : ι → Fin r → ℤ) (G : Fin r → Fin r → ℤ) (hGs : ∀ k l, G k l = G l k)
   (hGd : ∀ k, (2:ℤ) ∣ G k k) (gen : ∀ a : Fin r → ℤ, ∃ e : ι → ℤ, ∀ k, ∑ i, e i * y i k = a k) :
   ∃ (m e : ℕ) (x : ι → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (G' : ((Fin m ⊕ Fin m) ⊕ Fin e) → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (D : ℤ),
     2 * m + e = r ∧ D % 2 = 1 ∧ (∀ k l, G' k l = G' l k) ∧ (∀ i, y i = 0 → x i = 0) ∧
     (∀ i j, D ^ 2 * ∑ k, ∑ l, G k l * (y i k * y j l) = ∑ k, ∑ l, (Jn k l + 2 * G' k l) * (x i k * x j l)) ∧
     (∀ a : ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ, ∃ e : ι → ℤ, ∀ k, ∑ i, e i * x i k = D * a k) := by
  classical
  let B : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.mk₂ (ZMod 2) (fun u v => ∑ k, ∑ l, (G k l : ZMod 2) * (u k * v l))
    (by intro a b c; simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (by intro a b c; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hB : ∀ u v, B u v = ∑ k, ∑ l, (G k l : ZMod 2) * (u k * v l) := fun u v => rfl
  have hz : ∀ a : ZMod 2, ((a.val : ℤ) : ZMod 2) = a := by decide
  have hBint : ∀ u v : Fin r → ℤ, B (fun k => (u k : ZMod 2)) (fun k => (v k : ZMod 2)) = ((∑ k, ∑ l, G k l * (u k * v l) : ℤ) : ZMod 2) := by
    intro u v; rw [hB]; push_cast; try rfl
  have qe : ∀ u : Fin r → ℤ, (2:ℤ) ∣ ∑ k, ∑ l, G k l * (u k * u l) := by
    intro u
    have := quad_even G hGs hGd (fun k l => u k * u l) (fun k l => by ring)
    simpa [mul_comm] using this
  have halt : ∀ v, B v v = 0 := by
    intro v
    have h1 := hBint (fun k => ((v k).val : ℤ)) (fun k => ((v k).val : ℤ))
    simp only [hz] at h1
    rw [h1]
    have := dvd2_cast (a := ∑ k, ∑ l, G k l * (((v k).val : ℤ) * ((v l).val : ℤ))) (b := 0) (by simpa using qe (fun k => ((v k).val : ℤ)))
    simpa using this
  have hsy : ∀ u v, B u v = B v u := by
    intro u v
    rw [hB, hB, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hGs]; ring
  obtain ⟨m, e, p, q, z, hc, hsp, -, -, -, h1, h2, h3, h4, h5, h6⟩ := sympl B halt r ⊤ (by simp)
  let f : ((Fin m ⊕ Fin m) ⊕ Fin e) → (Fin r → ZMod 2) := Sum.elim (Sum.elim p q) z
  have hfsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range f) := by
    simpa [f, Set.Sum.elim_range] using hsp
  have hcard : Fintype.card ((Fin m ⊕ Fin m) ⊕ Fin e) = r := by
    apply le_antisymm
    · simp; omega
    · have := finrank_range_le_card (R := ZMod 2) f
      rw [Set.finrank, top_le_iff.1 hfsp] at this
      simpa using this
  have hli : LinearIndependent (ZMod 2) f := linearIndependent_of_top_le_span_of_card_eq_finrank hfsp (by rw [hcard]; simp)
  let s : ((Fin m ⊕ Fin m) ⊕ Fin e) ≃ Fin r := Fintype.equivFinOfCardEq hcard
  -- S : columns are lifts of f
  let S : Matrix (Fin r) (Fin r) ℤ := fun a k => ((f (s.symm k) a).val : ℤ)
  have hSmap : (S.map (Int.cast : ℤ → ZMod 2)) = (Matrix.of fun k => f (s.symm k)).transpose := by
    ext a k; exact hz _
  have hdet : ((S.det : ℤ) : ZMod 2) ≠ 0 := by
    have h7 : ((S.det : ℤ) : ZMod 2) = (S.map (Int.cast : ℤ → ZMod 2)).det := (Int.castRingHom (ZMod 2)).map_det S
    rw [h7, hSmap, Matrix.det_transpose]
    have : LinearIndependent (ZMod 2) (Matrix.of fun k => f (s.symm k)).row := hli.comp _ s.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 this)).ne_zero
  have hodd : S.det % 2 = 1 := by
    by_contra hh
    apply hdet
    have := dvd2_cast (a := S.det) (b := 0) (by omega)
    simpa using this
  let G1 : ((Fin m ⊕ Fin m) ⊕ Fin e) → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ := fun k l => ∑ a, ∑ b, G a b * (S a (s k) * S b (s l))
  have hG1 : ∀ k l, ((G1 k l : ℤ) : ZMod 2) = B (f k) (f l) := by
    intro k l
    have := hBint (fun a => S a (s k)) (fun a => S a (s l))
    have e1 : ∀ k, (fun a => ((S a (s k) : ℤ) : ZMod 2)) = f k := by
      intro k; funext a
      show ((((f (s.symm (s k)) a).val : ℤ)) : ZMod 2) = _
      rw [hz, Equiv.symm_apply_apply]
    rw [e1, e1] at this
    exact this.symm
  have hG1s : ∀ k l, G1 k l = G1 l k := by
    intro k l
    simp only [G1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hGs]; ring
  have hJs : ∀ k l : ((Fin m ⊕ Fin m) ⊕ Fin e), Jn k l = Jn l k := by
    rintro ((a | a) | a) ((b | b) | b) <;> simp [Jn]
  have hJB : ∀ k l, ((Jn k l : ℤ) : ZMod 2) = B (f k) (f l) := by
    rintro ((a | a) | a) ((b | b) | b) <;> simp [Jn, f, h1, h2, h3, h4, h5, h6]
    · rw [hsy, h3]
    · rw [hsy, h4]
    · rw [hsy, h5]
  have hdiv : ∀ k l, ∃ t, G1 k l - Jn k l = 2 * t := fun k l => cast_dvd2 (by rw [hG1, hJB])
  choose t ht using hdiv
  let x : ι → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ := fun i k => S.adjugate.mulVec (y i) (s k)
  have hSx : ∀ i a, ∑ k, S a (s k) * x i k = S.det * y i a := by
    intro i a
    have h8 : S.mulVec (S.adjugate.mulVec (y i)) = S.det • y i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h9 := congrFun h8 a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h9
    rw [← h9]
    exact Equiv.sum_comp s (fun k => S a k * ∑ i_1, S.adjugate k i_1 * y i i_1)
  refine ⟨m, e, x, t, S.det, ?_, hodd, ?_, ?_, ?_, ?_⟩
  · simp at hcard; omega
  · intro k l
    have a1 := ht k l
    have a2 := ht l k
    rw [hG1s, hJs] at a1
    omega
  · intro i hi
    funext k; simp [x, hi]
  · intro i j
    have h10 : ∀ k l, Jn k l + 2 * t k l = G1 k l := fun k l => by have := ht k l; omega
    simp only [h10, G1]
    have h11 : S.det ^ 2 * ∑ k, ∑ l, G k l * (y i k * y j l) = ∑ a, ∑ b, G a b * ((∑ k, S a (s k) * x i k) * (∑ l, S b (s l) * x j l)) := by
      simp only [hSx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h11]
    have h12 : ∀ a b, G a b * ((∑ k, S a (s k) * x i k) * (∑ l, S b (s l) * x j l)) = ∑ k, ∑ l, G a b * (S a (s k) * S b (s l)) * (x i k * x j l) := by
      intro a b
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h12 a b]
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  · intro a
    obtain ⟨e, he⟩ := gen (S.mulVec fun k => a (s.symm k))
    refine ⟨e, fun k => ?_⟩
    have h13 : ∑ i, e i * x i k = S.adjugate.mulVec (S.mulVec fun k => a (s.symm k)) (s k) := by
      simp only [x]
      rw [show (S.mulVec fun k => a (s.symm k)) = fun k => ∑ i, e i * y i k from funext fun k => (he k).symm]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h13, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp

lemma Jsum {ι : Type} {m e : ℕ} (G' : ((Fin m ⊕ Fin m) ⊕ Fin e) → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (x : ι → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (i j : ι) :
    ∑ k, ∑ l, (Jn k l + 2 * G' k l) * (x i k * x j l) = gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j := by
  have h1 : ∑ k, ∑ l, (Jn k l + 2 * G' k l) * (x i k * x j l) = ∑ k, ∑ l, Jn k l * (x i k * x j l) + 2 * ∑ k, ∑ l, G' k l * (x i k * x j l) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ k, ∑ l, G' k l * (x i k * x j l) = epsG G' x i j := by
    simp only [epsG, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ k, ∑ l, Jn k l * (x i k * x j l) = sJ (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) x i j := by
    simp [Fintype.sum_sum_type, Jn, sJ]
  rw [h1, h2, h3, gG]

lemma gdiag {ι n : Type*} [Fintype n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ) (x : ι → n → ℤ) (i : ι) :
    gG P R G' x i i = 2 * qG P R G' x i := by
  have : ∑ k, x i (R k) * x i (P k) = ∑ k, x i (P k) * x i (R k) := Finset.sum_congr rfl fun k _ => by ring
  simp only [gG, qG, sJ, this]; ring

lemma hub {d a b N : ℕ} (hN : 0 < N) (hmod : a * b % 4 = 2) (pt : Fin N → EuclideanSpace ℝ (Fin d))
    (h : ∀ i j, i ≠ j → dist (pt i) (pt j) ^ 2 = 2 * (a : ℝ) ∨ dist (pt i) (pt j) ^ 2 = 2 * (b : ℝ)) :
    ∃ (m e : ℕ) (x : Fin N → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (G' : ((Fin m ⊕ Fin m) ⊕ Fin e) → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (σ lam : ℤ),
      2 * m + e ≤ d ∧ (∀ k l, G' k l = G' l k) ∧ lam % 2 = 1 ∧ σ % 2 = 1 ∧
      (∀ i j, (qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i + qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x j - gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j)^2
        - σ * (qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i + qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x j - gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j) = if i = j then 0 else -2*lam) ∧
      (∀ (a0 : ℤ) (a : ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : Fin N → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k) := by
  classical
  have hz : ∀ i j, ∃ z : ℤ, dist (pt i) (pt j) ^ 2 = 2 * (z : ℝ) ∧ (i = j → z = 0) ∧ (i ≠ j → z = a ∨ z = b) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, by simp [hij], fun _ => rfl, fun h => absurd hij h⟩
    · rcases h i j hij with h1 | h1
      · exact ⟨a, by simpa using h1, fun h => absurd h hij, fun _ => Or.inl rfl⟩
      · exact ⟨b, by simpa using h1, fun h => absurd h hij, fun _ => Or.inr rfl⟩
  choose z hz1 hz2 hz3 using hz
  let o : Fin N := ⟨0, hN⟩
  have hin : ∀ i j, inner ℝ (pt i - pt o) (pt j - pt o) = ((z i o + z j o - z i j : ℤ) : ℝ) := by
    intro i j
    have h1 := hz1 i o
    have h2 := hz1 j o
    have h3 := hz1 i j
    rw [dist_eq_norm] at h1 h2 h3
    have h4 := norm_sub_sq_real (pt i - pt o) (pt j - pt o)
    rw [sub_sub_sub_cancel_right] at h4
    push_cast; linarith
  obtain ⟨r, hr, y, G, hGs, hGd, hNG, hy0, hgen⟩ := lattice (fun i => pt i - pt o) (fun i j => z i o + z j o - z i j) hin
    (fun i => ⟨z i o, by rw [hz2 i i rfl]; ring⟩)
  obtain ⟨m, e, x, G', D, hme, hD, hG's, hx0, hx, hg⟩ := normalizeLat y G hGs hGd hgen
  have hgG : ∀ i j, gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j = D ^ 2 * (z i o + z j o - z i j) := by
    intro i j
    rw [← Jsum, ← hx, ← hNG]
  have hqG : ∀ i, qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i = D ^ 2 * z i o := by
    intro i
    have h1 := hgG i i
    rw [gdiag, hz2 i i rfl] at h1
    linarith
  obtain ⟨D', hD'⟩ : ∃ u, D = 2 * u + 1 := ⟨D / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (a:ℤ) * b = 4 * t + 2 := ⟨(a * b / 4 : ℕ), by exact_mod_cast (by omega : a * b = 4 * (a * b / 4) + 2)⟩
  have hD2 : D ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hD]; rfl
  have hD4 : D ^ 4 % 2 = 1 := by rw [show D ^ 4 = D^2 * D^2 by ring, Int.mul_emod, hD2]; rfl
  have hab : ((a:ℤ) + b) % 2 = 1 := by
    have h1 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod _ _ _
    have h2 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h3 : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [hmod] at h1
    have : (a + b) % 2 = 1 := by
      generalize ha4 : a % 4 = a4 at *
      generalize hb4 : b % 4 = b4 at *
      interval_cases a4 <;> interval_cases b4 <;> simp at h1 <;> omega
    exact_mod_cast this
  refine ⟨m, e, x, G', D ^ 2 * (a + b), D ^ 4 * (2 * t + 1), by omega, hG's, ?_, ?_, ?_, ?_⟩
  · rw [Int.mul_emod, hD4]; omega
  · rw [Int.mul_emod, hD2, hab]; rfl
  · intro i j
    rw [hgG, hqG, hqG]
    split_ifs with hij
    · rw [hz2 i j hij]
      subst hij
      ring
    · rcases hz3 i j hij with h1 | h1 <;> rw [h1] <;> linear_combination (-(D^4)) * ht
  · intro a0 a
    obtain ⟨e', he'⟩ := hg a
    have hxo : x o = 0 := hx0 o (hy0 o (by simp))
    refine ⟨D, hD, fun i => e' i + if i = o then D * a0 - ∑ i, e' i else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib]; simp
    · intro k
      rw [← he' k]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hio : i = o
      · simp [hio, hxo]
      · simp [hio]

abbrev Pr (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

lemma card_Pr (m : ℕ) : 2 * Fintype.card (Pr m) + m = m * m := by
  have h := symm_sum (fun _ _ : Fin m => (1:ℤ)) (fun _ _ => rfl)
  have h2 : (Fintype.card (Pr m) : ℤ) = ∑ k : Fin m, ∑ l : Fin m, if k < l then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    push_cast; rfl
  rw [← h2] at h
  simp at h
  have : (2 * Fintype.card (Pr m) + m : ℤ) = m * m := by linarith
  exact_mod_cast this

lemma sum_Pr {α : Type*} [AddCommMonoid α] {m : ℕ} (F : Fin m → Fin m → α) : ∑ p : Pr m, F p.1.1 p.1.2 = ∑ k, ∑ l, if k < l then F k l else 0 := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin m => if p.1 < p.2 then F p.1 p.2 else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2) (by simp) (fun p => F p.1 p.2)).symm

abbrev Dom (m : ℕ) (n : Type) := (Pr m → ZMod 2) × (Pr m → ZMod 2) × (Fin m × Fin m → ZMod 2) × ZMod 2 × (n → ZMod 2)

/-- quadratic words -/
def Rw {ι n : Type} [Fintype n] {m : ℕ} (P R : Fin m → n) (y : ι → n → ZMod 2) : Dom m n →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun := fun q i => ∑ p, q.1 p * (y i (P p.1.1) * y i (P p.1.2)) + ∑ p, q.2.1 p * (y i (R p.1.1) * y i (R p.1.2))
    + ∑ p, q.2.2.1 p * (y i (P p.1) * y i (R p.2)) + q.2.2.2.1 + ∑ k, q.2.2.2.2 k * y i k
  map_add' := by
    intro a b; funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' := by
    intro a b; funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]

def Aw {ι n : Type} [Fintype n] (y : ι → n → ZMod 2) : (ZMod 2 × (n → ZMod 2)) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun := fun q i => q.1 + ∑ k, q.2 k * y i k
  map_add' := by
    intro a b; funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' := by
    intro a b; funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]

def perpS {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | ∀ u ∈ U, ∑ i, u i * w i = 0}
  zero_mem' := by intro u _; simp
  add_mem' := by
    intro a b ha hb u hu
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha u hu, hb u hu, add_zero]
  smul_mem' := by
    intro c a ha u hu
    have : ∑ i, u i * (c • a) i = c * ∑ i, u i * a i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, ha u hu, mul_zero]

lemma perp_ge {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (perpS U) := by
  let β := Module.finBasis (ZMod 2) U
  let F : (ι → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) U) → ZMod 2) :=
    LinearMap.pi fun j => ∑ i, ((β j : ι → ZMod 2) i) • LinearMap.proj i
  have hF : ∀ w j, F w j = ∑ i, (β j : ι → ZMod 2) i * w i := by intro w j; simp [F]
  have h1 := LinearMap.finrank_range_add_finrank_ker F
  have h2 : Module.finrank (ZMod 2) (LinearMap.range F) ≤ Module.finrank (ZMod 2) U := by
    simpa using Submodule.finrank_le (LinearMap.range F)
  have h3 : LinearMap.ker F ≤ perpS U := by
    intro w hw u hu
    have h4 := congrArg Subtype.val (β.sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h4
    rw [← h4]
    have h5 : ∀ j, ∑ i, (β j : ι → ZMod 2) i * w i = 0 := fun j => by rw [← hF, LinearMap.mem_ker.1 hw]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_congr rfl fun i _ => mul_assoc _ _ _, ← Finset.mul_sum, h5, mul_zero]
  have h6 := Submodule.finrank_mono h3
  simp at h1
  omega

lemma z2sq (a : ZMod 2) : a * a = a := by revert a; decide

lemma Kfacts {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {m : ℕ} (P R : Fin m → n) (y : ι → n → ZMod 2) (w : ι → ZMod 2)
    (hw : w ∈ perpS (LinearMap.range (Rw P R y))) :
    ∑ i, w i = 0 ∧ (∀ k, ∑ i, w i * y i k = 0) ∧ (∀ k l, Tm y w (P k) (P l) = 0) ∧ (∀ k l, Tm y w (R k) (R l) = 0) ∧
     (∀ k l, Tm y w (P k) (R l) = 0) := by
  have hR : ∀ q, ∑ i, Rw P R y q i * w i = 0 := fun q => hw _ ⟨q, rfl⟩
  have h1 : ∑ i, w i = 0 := by
    have := hR (0, 0, 0, 1, 0)
    simpa [Rw] using this
  have h2 : ∀ k, ∑ i, w i * y i k = 0 := by
    intro k
    have := hR (0, 0, 0, 0, Pi.single k 1)
    simpa [Rw, Pi.single_apply, mul_comm] using this
  have h3 : ∀ k, Tm y w k k = 0 := by
    intro k; rw [← h2 k]; exact Finset.sum_congr rfl fun i _ => by rw [z2sq]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · have : ∀ k l, k < l → Tm y w (P k) (P l) = 0 := by
      intro k l hkl
      have := hR (Pi.single ⟨(k, l), hkl⟩ 1, 0, 0, 0, 0)
      simpa [Rw, Pi.single_apply, mul_comm, Tm] using this
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · exact this k l h
    · rw [h]; exact h3 _
    · rw [Tsymm]; exact this l k h
  · have : ∀ k l, k < l → Tm y w (R k) (R l) = 0 := by
      intro k l hkl
      have := hR (0, Pi.single ⟨(k, l), hkl⟩ 1, 0, 0, 0)
      simpa [Rw, Pi.single_apply, mul_comm, Tm] using this
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · exact this k l h
    · rw [h]; exact h3 _
    · rw [Tsymm]; exact this l k h
  · intro k l
    have := hR (0, 0, Pi.single (k, l) 1, 0, 0)
    simpa [Rw, Pi.single_apply, mul_comm, Tm] using this

lemma Wperp {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] (y : ι → n → ZMod 2) (z : ι → ZMod 2)
    (h : ∀ w : ι → ZMod 2, ∑ i, w i = 0 → (∀ k, ∑ i, w i * y i k = 0) → ∑ i, z i * w i = 0) : z ∈ LinearMap.range (Aw y) := by
  apply dualperp
  intro l hl
  apply h
  · have := hl _ ⟨(1, 0), rfl⟩
    simpa [Aw] using this
  · intro k
    have := hl _ ⟨(0, Pi.single k 1), rfl⟩
    simpa [Aw, Pi.single_apply, mul_comm] using this

lemma KinU {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [LinearOrder n] {m : ℕ} (P R : Fin m → n) (G' : n → n → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : ι → n → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1)
    (rel : ∀ i j, (qG P R G' x i + qG P R G' x j - gG P R G' x i j)^2 - σ * (qG P R G' x i + qG P R G' x j - gG P R G' x i j) = if i = j then 0 else -2*lam)
    (gen : ∀ (a0 : ℤ) (a : n → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : ι → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k) :
    perpS (LinearMap.range (Rw P R (fun i k => (x i k : ZMod 2)))) ≤ LinearMap.range (Aw (fun i k => (x i k : ZMod 2))) := by
  intro f hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := Kfacts P R _ f hf
  apply Wperp
  intro w hw1 hw2
  rw [P2 P R G' hG x σ lam hlam rel gen w f hw1 hw2 h1 h2]
  simp [Pf, h3, h4, h5]

lemma stageA {s m e N : ℕ} (hs : 1 ≤ s) (hN : N = (8 * s + 2) * (8 * s + 3) / 2 + 2) (hme : 2 * m + e ≤ 8 * s + 2)
    (x : Fin N → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (G' : ((Fin m ⊕ Fin m) ⊕ Fin e) → ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ) (σ lam : ℤ)
    (hG : ∀ k l, G' k l = G' l k) (hlam : lam % 2 = 1)
    (rel : ∀ i j, (qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i + qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x j - gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j)^2
        - σ * (qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i + qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x j - gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j) = if i = j then 0 else -2*lam)
    (gen : ∀ (a0 : ℤ) (a : ((Fin m ⊕ Fin m) ⊕ Fin e) → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : Fin N → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k) :
    m = 4 * s + 1 ∧ e = 0 := by
  let eq : ((Fin m ⊕ Fin m) ⊕ Fin e) ≃ Fin (m + m + e) := (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  letI : LinearOrder ((Fin m ⊕ Fin m) ⊕ Fin e) := LinearOrder.lift' eq eq.injective
  have h1 := Submodule.finrank_mono (KinU _ _ G' hG x σ lam hlam rel gen)
  have h2 := perp_ge (LinearMap.range (Rw (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) (fun i k => (x i k : ZMod 2))))
  have h3 := LinearMap.finrank_range_le (Rw (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) (fun i k => (x i k : ZMod 2)))
  have h4 := LinearMap.finrank_range_le (Aw (fun i k => (x i k : ZMod 2)))
  have h5 := card_Pr m
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h2 h3 h4
  have h6 : N = 32 * (s * s) + 20 * s + 5 := by
    rw [hN, show (8 * s + 2) * (8 * s + 3) = 2 * (32 * (s * s) + 20 * s + 3) by ring]
    omega
  by_contra hcon
  have hm : m ≤ 4 * s := by omega
  have h9 : 2 * (m * m) + 4 * s ≤ 32 * (s * s) + m := by
    obtain ⟨t, ht⟩ : ∃ t, 4 * s = m + t := ⟨4 * s - m, by omega⟩
    have h10 : 32 * (s * s) = 2 * ((4 * s) * (4 * s)) := by ring
    rw [h10, ht]
    have : t ≤ t * t := Nat.le_mul_self t
    nlinarith [Nat.zero_le (m * t)]
  generalize Fintype.card (Pr m) = c at *
  generalize m * m = mm at *
  generalize s * s = ss at *
  omega

lemma nsum {α : Type*} [CommRing α] {m : ℕ} (F : Fin m → Fin m → α) :
    ∑ k, ∑ l, F k l = ∑ k, F k k + ∑ k, ∑ l, if k < l then F k l + F l k else 0 := by
  have h1 : ∀ k l, F k l = (if k = l then F k l else 0) + (if k < l then F k l else 0) + (if l < k then F k l else 0) := by
    intro k l
    rcases lt_trichotomy k l with h' | h' | h'
    · simp [h', h'.ne, h'.not_gt]
    · simp [h']
    · simp [h', h'.ne', h'.not_gt]
  have h2 : ∀ k l, (if k < l then F k l + F l k else 0) = (if k < l then F k l else 0) + (if k < l then F l k else 0) := by
    intro k l; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h1 k l]
  simp only [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if l < k then F k l else 0)]
  simp; ring

def wdg {m : ℕ} (b c : Fin m ⊕ Fin m → ZMod 2) (k l : Fin m ⊕ Fin m) : ZMod 2 := b k * c l + b l * c k
def J2 {m : ℕ} (k l : Fin m ⊕ Fin m) : ZMod 2 := if l = k.swap then 1 else 0
def Wb {m : ℕ} (b v : Fin m ⊕ Fin m → ZMod 2) (k l : Fin m ⊕ Fin m) : ZMod 2 :=
  wdg b (fun k => v k.swap) k l + (∑ j, b j * v j) * J2 k l

lemma two_z (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma psi_wdg {m : ℕ} (B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (hs : ∀ k l, B k l = B l k) (h0 : ∀ k, B k k = 0) (b c : Fin m ⊕ Fin m → ZMod 2) :
    psiF B (wdg b c) = ∑ k, ∑ l, B k l * (b k * c l) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [nsum (fun k l : Fin m => B (.inl k) (.inl l) * (b (.inl k) * c (.inl l))), nsum (fun k l : Fin m => B (.inr k) (.inr l) * (b (.inr k) * c (.inr l)))]
  rw [Finset.sum_comm (f := fun k l : Fin m => B (.inr k) (.inl l) * (b (.inr k) * c (.inl l)))]
  simp only [h0, zero_mul, Finset.sum_const_zero, zero_add, psiF, wdg]
  have e1 : ∑ k : Fin m, ∑ l : Fin m, B (.inl k) (.inr l) * (b (.inl k) * c (.inr l) + b (.inr l) * c (.inl k)) =
     ∑ k : Fin m, ∑ l : Fin m, B (.inl k) (.inr l) * (b (.inl k) * c (.inr l)) + ∑ k : Fin m, ∑ l : Fin m, B (.inr l) (.inl k) * (b (.inr l) * c (.inl k)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs (.inr l)]; ring
  rw [e1]
  have e2 : ∀ k l : Fin m, (if k < l then B (.inl k) (.inl l) * (b (.inl k) * c (.inl l) + b (.inl l) * c (.inl k)) else 0) =
     if k < l then B (.inl k) (.inl l) * (b (.inl k) * c (.inl l)) + B (.inl l) (.inl k) * (b (.inl l) * c (.inl k)) else 0 := by
    intro k l; rw [hs (.inl l)]; split_ifs <;> ring
  have e3 : ∀ k l : Fin m, (if k < l then B (.inr k) (.inr l) * (b (.inr k) * c (.inr l) + b (.inr l) * c (.inr k)) else 0) =
     if k < l then B (.inr k) (.inr l) * (b (.inr k) * c (.inr l)) + B (.inr l) (.inr k) * (b (.inr l) * c (.inr k)) else 0 := by
    intro k l; rw [hs (.inr l)]; split_ifs <;> ring
  simp only [e2, e3]; ring

lemma psi_J {m : ℕ} (B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) : psiF B J2 = ∑ k : Fin m, B (.inl k) (.inr k) := by
  simp [psiF, J2]

lemma psi_J' {m : ℕ} (B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) : psiF J2 B = ∑ k : Fin m, B (.inl k) (.inr k) := by
  simp [psiF, J2]

lemma psi_add {α : Type*} [CommRing α] {m : ℕ} (H A B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) :
   psiF H (fun k l => A k l + B k l) = psiF H A + psiF H B := by
  have h2 : ∀ (k l : Fin m) (a b : α), (if k < l then a + b else 0) = (if k < l then a else 0) + (if k < l then b else 0) := by
    intro k l a b; split_ifs <;> simp
  simp only [psiF, mul_add, h2, Finset.sum_add_distrib]; ring

lemma psi_add' {α : Type*} [CommRing α] {m : ℕ} (H A B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) :
   psiF (fun k l => A k l + B k l) H = psiF A H + psiF B H := by
  have h2 : ∀ (k l : Fin m) (a b : α), (if k < l then a + b else 0) = (if k < l then a else 0) + (if k < l then b else 0) := by
    intro k l a b; split_ifs <;> simp
  simp only [psiF, add_mul, h2, Finset.sum_add_distrib]; ring

lemma psi_smul {α : Type*} [CommRing α] {m : ℕ} (t : α) (H A : Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) :
   psiF H (fun k l => t * A k l) = t * psiF H A := by
  have h2 : ∀ (k l : Fin m) (a b : α), (if k < l then t * (a * b) else 0) = t * (if k < l then a * b else 0) := by
    intro k l a b; split_ifs <;> ring
  have h3 : ∀ a b : α, a * (t * b) = t * (a * b) := fun a b => by ring
  simp only [psiF, h3, h2, ← Finset.mul_sum]; ring

lemma Pf_eq {m : ℕ} (A B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (hA : ∀ k l, A k l = A l k) :
    Pf (Sum.inl : Fin m → _) Sum.inr A B = (∑ k : Fin m, A (.inl k) (.inr k)) * (∑ k : Fin m, B (.inl k) (.inr k)) + psiF (fun k l => A k.swap l.swap) B := by
  have h2 : ∀ (k l : Fin m) (a b : ZMod 2), (if k < l then a + b else 0) = (if k < l then a else 0) + (if k < l then b else 0) := by
    intro k l a b; split_ifs <;> simp
  have h3 : ∑ k : Fin m, ∑ l : Fin m, A (.inl k) (.inr l) * B (.inl l) (.inr k) = ∑ k : Fin m, ∑ l : Fin m, A (.inr k) (.inl l) * B (.inl k) (.inr l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA]
  simp only [Pf, psiF, Sum.swap_inl, Sum.swap_inr, h2, Finset.sum_add_distrib, h3]; ring

lemma Pf_comm {m : ℕ} (A B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) :
    Pf (Sum.inl : Fin m → _) Sum.inr A B = Pf (Sum.inl : Fin m → _) Sum.inr B A := by
  simp only [Pf]
  rw [Finset.sum_comm (f := fun k l : Fin m => A (.inl k) (.inr l) * B (.inl l) (.inr k)), mul_comm]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

lemma Pf_add {m : ℕ} (A B C : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) :
    Pf (Sum.inl : Fin m → _) Sum.inr A (fun k l => B k l + C k l) = Pf (Sum.inl : Fin m → _) Sum.inr A B + Pf (Sum.inl : Fin m → _) Sum.inr A C := by
  have h2 : ∀ (k l : Fin m) (a b c d : ZMod 2), (if k < l then (a + b) + (c + d) else 0) = (if k < l then a + c else 0) + (if k < l then b + d else 0) := by
    intro k l a b c d; split_ifs <;> ring
  simp only [Pf, mul_add, h2, Finset.sum_add_distrib]; ring

lemma Qf_add {m : ℕ} (A B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) :
    Qf (Sum.inl : Fin m → _) Sum.inr (fun k l => A k l + B k l) = Qf (Sum.inl : Fin m → _) Sum.inr A + Qf (Sum.inl : Fin m → _) Sum.inr B
      + Pf (Sum.inl : Fin m → _) Sum.inr A B := by
  simp only [Pf]
  rw [Finset.sum_mul_sum, nsum (fun i j : Fin m => A (.inl i) (.inr i) * B (.inl j) (.inr j)), nsum (fun k l : Fin m => A (.inl k) (.inr l) * B (.inl l) (.inr k))]
  have e : ∀ k l : Fin m, (if k < l then (A (.inl k) (.inr k) + B (.inl k) (.inr k)) * (A (.inl l) (.inr l) + B (.inl l) (.inr l)) + (A (.inl k) (.inr l) + B (.inl k) (.inr l)) * (A (.inl l) (.inr k) + B (.inl l) (.inr k))
     + (A (.inl k) (.inl l) + B (.inl k) (.inl l)) * (A (.inr k) (.inr l) + B (.inr k) (.inr l)) else 0) =
      (if k < l then A (.inl k) (.inr k) * A (.inl l) (.inr l) + A (.inl k) (.inr l) * A (.inl l) (.inr k) + A (.inl k) (.inl l) * A (.inr k) (.inr l) else 0) +
      (if k < l then B (.inl k) (.inr k) * B (.inl l) (.inr l) + B (.inl k) (.inr l) * B (.inl l) (.inr k) + B (.inl k) (.inl l) * B (.inr k) (.inr l) else 0) +
      (if k < l then A (.inl k) (.inr k) * B (.inl l) (.inr l) + A (.inl l) (.inr l) * B (.inl k) (.inr k) else 0) +
      (if k < l then A (.inl k) (.inr l) * B (.inl l) (.inr k) + A (.inl l) (.inr k) * B (.inl k) (.inr l) else 0) +
      (if k < l then A (.inl k) (.inl l) * B (.inr k) (.inr l) + A (.inr k) (.inr l) * B (.inl k) (.inl l) else 0) := by
    intro k l; split_ifs <;> ring
  simp only [Qf, e, Finset.sum_add_distrib]
  linear_combination -(two_z (∑ k : Fin m, A (.inl k) (.inr k) * B (.inl k) (.inr k)))

lemma Qf_swap {m : ℕ} (A : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (hA : ∀ k l, A k l = A l k) :
    Qf (Sum.inl : Fin m → _) Sum.inr (fun k l => A k.swap l.swap) = Qf (Sum.inl : Fin m → _) Sum.inr A := by
  simp only [Qf, Sum.swap_inl, Sum.swap_inr]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => hA _ _
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hA (.inr k) (.inl k), hA (.inr l) (.inl l), hA (.inr k) (.inl l), hA (.inr l) (.inl k)]
    split_ifs <;> ring

lemma sum_swap {α : Type*} [AddCommMonoid α] {m : ℕ} (F : Fin m ⊕ Fin m → α) : ∑ k, F (Sum.swap k) = ∑ k, F k :=
  Equiv.sum_comp (Equiv.sumComm (Fin m) (Fin m)) F

lemma Wb_symm {m : ℕ} (b v : Fin m ⊕ Fin m → ZMod 2) (k l) : Wb b v k l = Wb b v l k := by
  have : (J2 k l : ZMod 2) = J2 l k := by
    simp only [J2]; congr 1; apply propext; constructor <;> (rintro rfl; simp)
  simp only [Wb, wdg, this]; ring

lemma Wb_diag {m : ℕ} (b v : Fin m ⊕ Fin m → ZMod 2) (k) : Wb b v k k = 0 := by
  have : (J2 k k : ZMod 2) = 0 := by rcases k with k | k <;> simp [J2]
  simp only [Wb, wdg, this, mul_zero, add_zero]; exact two_z _

lemma Wb_ell {m : ℕ} (hm : (m : ZMod 2) = 1) (b v : Fin m ⊕ Fin m → ZMod 2) : ∑ k : Fin m, Wb b v (.inl k) (.inr k) = 0 := by
  simp only [Wb, wdg, J2, Sum.swap_inl, Sum.swap_inr, Finset.sum_add_distrib, if_true, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm, one_mul,
    Fintype.sum_sum_type]
  exact two_z _

lemma Wb_mul {m : ℕ} (b v : Fin m ⊕ Fin m → ZMod 2) (k) : ∑ l, Wb b v k l * v l = 0 := by
  have h1 : ∑ l, v l.swap * v l = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (v (.inr k)) (v (.inl k))]
    exact two_z _
  have h2 : ∑ l, Wb b v k l * v l = b k * ∑ l, v l.swap * v l + v k.swap * ∑ l, b l * v l + (∑ j, b j * v j) * ∑ l, J2 k l * v l := by
    simp only [Wb, wdg, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, add_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∑ l, J2 k l * v l = v k.swap := by simp [J2]
  rw [h2, h1, h3, mul_zero, zero_add, mul_comm]; exact two_z _

lemma L1 {m : ℕ} (hm : (m : ZMod 2) = 1) (B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (hs : ∀ k l, B k l = B l k) (h0 : ∀ k, B k k = 0)
    (b v : Fin m ⊕ Fin m → ZMod 2) (hv : ∀ k, ∑ l, B k l * v l = 0) (hl : ∑ k : Fin m, B (.inl k) (.inr k) = 0) :
    Pf (Sum.inl : Fin m → _) Sum.inr B (Wb b v) = 0 := by
  rw [Pf_eq _ _ hs, hl, zero_mul, zero_add]
  have : Wb b v = fun k l => wdg b (fun k => v k.swap) k l + (∑ j, b j * v j) * J2 k l := rfl
  rw [this, psi_add, psi_smul, psi_J, psi_wdg _ (fun k l => hs _ _) (fun k => h0 _)]
  have h1 : ∀ k, ∑ l, B (Sum.swap k) (Sum.swap l) * (b k * v l.swap) = 0 := by
    intro k
    rw [Finset.sum_congr rfl fun l _ => show B (Sum.swap k) (Sum.swap l) * (b k * v l.swap) = b k * (B (Sum.swap k) (Sum.swap l) * v l.swap) by ring, ← Finset.mul_sum,
      sum_swap (fun l => B (Sum.swap k) l * v l), hv, mul_zero]
  simp only [h1, Finset.sum_const_zero, zero_add, Sum.swap_inl, Sum.swap_inr]
  rw [Finset.sum_congr rfl fun k _ => hs (.inr k) (.inl k), hl, mul_zero]

lemma Q_W {m : ℕ} (hm : (m : ZMod 2) = 1) (hc : ((Fintype.card (Pr m) : ℕ) : ZMod 2) = 0) (b v : Fin m ⊕ Fin m → ZMod 2) :
    Qf (Sum.inl : Fin m → _) Sum.inr (Wb b v) = 0 := by
  have : Wb b v = fun k l => wdg b (fun k => v k.swap) k l + (∑ j, b j * v j) * J2 k l := rfl
  have hws : ∀ k l, wdg b (fun k => v k.swap) k l = wdg b (fun k => v k.swap) l k := fun k l => by simp only [wdg]; ring
  have hl : ∑ k : Fin m, wdg b (fun k => v k.swap) (.inl k) (.inr k) = ∑ j, b j * v j := by
    simp [wdg, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [this, Qf_add, Pf_eq _ _ hws, psi_smul, psi_J]
  simp only [Sum.swap_inl, Sum.swap_inr]
  rw [Finset.sum_congr rfl fun k _ => hws (.inr k) (.inl k), hl]
  generalize ht : ∑ j, b j * v j = t at *
  have q1 : Qf (Sum.inl : Fin m → _) Sum.inr (wdg b (fun k => v k.swap)) = t := by
    simp only [Qf]
    rw [hl]
    rw [Finset.sum_eq_zero, add_zero]
    intro k _
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · simp only [wdg, Sum.swap_inl, Sum.swap_inr]
      ring_nf
      simp [z2]
    · rfl
  have q2 : Qf (Sum.inl : Fin m → _) Sum.inr (fun k l : Fin m ⊕ Fin m => t * J2 k l) = t := by
    have e1 : ∑ k : Fin m, ∑ l : Fin m, (if k < l then t * t else 0) = 0 := by
      rw [← sum_Pr (fun _ _ => t * t)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hc, zero_mul]
    have e2 : ∀ k l : Fin m, (if k < l then t * J2 (Sum.inl k) (Sum.inr k) * (t * J2 (Sum.inl l) (Sum.inr l)) + t * J2 (Sum.inl k) (Sum.inr l) * (t * J2 (Sum.inl l) (Sum.inr k))
        + t * J2 (Sum.inl k) (Sum.inl l) * (t * J2 (Sum.inr k) (Sum.inr l)) else 0) = if k < l then t * t else 0 := by
      intro k l
      split_ifs with h
      · simp [J2, h.ne, h.ne']
      · rfl
    simp only [Qf, e2, e1, add_zero]
    simp [J2, hm]
  rw [q1, q2]
  have q3 : ∑ k : Fin m, t * J2 (Sum.inl k) (Sum.inr k) = t := by simp [J2, hm]
  rw [q3]
  linear_combination two_z t + two_z (t * t)

def Bl {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} (β : n → Fin k → F) (v : n → F) (φ : Fin k → F) : F := ∑ c, ∑ a, v c * φ a * β c a

def BQ {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} (M : n → n → Fin k → Fin k → F) (v : n → F) (φ : Fin k → F) : F :=
  ∑ a, ∑ a', φ a * φ a' * ∑ c, ∑ c', v c * v c' * M c c' a a'

def RepQ {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} (j : ZMod 2 →+* F) (q0 : (n → ZMod 2) → (Fin k → ZMod 2) → ZMod 2) (q1 : (n → F) → (Fin k → F) → F) : Prop :=
  ∃ M : n → n → Fin k → Fin k → ZMod 2, (∀ v φ, q0 v φ = BQ M v φ) ∧ ∀ v φ, q1 v φ = BQ (fun c c' a a' => j (M c c' a a')) v φ

lemma BQ_add {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} (M M' : n → n → Fin k → Fin k → F) (v : n → F) (φ : Fin k → F) :
    BQ (fun c c' a a' => M c c' a a' + M' c c' a a') v φ = BQ M v φ + BQ M' v φ := by
  simp only [BQ, mul_add, Finset.sum_add_distrib]

lemma BQ_mul {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} (β β' : n → Fin k → F) (v : n → F) (φ : Fin k → F) :
    Bl β v φ * Bl β' v φ = BQ (fun c c' a a' => β c a * β' c' a') v φ := by
  have h : ∀ β : n → Fin k → F, Bl β v φ = ∑ a, φ a * ∑ c, v c * β c a := by
    intro β
    rw [Bl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h, h, Finset.sum_mul_sum, BQ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

lemma RepQ.add {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} {j : ZMod 2 →+* F} {q0 q0' : (n → ZMod 2) → (Fin k → ZMod 2) → ZMod 2} {q1 q1' : (n → F) → (Fin k → F) → F}
    (h : RepQ j q0 q1) (h' : RepQ j q0' q1') : RepQ j (fun v φ => q0 v φ + q0' v φ) (fun v φ => q1 v φ + q1' v φ) := by
  obtain ⟨M, h1, h2⟩ := h
  obtain ⟨M', h1', h2'⟩ := h'
  refine ⟨fun c c' a a' => M c c' a a' + M' c c' a a', fun v φ => ?_, fun v φ => ?_⟩
  · beta_reduce; rw [BQ_add, h1, h1']
  · beta_reduce; simp only [map_add]; rw [BQ_add, h2, h2']

lemma RepQ.zero {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} {j : ZMod 2 →+* F} : RepQ j (fun (_ : n → ZMod 2) (_ : Fin k → ZMod 2) => 0) (fun _ _ => 0) :=
  ⟨fun _ _ _ _ => 0, fun v φ => by simp [BQ], fun v φ => by simp [BQ]⟩

lemma RepQ.sum {F n I : Type*} [CommRing F] [Fintype n] {k : ℕ} {j : ZMod 2 →+* F} (s : Finset I) {q0 : I → (n → ZMod 2) → (Fin k → ZMod 2) → ZMod 2} {q1 : I → (n → F) → (Fin k → F) → F}
    (h : ∀ i, RepQ j (q0 i) (q1 i)) : RepQ j (fun v φ => ∑ i ∈ s, q0 i v φ) (fun v φ => ∑ i ∈ s, q1 i v φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RepQ.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma RepQ.ite {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} {j : ZMod 2 →+* F} (p : Prop) [Decidable p] {q0 : (n → ZMod 2) → (Fin k → ZMod 2) → ZMod 2} {q1 : (n → F) → (Fin k → F) → F}
    (h : RepQ j q0 q1) : RepQ j (fun v φ => if p then q0 v φ else 0) (fun v φ => if p then q1 v φ else 0) := by
  by_cases hp : p
  · simpa [hp] using h
  · simpa [hp] using RepQ.zero

lemma RepQ.mul {F n : Type*} [CommRing F] [Fintype n] {k : ℕ} (j : ZMod 2 →+* F) (β β' : n → Fin k → ZMod 2) :
    RepQ j (fun v φ => Bl β v φ * Bl β' v φ) (fun v φ => Bl (fun c a => j (β c a)) v φ * Bl (fun c a => j (β' c a)) v φ) :=
  ⟨_, fun v φ => BQ_mul _ _ _ _, fun v φ => by beta_reduce; rw [BQ_mul]; simp only [map_mul]⟩

lemma qz1 {n : Type*} [Fintype n] (M : n → n → ZMod 2) (h : ∀ x : n → ZMod 2, ∑ a, ∑ b, x a * x b * M a b = 0) :
    (∀ a, M a a = 0) ∧ ∀ a b, M a b = M b a := by
  classical
  have h1 : ∀ a, M a a = 0 := by
    intro a
    have := h (Pi.single a 1)
    simpa [Pi.single_apply] using this
  refine ⟨h1, fun a b => ?_⟩
  have h2 := h (Pi.single a 1 + Pi.single b 1)
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib] at h2
  simp [Pi.single_apply, h1] at h2
  first
    | exact CharTwo.add_eq_zero.1 h2
    | exact (CharTwo.add_eq_zero.1 h2).symm

lemma qz2 {F n : Type*} [CommRing F] [CharP F 2] [Fintype n] (M : n → n → F) (h0 : ∀ a, M a a = 0) (hs : ∀ a b, M a b = M b a) (x : n → F) :
    ∑ a, ∑ b, x a * x b * M a b = 0 := by
  classical
  rw [← Fintype.sum_prod_type (f := fun p : n × n => x p.1 * x p.2 * M p.1 p.2)]
  apply Finset.sum_involution (fun p _ => (p.2, p.1))
  · rintro ⟨a, c⟩ _
    simp only
    rw [hs c a, mul_comm (x c)]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨a, c⟩ _ h h'
    simp only [Prod.mk.injEq] at h'
    apply h
    simp [h'.1, h0]
  · simp
  · simp

lemma RepQ.vanish {F n : Type*} [CommRing F] [CharP F 2] [Fintype n] {k : ℕ} {j : ZMod 2 →+* F} {q0 : (n → ZMod 2) → (Fin k → ZMod 2) → ZMod 2} {q1 : (n → F) → (Fin k → F) → F}
    (h : RepQ j q0 q1) (h0 : ∀ v φ, q0 v φ = 0) (v : n → F) (φ : Fin k → F) : q1 v φ = 0 := by
  obtain ⟨M, h1, h2⟩ := h
  have h3 := fun v => qz1 _ (fun φ => (h1 v φ).symm.trans (h0 v φ))
  have h4 := fun a => qz1 _ (fun v => (h3 v).1 a)
  have h5 := fun a a' => qz1 (fun c c' => M c c' a a' + M c c' a' a) (fun v => by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [(h3 v).2 a a']; exact CharTwo.add_self_eq_zero _)
  rw [h2]
  refine qz2 _ (fun a => ?_) (fun a a' => ?_) φ
  · exact qz2 (fun c c' => j (M c c' a a)) (fun c => by rw [(h4 a).1, map_zero]) (fun c c' => by rw [(h4 a).2]) v
  · have h6 := qz2 (fun c c' => j (M c c' a a' + M c c' a' a)) (fun c => by rw [(h5 a a').1, map_zero]) (fun c c' => by rw [(h5 a a').2]) v
    simp only [map_add, mul_add, Finset.sum_add_distrib] at h6
    exact CharTwo.add_eq_zero.1 h6

def EF {F n : Type*} [Field F] [Fintype n] {k : ℕ} (e : n → Fin k → n → n → F) : (n → F) →ₗ[F] (Fin k → F) →ₗ[F] Matrix n n F :=
  LinearMap.mk₂ F (fun v φ => Matrix.of fun i j => Bl (fun c a => e c a i j) v φ)
    (by intro a b c; ext i j; simp only [Bl, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intro a b c; ext i j; simp only [Bl, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (by intro a b c; ext i j; simp only [Bl, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by intro a b c; ext i j; simp only [Bl, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

lemma EF_apply {F n : Type*} [Field F] [Fintype n] {k : ℕ} (e : n → Fin k → n → n → F) (v φ i j) : EF e v φ i j = Bl (fun c a => e c a i j) v φ := rfl

def bF {F n : Type*} [Field F] [Fintype n] {k : ℕ} (b : Fin k → n → F) : (Fin k → F) →ₗ[F] (n → F) := Fintype.linearCombination F b

lemma bF_apply {F n : Type*} [Field F] [Fintype n] {k : ℕ} (b : Fin k → n → F) (φ c) : bF b φ c = ∑ a, φ a * b a c := by
  simp [bF, Fintype.linearCombination_apply]


lemma EF_basic {F n : Type*} [Field F] [CharP F 2] [Fintype n] {k : ℕ} (e : n → Fin k → n → n → F)
    (s1 : ∀ c a i l, e c a i l = e l a i c) (s2 : ∀ c a i l, e c a i l = e c a l i) (h0 : ∀ c a i, e c a i i = 0) :
    (∀ v l f, (EF e v f).mulVec l = (EF e l f).mulVec v) ∧ (∀ v f, (EF e v f).mulVec v = 0) ∧ (∀ v f i l, EF e v f i l = EF e v f l i) ∧
      ∀ v f i, EF e v f i i = 0 := by
  have key : ∀ v f l i, (EF e v f).mulVec l i = ∑ a, f a * ∑ c, ∑ d, v c * l d * e c a i d := by
    intro v f l i
    simp only [Matrix.mulVec, dotProduct, EF_apply, Bl, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  refine ⟨fun v l f => ?_, fun v f => ?_, fun v f i l => ?_, fun v f i => ?_⟩
  · funext i
    rw [key, key]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [s1 d a i c]; ring
  · funext i
    rw [key]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [qz2 (fun c d => e c a i d) (fun c => by rw [s2, s1, h0]) (fun c d => s1 _ _ _ _), mul_zero]
  · simp only [EF_apply, s2 _ _ i l]
  · simp [EF_apply, Bl, h0]

lemma bF_inj {F n : Type*} [Field F] [Fintype n] {k : ℕ} (j : ZMod 2 →+* F) (b : Fin k → n → ZMod 2) (hb : LinearIndependent (ZMod 2) b) :
    Function.Injective (bF (fun a c => j (b a c))) := by
  classical
  obtain ⟨g, hg⟩ := (Fintype.linearCombination (ZMod 2) b).exists_leftInverse_of_injective (by
        rw [LinearMap.ker_eq_bot']
        intro m hm
        funext i
        exact (Fintype.linearIndependent_iff.1 hb) m (by simpa [Fintype.linearCombination_apply] using hm) i)
  have h1 : ∀ a a', ∑ c, b a c * g (Pi.single c 1) a' = if a' = a then 1 else 0 := by
    intro a a'
    have h2 : g (b a) = Pi.single a 1 := by
      have := LinearMap.congr_fun hg (Pi.single a 1)
      simpa [Fintype.linearCombination_apply_single] using this
    have h3 : g (b a) a' = ∑ c, b a c * g (Pi.single c 1) a' := by
      conv_lhs => rw [pi_eq_sum_univ' (b a)]
      simp [map_sum]
    rw [← h3, h2, Pi.single_apply]
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  funext a'
  have h4 : ∑ c, bF (fun a c => j (b a c)) φ c * j (g (Pi.single c 1) a') = φ a' := by
    simp only [bF_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ c, φ a * j (b a c) * j (g (Pi.single c 1) a') = φ a * (if a' = a then 1 else 0) := by
      intro a
      have h5 := congrArg j (h1 a a')
      simp only [map_sum, map_mul] at h5
      rw [apply_ite j, map_one, map_zero] at h5
      rw [← h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp [this]
  rw [← h4, hφ]; simp

lemma SF {F n : Type*} [Field F] [Fintype n] (j : ZMod 2 →+* F) (S : Submodule (ZMod 2) (Matrix n n (ZMod 2))) :
    ∃ S' : Submodule F (Matrix n n F), Module.finrank F S' ≤ Module.finrank (ZMod 2) S ∧ ∀ A ∈ S, A.map j ∈ S' := by
  let β := Module.finBasis (ZMod 2) S
  refine ⟨Submodule.span F (Set.range fun i => ((β i : Matrix n n (ZMod 2)).map j)), ?_, fun A hA => ?_⟩
  · simpa [Set.finrank] using finrank_range_le_card (R := F) (fun i => ((β i : Matrix n n (ZMod 2)).map j))
  · have h1 := congrArg Subtype.val (β.sum_repr ⟨A, hA⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    have h2 : A.map j = ∑ i, j (β.repr ⟨A, hA⟩ i) • ((β i : Matrix n n (ZMod 2)).map j) := by
      ext a b
      conv_lhs => rw [← h1]
      simp [Matrix.sum_apply]
    rw [h2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma EF_mem {F n : Type*} [Field F] [Fintype n] {k : ℕ} (j : ZMod 2 →+* F) (e : n → Fin k → n → n → ZMod 2) (S' : Submodule F (Matrix n n F))
    (h : ∀ c a, (Matrix.of (e c a)).map j ∈ S') (v φ) : EF (fun c a i l => j (e c a i l)) v φ ∈ S' := by
  have : EF (fun c a i l => j (e c a i l)) v φ = ∑ c, ∑ a, (v c * φ a) • (Matrix.of (e c a)).map j := by
    ext i l
    simp [EF_apply, Bl, Matrix.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h c a)

lemma psi_sum {α I : Type*} [CommRing α] {m : ℕ} (s : Finset I) (H : Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) (A : I → Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) :
   psiF H (fun k l => ∑ i ∈ s, A i k l) = ∑ i ∈ s, psiF H (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psiF]
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [psi_add, ih]

lemma psi_map {F : Type*} [CommRing F] {m : ℕ} (j : ZMod 2 →+* F) (H A : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) :
    psiF (fun k l => j (H k l)) (fun k l => j (A k l)) = j (psiF H A) := by
  simp only [psiF, map_add, map_sum, map_mul, apply_ite j, map_zero]

lemma psi_EF {F : Type*} [Field F] {m k : ℕ} (j : ZMod 2 →+* F) (H : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (e : Fin m ⊕ Fin m → Fin k → Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (v φ) :
    psiF (fun k l => j (H k l)) (EF (fun c a i l => j (e c a i l)) v φ) = ∑ c, ∑ a, v c * φ a * j (psiF H (e c a)) := by
  have : (EF (fun c a i l => j (e c a i l)) v φ : Matrix _ _ F) = fun i l => ∑ c, ∑ a, v c * φ a * j (e c a i l) := rfl
  rw [this, psi_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [psi_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [psi_smul, psi_map]

/-- homogeneous version of Qf -/
def Qh {α : Type*} [CommRing α] {m : ℕ} (A : Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) : α :=
  ∑ k : Fin m, A (.inl k) (.inr k) * A (.inl k) (.inr k) + ∑ k : Fin m, ∑ l : Fin m, if k < l then A (.inl k) (.inr k) * A (.inl l) (.inr l) + A (.inl k) (.inr l) * A (.inl l) (.inr k)
     + A (.inl k) (.inl l) * A (.inr k) (.inr l) else 0

lemma ABS2 {F : Type*} [Field F] [Infinite F] [CharP F 2] (j : ZMod 2 →+* F) {m k : ℕ} (e : Fin m ⊕ Fin m → Fin k → Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2)
    (b : Fin k → Fin m ⊕ Fin m → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (s1 : ∀ c a i l, e c a i l = e l a i c) (s2 : ∀ c a i l, e c a i l = e c a l i) (h0 : ∀ c a i, e c a i i = 0)
    (S : Submodule (ZMod 2) (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2))) (hS : ∀ c a, Matrix.of (e c a) ∈ S)
    (H : Fin k → Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (hc : ∀ c a a', psiF (H a) (e c a') = psiF (H a') (e c a))
    (h4 : ∀ (v : Fin m ⊕ Fin m → ZMod 2) (φ : Fin k → ZMod 2), Qh (fun i l => Bl (fun c a => e c a i l) v φ) + Bl (fun c a => b a c) v φ * Bl (fun c a => b a c) v φ
       + ∑ a, φ a * ∑ c, ∑ a', v c * φ a' * psiF (H a) (e c a') = 0) :
    k ≤ Module.finrank (ZMod 2) S := by
  classical
  obtain ⟨S', hS1, hS2⟩ := SF j S
  obtain ⟨p1, p2, p3, p4⟩ := EF_basic (fun c a i l => j (e c a i l)) (fun c a i l => by rw [s1]) (fun c a i l => by rw [s2]) (fun c a i => by rw [h0, map_zero])
  have hrep : RepQ j (fun v φ => Qh (fun i l => Bl (fun c a => e c a i l) v φ) + Bl (fun c a => b a c) v φ * Bl (fun c a => b a c) v φ
       + ∑ a, φ a * ∑ c, ∑ a', v c * φ a' * psiF (H a) (e c a'))
       (fun v φ => Qh (fun i l => Bl (fun c a => j (e c a i l)) v φ) + Bl (fun c a => j (b a c)) v φ * Bl (fun c a => j (b a c)) v φ
       + ∑ a, φ a * ∑ c, ∑ a', (v c * v c) * φ a' * j (psiF (H a) (e c a'))) := by
    refine RepQ.add (RepQ.add (RepQ.add (RepQ.sum _ fun k => RepQ.mul j _ _) (RepQ.sum _ fun k => RepQ.sum _ fun l => RepQ.ite _ (((RepQ.mul j _ _).add (RepQ.mul j _ _)).add (RepQ.mul j _ _)))) (RepQ.mul j _ _)) ?_
    refine ⟨fun c c' a a' => if c = c' then psiF (H a) (e c a') else 0, fun v φ => ?_, fun v φ => ?_⟩
    · simp only [BQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => ?_
      simp [z2sq]; ring
    · simp only [BQ, Finset.mul_sum, apply_ite j, map_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => ?_
      simp; ring
  have h5 := hrep.vanish h4
  have := caseTwo (EF (fun c a i l => j (e c a i l))) S' (EF_mem j e S' fun c a => hS2 _ (hS c a)) p1 p2 p3 (bF (fun a c => j (b a c))) (bF_inj j b hb) ?_
  · simp at this; omega
  · intro v0 f hf hr l hl
    have h6 := h5 l f
    have e1 : ∀ i i', Bl (fun c a => j (e c a i i')) l f = 0 := fun i i' => by rw [← EF_apply (fun c a i l => j (e c a i l)), hl]; rfl
    have e2 : Bl (fun c a => j (b a c)) l f = ∑ i, bF (fun a c => j (b a c)) f i * l i := by
      simp only [Bl, bF_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    have e3 : ∑ a, f a * ∑ c, ∑ a', (l c * l c) * f a' * j (psiF (H a) (e c a')) = 0 := by
      obtain ⟨h, hh⟩ := hr (fun c => l c * l c)
      have e4 : ∀ a, ∑ c, ∑ a', (l c * l c) * f a' * j (psiF (H a) (e c a')) = ∑ c, ∑ a', v0 c * h a' * j (psiF (H a) (e c a')) := by
        intro a
        rw [← psi_EF j (H a) e (fun c => l c * l c) f, ← hh, psi_EF]
      simp only [e4]
      have e5 : ∑ a, f a * ∑ c, ∑ a', v0 c * h a' * j (psiF (H a) (e c a')) = ∑ a', h a' * ∑ c, ∑ a, v0 c * f a * j (psiF (H a') (e c a)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by rw [hc c a a']; ring
      rw [e5]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [← psi_EF, hf]
      simp [psiF]
    rw [e3, e2] at h6
    simp only [Qh, e1] at h6
    simp at h6
    simp only [Fintype.sum_sum_type]
    exact h6

lemma ABS1 {F : Type*} [Field F] [Infinite F] [CharP F 2] (j : ZMod 2 →+* F) {m k : ℕ} (e : Fin m ⊕ Fin m → Fin k → Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2)
    (b : Fin k → Fin m ⊕ Fin m → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (s1 : ∀ c a i l, e c a i l = e l a i c) (s2 : ∀ c a i l, e c a i l = e c a l i) (h0 : ∀ c a i, e c a i i = 0)
    (S : Submodule (ZMod 2) (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2))) (hS : ∀ c a, Matrix.of (e c a) ∈ S)
    (hdim : Module.finrank (ZMod 2) S ≤ k)
    (γ : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (hγ : ∀ c a, ∑ i, ∑ l, γ i l * e c a i l = b a c)
    (hbb : ∀ a a' i l, ∑ c, b a (Sum.swap c) * e c a' i l = ∑ c, b a' (Sum.swap c) * e c a i l)
    (J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)) (hJ : J ∈ S) (hJ1 : ∑ k : Fin m, J (.inl k) (.inr k) = 1) : False := by
  classical
  obtain ⟨p1, p2, p3, p4⟩ := EF_basic (fun c a i l => j (e c a i l)) (fun c a i l => by rw [s1]) (fun c a i l => by rw [s2]) (fun c a i => by rw [h0, map_zero])
  have hkey : ∀ f l, EF (fun c a i l => j (e c a i l)) l f = 0 → ∑ i, bF (fun a c => j (b a c)) f i * l i = 0 := by
    intro f l hl
    have e1 : ∑ i, ∑ i', j (γ i i') * EF (fun c a i l => j (e c a i l)) l f i i' = ∑ i, bF (fun a c => j (b a c)) f i * l i := by
      simp only [EF_apply, Bl, bF_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hγ c a]
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    rw [← e1, hl]; simp
  obtain ⟨S', hS1, hS2⟩ := SF j S
  have hell := caseOne (EF (fun c a i l => j (e c a i l))) S' (EF_mem j e S' fun c a => hS2 _ (hS c a)) p1 p2 p3 p4 (bF (fun a c => j (b a c))) (bF_inj j b hb) hkey
    (by
      intro f h
      ext i l
      have e1 : ∀ f h : Fin k → F, EF (fun c a i l => j (e c a i l)) (fun k => bF (fun a c => j (b a c)) f k.swap) h i l =
          ∑ a, ∑ a', f a * h a' * j (∑ c, b a (Sum.swap c) * e c a' i l) := by
        intro f h
        simp only [EF_apply, Bl, bF_apply, Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      rw [e1, e1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by rw [hbb a c]; ring)
    (by simpa using hS1.trans hdim)
  have hell2 : ∀ c a, ∑ k : Fin m, e c a (.inl k) (.inr k) = 0 := by
    intro c a
    have := hell (Pi.single c 1) (Pi.single a 1)
    simp only [EF_apply, Bl, Pi.single_apply] at this
    simp at this
    rw [← map_sum] at this
    exact (map_eq_zero j).1 this
  let ℓ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun A => ∑ k : Fin m, A (.inl k) (.inr k)
      map_add' := fun A B => by simp [Finset.sum_add_distrib]
      map_smul' := fun a B => by simp [Finset.mul_sum] }
  have hlt : S ⊓ LinearMap.ker ℓ < S := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : J ∈ S ⊓ LinearMap.ker ℓ := by rw [h]; exact hJ
    have h2 : ∑ k : Fin m, J (.inl k) (.inr k) = 0 := this.2
    rw [hJ1] at h2; exact one_ne_zero h2
  have hf := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨S'', hS1', hS2'⟩ := SF j (S ⊓ LinearMap.ker ℓ)
  have := caseTwo (EF (fun c a i l => j (e c a i l))) S'' (EF_mem j e S'' fun c a => hS2' _ ⟨hS c a, hell2 c a⟩) p1 p2 p3 (bF (fun a c => j (b a c))) (bF_inj j b hb)
    (fun v0 f _ _ l => hkey f l)
  simp at this
  omega

def Mt {m : ℕ} {n : Type} : Dom m n →ₗ[ZMod 2] Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) where
  toFun := fun q => Matrix.of fun i l => match i, l with
    | .inl k, .inl l => if h : k < l then q.1 ⟨(k, l), h⟩ else if h : l < k then q.1 ⟨(l, k), h⟩ else 0
    | .inr k, .inr l => if h : k < l then q.2.1 ⟨(k, l), h⟩ else if h : l < k then q.2.1 ⟨(l, k), h⟩ else 0
    | .inl k, .inr l => q.2.2.1 (k, l)
    | .inr k, .inl l => q.2.2.1 (l, k)
  map_add' := by
    intro a b; ext (i | i) (l | l) <;> simp <;> split_ifs <;> simp
  map_smul' := by
    intro a b; ext (i | i) (l | l) <;> simp

lemma Mt_psi {ι : Type} {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (q : Dom m (Fin m ⊕ Fin m)) (i : ι) :
    Rw .inl .inr y q i = psiF (Mt q) (fun k l => y i k * y i l) + (q.2.2.2.1 + ∑ k, q.2.2.2.2 k * y i k) := by
  have e1 : ∑ p : Pr m, q.1 p * (y i (.inl p.1.1) * y i (.inl p.1.2)) = ∑ k : Fin m, ∑ l : Fin m, if k < l then Mt q (.inl k) (.inl l) * (y i (.inl k) * y i (.inl l)) else 0 := by
    rw [← sum_Pr (fun k l => Mt q (.inl k) (.inl l) * (y i (.inl k) * y i (.inl l)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : Mt q (.inl p.1.1) (.inl p.1.2) = q.1 p := by simp [Mt, p.2]
    rw [this]
  have e2 : ∑ p : Pr m, q.2.1 p * (y i (.inr p.1.1) * y i (.inr p.1.2)) = ∑ k : Fin m, ∑ l : Fin m, if k < l then Mt q (.inr k) (.inr l) * (y i (.inr k) * y i (.inr l)) else 0 := by
    rw [← sum_Pr (fun k l => Mt q (.inr k) (.inr l) * (y i (.inr k) * y i (.inr l)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : Mt q (.inr p.1.1) (.inr p.1.2) = q.2.1 p := by simp [Mt, p.2]
    rw [this]
  have e3 : ∑ p : Fin m × Fin m, q.2.2.1 p * (y i (.inl p.1) * y i (.inr p.2)) = ∑ k : Fin m, ∑ l : Fin m, Mt q (.inl k) (.inr l) * (y i (.inl k) * y i (.inr l)) := by
    rw [Fintype.sum_prod_type]; rfl
  show ∑ p, q.1 p * (y i (.inl p.1.1) * y i (.inl p.1.2)) + ∑ p, q.2.1 p * (y i (.inr p.1.1) * y i (.inr p.1.2))
    + ∑ p, q.2.2.1 p * (y i (.inl p.1) * y i (.inr p.2)) + q.2.2.2.1 + ∑ k, q.2.2.2.2 k * y i k = _
  rw [e1, e2, e3]; unfold psiF; ring

lemma Mt_surj {ι : Type} {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2))
    (hs : ∀ k l, B k l = B l k) (h0 : ∀ k, B k k = 0) (h : (fun i => psiF B (fun k l => y i k * y i l)) ∈ LinearMap.range (Aw y)) :
    B ∈ Submodule.map Mt (LinearMap.ker (Rw .inl .inr y)) := by
  obtain ⟨q, hq⟩ := h
  let Q : Dom m (Fin m ⊕ Fin m) := (fun p => B (.inl p.1.1) (.inl p.1.2), fun p => B (.inr p.1.1) (.inr p.1.2), fun p => B (.inl p.1) (.inr p.2), q.1, q.2)
  have hQ : Mt Q = B := by
    ext (i | i) (l | l)
    · rcases lt_trichotomy i l with h | h | h
      · simp [Mt, Q, h]
      · simp [Mt, h, h0]
      · simp [Mt, Q, h, h.not_gt, hs (.inl i) (.inl l)]
    · rfl
    · exact hs _ _
    · rcases lt_trichotomy i l with h | h | h
      · simp [Mt, Q, h]
      · simp [Mt, h, h0]
      · simp [Mt, Q, h, h.not_gt, hs (.inr i) (.inr l)]
  refine ⟨Q, ?_, hQ⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  funext i
  rw [Mt_psi, hQ]
  have this : q.1 + ∑ k, q.2 k * y i k = psiF B (fun k l => y i k * y i l) := congrFun hq i
  show psiF B _ + (q.1 + ∑ k, q.2 k * y i k) = 0
  rw [this]
  exact two_z _

def ea {ι : Type} [Fintype ι] {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (f : ι → ZMod 2) (b v : (Fin m ⊕ Fin m) → ZMod 2) (k l : Fin m ⊕ Fin m) : ZMod 2 :=
  Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap + Wb b v k l

lemma psi_comm {α : Type*} [CommRing α] {m : ℕ} (H A : Fin m ⊕ Fin m → Fin m ⊕ Fin m → α) : psiF H A = psiF A H := by
  simp only [psiF, mul_comm]

lemma psi_Tm {ι : Type} [Fintype ι] {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (w : ι → ZMod 2) :
    psiF B (Tm y w) = ∑ i, psiF B (fun k l => y i k * y i l) * w i := by
  have : Tm y w = fun k l => ∑ i, w i * (y i k * y i l) := rfl
  rw [this, psi_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [psi_smul, mul_comm]

lemma Tm_bil {ι : Type} [Fintype ι] {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (w : ι → ZMod 2) (b c : (Fin m ⊕ Fin m) → ZMod 2) :
    ∑ k, ∑ l, Tm y w k l * (b k * c l) = ∑ i, w i * ((∑ k, b k * y i k) * (∑ l, c l * y i l)) := by
  have e : ∀ i, w i * ((∑ k, b k * y i k) * (∑ l, c l * y i l)) = ∑ k, ∑ l, w i * (y i k * y i l) * (b k * c l) := by
    intro i
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  symm
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Tm, Finset.sum_mul]

structure Kel {ι : Type} [Fintype ι] {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (f : ι → ZMod 2) (α : ZMod 2) (b : (Fin m ⊕ Fin m) → ZMod 2) : Prop where
  s0 : ∑ i, f i = 0
  s1 : ∀ k, ∑ i, f i * y i k = 0
  s2 : ∀ k l, Tm y f k l = 0
  aff : ∀ i, f i = α + ∑ k, b k * y i k

lemma swsum {ι : Type} {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (v : (Fin m ⊕ Fin m) → ZMod 2) (i : ι) :
    ∑ j, v j * y i (Sum.swap j) = ∑ j, v (Sum.swap j) * y i j := by
  rw [← sum_swap (fun j => v (Sum.swap j) * y i j)]
  simp only [Sum.swap_swap]

lemma Kel.wW {ι : Type} [Fintype ι] {m : ℕ} {y : ι → (Fin m ⊕ Fin m) → ZMod 2} {f : ι → ZMod 2} {α : ZMod 2} {b : (Fin m ⊕ Fin m) → ZMod 2} (h : Kel y f α b)
    (v : (Fin m ⊕ Fin m) → ZMod 2) : ∑ i, f i * ∑ j, v j * y i j = 0 ∧ ∀ k, ∑ i, (f i * ∑ j, v j * y i j) * y i k = 0 := by
  constructor
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_congr rfl fun i _ => show f i * (v k * y i k) = v k * (f i * y i k) by ring, ← Finset.mul_sum, h.s1, mul_zero]
  · intro l
    have e : ∀ i, f i * (∑ k, v k * y i k) * y i l = ∑ k, v k * (f i * (y i k * y i l)) := by
      intro i
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := h.s2 k l
    simp only [Tm] at this
    rw [← Finset.mul_sum, this, mul_zero]

lemma ea_symm {ι : Type} [Fintype ι] {m : ℕ} (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (f : ι → ZMod 2) (b v k l) : ea y f b v k l = ea y f b v l k := by
  rw [ea, ea, Tsymm, Wb_symm]

lemma ea_ell {ι : Type} [Fintype ι] {m : ℕ} (hm : (m : ZMod 2) = 1) (y : ι → (Fin m ⊕ Fin m) → ZMod 2) (f : ι → ZMod 2) (b v) :
    ∑ k : Fin m, ea y f b v (.inl k) (.inr k) = ∑ k : Fin m, Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) (.inl k) (.inr k) := by
  simp only [ea, Finset.sum_add_distrib]
  rw [Wb_ell hm, add_zero]
  exact Finset.sum_congr rfl fun k _ => Tsymm _ _ _ _

lemma Kel.diag {ι : Type} [Fintype ι] {m : ℕ} {y : ι → (Fin m ⊕ Fin m) → ZMod 2} {f : ι → ZMod 2} {α : ZMod 2} {b : (Fin m ⊕ Fin m) → ZMod 2} (h : Kel y f α b)
    (v k) : ea y f b v k k = 0 := by
  rw [ea, Wb_diag, add_zero]
  have := (h.wW (fun j => v (Sum.swap j))).2 k.swap
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by beta_reduce; rw [swsum, z2sq]

/-- key membership (1) -/
lemma Kel.mem {ι : Type} [Fintype ι] {m : ℕ} (hm : (m : ZMod 2) = 1) {y : ι → (Fin m ⊕ Fin m) → ZMod 2} {f : ι → ZMod 2} {α : ZMod 2} {b : (Fin m ⊕ Fin m) → ZMod 2} (h : Kel y f α b)
    (hP : ∀ w w' : ι → ZMod 2, ∑ i, w i = 0 → (∀ k, ∑ i, w i * y i k = 0) → ∑ i, w' i = 0 → (∀ k, ∑ i, w' i * y i k = 0) →
      ∑ i, w' i * w i = Pf Sum.inl Sum.inr (Tm y w') (Tm y w)) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    Matrix.of (fun k l => ea y f b v k l + (∑ k : Fin m, ea y f b v (.inl k) (.inr k) + ∑ j, b j * v j) * J2 k l) ∈ Submodule.map Mt (LinearMap.ker (Rw .inl .inr y)) := by
  set t := ∑ k : Fin m, ea y f b v (.inl k) (.inr k) + ∑ j, b j * v j with ht
  apply Mt_surj
  · intro k l
    have : (J2 k l : ZMod 2) = J2 l k := by
      simp only [J2]; congr 1; apply propext; constructor <;> (rintro rfl; simp)
    simp only [Matrix.of_apply, this, ea_symm y f b v k l]
  · intro k
    have : (J2 k k : ZMod 2) = 0 := by rcases k with k | k <;> simp [J2]
    simp only [Matrix.of_apply, h.diag, this, mul_zero, add_zero]
  · apply Wperp
    intro w hw1 hw2
    have e0 : psiF (fun k l => ea y f b v k l + t * J2 k l) (Tm y w) = psiF (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Tm y w)
       + psiF (wdg b (fun k => v k.swap)) (Tm y w) + (∑ j, b j * v j) * psiF J2 (Tm y w) + t * psiF J2 (Tm y w) := by
      have : (fun k l => ea y f b v k l + t * J2 k l) = fun k l => (Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap +
         (wdg b (fun k => v k.swap) k l + (∑ j, b j * v j) * J2 k l)) + t * J2 k l := rfl
      rw [this, psi_add', psi_add', psi_add', psi_comm (fun k l => t * J2 k l), psi_smul, psi_comm (fun k l => (∑ j, b j * v j) * J2 k l), psi_smul, psi_comm (Tm y w) J2]; ring
    refine (psi_Tm y (fun k l => ea y f b v k l + t * J2 k l) w).symm.trans ?_
    rw [e0]
    have hW := h.wW (fun j => v (Sum.swap j))
    have e1 := hP w (fun i => f i * ∑ j, v j * y i (Sum.swap j)) hw1 hw2 (by simp only [swsum]; exact hW.1) (by simp only [swsum]; exact hW.2)
    rw [Pf_eq _ _ (fun k l => Tsymm _ _ _ _)] at e1
    have e2 : psiF (wdg b (fun k => v k.swap)) (Tm y w) = ∑ i, w i * ((∑ k, b k * y i k) * (∑ l, v (Sum.swap l) * y i l)) := by
      rw [psi_comm, psi_wdg _ (fun k l => Tsymm _ _ _ _) (fun k => ?_), Tm_bil]
      rw [← hw2 k]; exact Finset.sum_congr rfl fun i _ => by rw [z2sq]
    have e3 : ∑ i, (f i * ∑ j, v j * y i (Sum.swap j)) * w i + ∑ i, w i * ((∑ k, b k * y i k) * (∑ l, v (Sum.swap l) * y i l)) = 0 := by
      rw [← Finset.sum_add_distrib]
      have e4 : ∀ i, (f i * ∑ j, v j * y i (Sum.swap j)) * w i + w i * ((∑ k, b k * y i k) * (∑ l, v (Sum.swap l) * y i l)) = α * (∑ l, v (Sum.swap l) * (w i * y i l)) := by
        intro i
        have : ∑ l, v (Sum.swap l) * (w i * y i l) = w i * ∑ l, v (Sum.swap l) * y i l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [this, swsum, h.aff i]
        linear_combination (w i) * (∑ l, v (Sum.swap l) * y i l) * two_z (∑ k, b k * y i k)
      rw [Finset.sum_congr rfl fun i _ => e4 i, ← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.sum_eq_zero, mul_zero]
      intro k _
      rw [← Finset.mul_sum, hw2, mul_zero]
    rw [e2, psi_J', ht, ea_ell hm]
    generalize (∑ k : Fin m, Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) (.inl k) (.inr k)) = p1 at *
    generalize (∑ k : Fin m, Tm y w (.inl k) (.inr k)) = p2 at *
    generalize (∑ j, b j * v j) = p3 at *
    linear_combination e3 - e1 + two_z (p3 * p2)

lemma Kel.four {ι : Type} [Fintype ι] {m : ℕ} (hm : (m : ZMod 2) = 1) (hc : ((Fintype.card (Pr m) : ℕ) : ZMod 2) = 0) {y : ι → (Fin m ⊕ Fin m) → ZMod 2} {f : ι → ZMod 2} {α : ZMod 2} {b : (Fin m ⊕ Fin m) → ZMod 2} (h : Kel y f α b)
    (β0 : ZMod 2) (β : (Fin m ⊕ Fin m) → ZMod 2) (hq : ∀ i, ∑ k : Fin m, y i (.inl k) * y i (.inr k) = β0 + ∑ k, β k * y i k)
    (uniq : ∀ (α' : ZMod 2) (b' : (Fin m ⊕ Fin m) → ZMod 2), (∀ i, f i = α' + ∑ k, b' k * y i k) → b' = b)
    (u : (Fin m ⊕ Fin m) → ZMod 2) (H : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ZMod 2) (hHs : ∀ k l, H k l = H l k) (hH0 : ∀ k, H k k = 0)
    (c1 : ∀ i, f i = ∑ k : Fin m, H (.inl k) (.inr k) + ∑ k, u (Sum.swap k) * y i k)
    (c2 : ∀ v : (Fin m ⊕ Fin m) → ZMod 2, Qf .inl .inr (Tm y (fun i => f i * ∑ k, v k * y i k)) = (∑ k, v k * u k
      + (∑ k : Fin m, H (.inl k) (.inr k)) * (∑ k, v k * u k) + ∑ k, ∑ l, v k * u (Sum.swap l) * H k l
      + psiF H (fun k l => Tm y (fun i => f i * ∑ k, v k * y i k) k.swap l.swap))) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    Qf Sum.inl Sum.inr (ea y f b v) = ∑ j, b j * v j + psiF H (ea y f b v) ∧ ∑ k : Fin m, ea y f b v (.inl k) (.inr k) = 0
     ∧ Pf Sum.inl Sum.inr (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Wb b v) = 0 ∧
      ∀ b', Pf Sum.inl Sum.inr (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Wb b' v) = 0 := by
  have hu := uniq _ _ c1
  have hW := h.wW (fun j => v (Sum.swap j))
  have hl : ∑ k : Fin m, Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) (.inl k) (.inr k) = 0 := by
    have e1 : ∑ k : Fin m, Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) (.inl k) (.inr k) =
       ∑ i, (f i * ∑ j, v (Sum.swap j) * y i j) * ∑ k : Fin m, y i (.inl k) * y i (.inr k) := by
      simp only [Tm, swsum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [e1]
    simp only [hq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hW.1, zero_mul, zero_add]
    simp only [Finset.mul_sum (Finset.univ : Finset (Fin m ⊕ Fin m)) (fun k => β k * _)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_congr rfl fun i _ => show (f i * ∑ j, v (Sum.swap j) * y i j) * (β k * y i k) = β k * ((f i * ∑ j, v (Sum.swap j) * y i j) * y i k) by ring,
      ← Finset.mul_sum, hW.2, mul_zero]
  set A := Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) with hA
  have hAs : ∀ k l, A k l = A l k := fun k l => Tsymm _ _ _ _
  have hA0 : ∀ k, A k k = 0 := by
    intro k
    rw [← hW.2 k]
    exact Finset.sum_congr rfl fun i _ => by beta_reduce; rw [swsum, z2sq]
  have hAv : ∀ k, ∑ l, A (Sum.swap k) (Sum.swap l) * v l = 0 := by
    intro k
    have e : ∑ l, A (Sum.swap k) (Sum.swap l) * v l = ∑ l, A (Sum.swap k) l * v (Sum.swap l) := by
      rw [← sum_swap (fun l => A (Sum.swap k) l * v (Sum.swap l))]; simp only [Sum.swap_swap]
    rw [e, ← hW.2 k.swap]
    simp only [hA, Tm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [swsum]
    have e2 : ∑ l, f i * (∑ j, v (Sum.swap j) * y i j) * (y i (Sum.swap k) * y i l) * v (Sum.swap l) = f i * y i (Sum.swap k) * ((∑ j, v (Sum.swap j) * y i j) * (∑ j, v (Sum.swap j) * y i j)) := by
      generalize hT : (∑ j, v (Sum.swap j) * y i j) = T
      have : ∑ l, f i * T * (y i (Sum.swap k) * y i l) * v (Sum.swap l) = f i * T * y i (Sum.swap k) * ∑ j, v (Sum.swap j) * y i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, hT]; ring
    rw [e2, z2sq]; ring
  have hlA' : ∑ k : Fin m, (fun k l => A (Sum.swap k) (Sum.swap l)) (.inl k) (.inr k) = 0 := by
    rw [← hl]; exact Finset.sum_congr rfl fun k _ => hAs _ _
  have hP0 : ∀ b', Pf Sum.inl Sum.inr (fun k l => A (Sum.swap k) (Sum.swap l)) (Wb b' v) = 0 := fun b' =>
    L1 hm _ (fun k l => hAs _ _) (fun k => hA0 _) b' v hAv hlA'
  refine ⟨?_, by rw [ea_ell hm]; exact hl, hP0 b, hP0⟩
  have e0 : ea y f b v = fun k l => A (Sum.swap k) (Sum.swap l) + Wb b v k l := rfl
  have c3 := c2 (fun j => v (Sum.swap j))
  simp only [← swsum] at c3
  rw [← hA] at c3
  have e5 : ∑ k, v (Sum.swap k) * u k = ∑ j, b j * v j := by
    rw [← sum_swap (fun j => b j * v j), ← hu]
    simp only [Sum.swap_swap]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have e6 : ∑ k, ∑ l, v (Sum.swap k) * u (Sum.swap l) * H k l = psiF H (wdg b (fun k => v k.swap)) := by
    rw [psi_wdg H hHs hH0, Finset.sum_comm, ← hu]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hHs l k]; ring
  rw [e5, e6] at c3
  have e7 : psiF H (ea y f b v) = psiF H (fun k l => A (Sum.swap k) (Sum.swap l)) + (psiF H (wdg b (fun k => v k.swap)) + (∑ j, b j * v j) * ∑ k : Fin m, H (.inl k) (.inr k)) := by
    have e8 : Wb b v = fun k l => wdg b (fun k => v k.swap) k l + (∑ j, b j * v j) * J2 k l := rfl
    have e9 : psiF H (Wb b v) = psiF H (wdg b (fun k => v k.swap)) + (∑ j, b j * v j) * ∑ k : Fin m, H (.inl k) (.inr k) := by
      rw [e8, psi_add, psi_smul, psi_J]
    rw [e0, psi_add, e9]
  rw [e7, e0, Qf_add, hP0 b, Q_W hm hc, Qf_swap A hAs, c3]; ring

lemma Qh_eq {m : ℕ} (A : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) : Qh A = Qf Sum.inl Sum.inr A := by
  simp only [Qh, Qf, z2sq]

lemma Wb_add {m : ℕ} (b b' v : Fin m ⊕ Fin m → ZMod 2) (k l) : Wb (fun i => b i + b' i) v k l = Wb b v k l + Wb b' v k l := by
  simp only [Wb, wdg, add_mul, Finset.sum_add_distrib]; ring

/-- polarised identity -/
lemma polar4 {ι : Type} [Fintype ι] {m : ℕ} (hm : (m : ZMod 2) = 1) {y : ι → (Fin m ⊕ Fin m) → ZMod 2} {f g : ι → ZMod 2} {α α' : ZMod 2} {b b' : (Fin m ⊕ Fin m) → ZMod 2}
    (h : Kel y f α b) (h' : Kel y g α' b')
    (hP : ∀ w w' : ι → ZMod 2, ∑ i, w i = 0 → (∀ k, ∑ i, w i * y i k = 0) → ∑ i, w' i = 0 → (∀ k, ∑ i, w' i * y i k = 0) →
      ∑ i, w' i * w i = Pf Sum.inl Sum.inr (Tm y w') (Tm y w)) (v : (Fin m ⊕ Fin m) → ZMod 2)
    (hl : ∑ k : Fin m, ea y f b v (.inl k) (.inr k) = 0)
    (p1 : ∀ b', Pf Sum.inl Sum.inr (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Wb b' v) = 0)
    (p2 : ∀ b', Pf Sum.inl Sum.inr (fun k l => Tm y (fun i => g i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Wb b' v) = 0) :
    Pf Sum.inl Sum.inr (ea y f b v) (ea y g b' v) = 0 := by
  have hW := h.wW (fun j => v (Sum.swap j))
  have hW' := h'.wW (fun j => v (Sum.swap j))
  have e0 : ∀ f b, ea y f b v = fun k l => (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) k l + Wb b v k l := fun _ _ => rfl
  have e1 : Pf Sum.inl Sum.inr (Wb b v) (Wb b' v) = 0 := L1 hm _ (Wb_symm b v) (Wb_diag b v) b' v (Wb_mul b v) (Wb_ell hm b v)
  have e2 := hP (fun i => g i * ∑ j, v j * y i (Sum.swap j)) (fun i => f i * ∑ j, v j * y i (Sum.swap j))
    (by simp only [swsum]; exact hW'.1) (by simp only [swsum]; exact hW'.2) (by simp only [swsum]; exact hW.1) (by simp only [swsum]; exact hW.2)
  have e3 : ∑ i, (f i * ∑ j, v j * y i (Sum.swap j)) * (g i * ∑ j, v j * y i (Sum.swap j)) = 0 := by
    have : ∀ i, (f i * ∑ j, v j * y i (Sum.swap j)) * (g i * ∑ j, v j * y i (Sum.swap j)) = α' * (f i * ∑ j, v (Sum.swap j) * y i j) + ∑ k, b' k * ((f i * ∑ j, v (Sum.swap j) * y i j) * y i k) := by
      intro i
      have e4 : ∑ k, b' k * ((f i * ∑ j, v (Sum.swap j) * y i j) * y i k) = (f i * ∑ j, v (Sum.swap j) * y i j) * ∑ k, b' k * y i k := by
        symm
        refine (Finset.mul_sum _ _ _).trans ?_
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e4, h'.aff i, swsum]
      have := z2sq (∑ j, v (Sum.swap j) * y i j)
      linear_combination (f i * (α' + ∑ k, b' k * y i k)) * this
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum, hW.1, Finset.sum_comm]
    rw [mul_zero, zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, hW.2, mul_zero]
  rw [e3] at e2
  have hs1 : ∀ (f : ι → ZMod 2) k l, Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k l = Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) l k := fun f k l => Tsymm _ _ _ _
  have e5 : ∀ A B : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2, (∀ k l, A k l = A l k) → (∀ k l, B k l = B l k) →
     Pf Sum.inl Sum.inr (fun k l => A (Sum.swap k) (Sum.swap l)) (fun k l => B (Sum.swap k) (Sum.swap l)) = Pf Sum.inl Sum.inr A B := by
    intro A B hA hB
    simp only [Pf, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_congr rfl fun k _ => hA (.inr k) (.inl k), Finset.sum_congr rfl fun k _ => hB (.inr k) (.inl k)]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA (.inr l), hB (.inr k)]
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [e0 f, e0 g, Pf_add, Pf_comm _ (fun k l => Tm y (fun i => g i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap), Pf_add,
    Pf_comm _ (Wb b' v), Pf_add, p2, Pf_comm (Wb b' v), p1, Pf_comm (Wb b' v), e1, Pf_comm, e5 _ _ (hs1 f) (hs1 g), ← e2]
  simp

lemma Bl_single {n : Type} [Fintype n] [DecidableEq n] {k : ℕ} (β : n → Fin k → ZMod 2) (c : n) (φ : Fin k → ZMod 2) :
    Bl β (Pi.single c 1) φ = ∑ a, φ a * β c a := by
  rw [Bl, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc
    simp [Pi.single_apply, hc]
  · simp

lemma sum_two {k : ℕ} (a a' : Fin k) (F : Fin k → ZMod 2) : ∑ x, ((Pi.single a 1 + Pi.single a' 1 : Fin k → ZMod 2)) x * F x = F a + F a' := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

lemma fin2 {N m : ℕ} (hm : m % 4 = 1) (hNodd : N % 2 = 1) (hN : N = 2 * Fintype.card (Pr m) + m * m + 1 + 2 * m + 1)
    (G' : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ)
    (hG : ∀ k l, G' k l = G' l k) (x : Fin N → (Fin m ⊕ Fin m) → ℤ) (σ lam : ℤ) (hlam : lam % 2 = 1) (hσ : σ % 2 = 1)
    (rel : ∀ i j, (qG .inl .inr G' x i + qG .inl .inr G' x j - gG .inl .inr G' x i j)^2 - σ * (qG .inl .inr G' x i + qG .inl .inr G' x j - gG .inl .inr G' x i j) = if i = j then 0 else -2*lam)
    (gen : ∀ (a0 : ℤ) (a : (Fin m ⊕ Fin m) → ℤ), ∃ D : ℤ, D % 2 = 1 ∧ ∃ e : Fin N → ℤ, ∑ i, e i = D * a0 ∧ ∀ k, ∑ i, e i * x i k = D * a k) : False := by
  classical
  letI : LinearOrder (Fin m ⊕ Fin m) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have hm1 : (m : ZMod 2) = 1 := by
    have := dvd2_cast (a := (m:ℤ)) (b := 1) (by omega)
    simpa using this
  have hcard := card_Pr m
  have hc0 : ((Fintype.card (Pr m) : ℕ) : ZMod 2) = 0 := by
    have : Fintype.card (Pr m) % 2 = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, m = 4 * t + 1 := ⟨m / 4, by omega⟩
      have h2 : m * m = 4 * (4 * (t * t) + 2 * t) + 1 := by rw [ht]; ring
      omega
    have := dvd2_cast (a := (Fintype.card (Pr m) : ℤ)) (b := 0) (by omega)
    simpa using this
  have hN1 : ((N : ℕ) : ZMod 2) = 1 := by
    have := dvd2_cast (a := (N:ℤ)) (b := 1) (by omega)
    simpa using this
  obtain ⟨y, hy⟩ : ∃ y : Fin N → (Fin m ⊕ Fin m) → ZMod 2, y = fun i k => (x i k : ZMod 2) := ⟨_, rfl⟩
  have hP : ∀ w w' : Fin N → ZMod 2, ∑ i, w i = 0 → (∀ k, ∑ i, w i * y i k = 0) → ∑ i, w' i = 0 → (∀ k, ∑ i, w' i * y i k = 0) →
      ∑ i, w' i * w i = Pf Sum.inl Sum.inr (Tm y w') (Tm y w) := by
    subst hy
    exact fun w w' h1 h2 h3 h4 => P2 _ _ G' hG x σ lam hlam rel gen w w' h1 h2 h3 h4
  have hKU : perpS (LinearMap.range (Rw .inl .inr y)) ≤ LinearMap.range (Aw y) := by
    subst hy; exact KinU _ _ G' hG x σ lam hlam rel gen
  -- affine uniqueness
  have hAinj : ∀ q, Aw y q = 0 → q = 0 := by
    intro q hq
    have hq' : ∀ i, q.1 + ∑ k, q.2 k * y i k = 0 := fun i => congrFun hq i
    have key : ∀ (a0 : ℤ) (a : (Fin m ⊕ Fin m) → ℤ), (a0 : ZMod 2) * q.1 + ∑ k, q.2 k * (a k : ZMod 2) = 0 := by
      intro a0 a
      obtain ⟨D, hD, e, he0, he⟩ := gen a0 a
      have hD' : (D : ZMod 2) = 1 := by
        have := dvd2_cast (a := D) (b := 1) (by omega)
        simpa using this
      have h1 := congrArg (Int.cast : ℤ → ZMod 2) he0
      have h2 := fun k => congrArg (Int.cast : ℤ → ZMod 2) (he k)
      push_cast at h1 h2
      simp only [hD', one_mul] at h1 h2
      rw [← h1]
      simp only [← h2]
      have h3 : ∑ i, (e i : ZMod 2) * (q.1 + ∑ k, q.2 k * y i k) = 0 := Finset.sum_eq_zero fun i _ => by rw [hq', mul_zero]
      rw [← h3]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hy]; ring
    have k1 : q.1 = 0 := by simpa using key 1 0
    refine Prod.ext k1 (funext fun k => ?_)
    have := key 0 (Pi.single k 1)
    simpa [Pi.single_apply] using this
  obtain ⟨g, hg⟩ := (Aw y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hAinj)
  have hgA : ∀ q, g (Aw y q) = q := fun q => LinearMap.congr_fun hg q
  set K := perpS (LinearMap.range (Rw .inl .inr y)) with hK
  have hKel : ∀ f ∈ K, Kel y f (g f).1 (g f).2 := by
    intro f hf
    obtain ⟨h1, h2, h3, h4, h5⟩ := Kfacts _ _ _ f hf
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro (k | k) (l | l)
      · exact h3 k l
      · exact h5 k l
      · rw [Tsymm]; exact h5 l k
      · exact h4 k l
    · obtain ⟨q, hq⟩ := hKU hf
      intro i
      rw [← hq, hgA]; rfl
  let κ := Module.finBasis (ZMod 2) K
  set k := Module.finrank (ZMod 2) K with hk
  let b : Fin k → (Fin m ⊕ Fin m) → ZMod 2 := fun a => (g (κ a)).2
  have hb : LinearIndependent (ZMod 2) b := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have h1 : (g ((∑ a, t a • κ a : K) : Fin N → ZMod 2)).2 = 0 := by
      rw [← ht]
      simp [b, map_sum, Prod.snd_sum]
    have h2 := hKel _ (∑ a, t a • κ a : K).2
    have h3 : ∀ i, ((∑ a, t a • κ a : K) : Fin N → ZMod 2) i = (g ((∑ a, t a • κ a : K) : Fin N → ZMod 2)).1 := by
      intro i
      have := h2.aff i
      rw [h1] at this
      simpa using this
    have h4 := h2.s0
    simp only [h3] at h4
    simp [hN1] at h4
    have h5 : (∑ a, t a • κ a : K) = 0 := by
      apply Subtype.ext
      funext i
      rw [h3 i]
      simpa using h4
    exact Fintype.linearIndependent_iff.1 κ.linearIndependent t h5
  let e : Fin m ⊕ Fin m → Fin k → Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2 := fun c a i l => ea y (κ a) (b a) (Pi.single c 1) i l
  have he : ∀ c a i l, e c a i l = ∑ i', (κ a : Fin N → ZMod 2) i' * (y i' (Sum.swap c) * (y i' (Sum.swap i) * y i' (Sum.swap l)))
      + ((b a i * (if Sum.swap l = c then 1 else 0) + b a l * (if Sum.swap i = c then 1 else 0)) + b a c * (if l = Sum.swap i then 1 else 0)) := by
    intro c a i l
    simp only [e, ea, Wb, wdg, J2, Tm, Pi.single_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i' _ => by simp; ring
    · simp
  have sw : ∀ i l : Fin m ⊕ Fin m, (Sum.swap i = l) ↔ (Sum.swap l = i) := by
    intro i l; constructor <;> (rintro rfl; simp)
  have s1 : ∀ c a i l, e c a i l = e l a i c := by
    intro c a i l
    rw [he, he]
    have h1 : (if Sum.swap l = c then (1:ZMod 2) else 0) = if Sum.swap c = l then 1 else 0 := by simp only [sw l c]
    have h2 : (if l = Sum.swap i then (1:ZMod 2) else 0) = if Sum.swap i = l then 1 else 0 := by simp only [eq_comm]
    have h3 : (if c = Sum.swap i then (1:ZMod 2) else 0) = if Sum.swap i = c then 1 else 0 := by simp only [eq_comm]
    rw [h1, h2, h3]
    congr 1
    · exact Finset.sum_congr rfl fun i' _ => by ring
    · ring
  have s2 : ∀ c a i l, e c a i l = e c a l i := fun c a i l => ea_symm _ _ _ _ _ _
  have h0 : ∀ c a i, e c a i i = 0 := fun c a i => (hKel _ (κ a).2).diag _ _
  -- dimension of D
  let S0 := Submodule.map (Mt (m := m) (n := Fin m ⊕ Fin m)) (LinearMap.ker (Rw .inl .inr y))
  have hS0 : Module.finrank (ZMod 2) S0 + 1 ≤ k := by
    have h1 : Module.finrank (ZMod 2) S0 ≤ Module.finrank (ZMod 2) (LinearMap.ker (Rw .inl .inr y)) := Submodule.finrank_map_le _ _
    have h2 := LinearMap.finrank_range_add_finrank_ker (Rw .inl .inr y)
    have h3 := perp_ge (LinearMap.range (Rw .inl .inr y))
    rw [← hK, ← hk] at h3
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h2 h3
    omega
  have hmem : ∀ c a, Matrix.of (fun i l => e c a i l + (∑ k : Fin m, e c a (.inl k) (.inr k) + b a c) * J2 i l) ∈ S0 := by
    intro c a
    have := (hKel _ (κ a).2).mem hm1 hP (Pi.single c 1)
    have h1 : ∑ j, (g (κ a)).2 j * (Pi.single c 1 : (Fin m ⊕ Fin m) → ZMod 2) j = b a c := by simp [b, Pi.single_apply]
    rw [h1] at this
    exact this
  let Jm : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) := Matrix.of J2
  have hJ1 : ∑ k : Fin m, Jm (.inl k) (.inr k) = 1 := by simp [Jm, J2, hm1]
  have hsplit : ∀ c a (t : ZMod 2), Matrix.of (e c a) = Matrix.of (fun i l => e c a i l + t * J2 i l) - t • Jm := by
    intro c a t; ext i l; simp [Jm]
  by_cases hJ : Jm ∈ S0
  · -- J in D
    have hS : ∀ c a, Matrix.of (e c a) ∈ S0 := by
      intro c a
      rw [hsplit c a]
      exact Submodule.sub_mem _ (hmem c a) (Submodule.smul_mem _ _ hJ)
    obtain ⟨q, hq0, hqJ⟩ := hJ
    have hquad : ∀ i, ∑ k : Fin m, y i (.inl k) * y i (.inr k) = q.2.2.2.1 + ∑ k, q.2.2.2.2 k * y i k := by
      intro i
      have h1 := Mt_psi y q i
      rw [LinearMap.mem_ker.1 hq0, hqJ] at h1
      have h2 : psiF (Jm : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ZMod 2) (fun k l => y i k * y i l) = ∑ k : Fin m, y i (.inl k) * y i (.inr k) := psi_J' _
      rw [h2] at h1
      exact CharTwo.add_eq_zero.1 h1.symm
    have hz : ∀ a : ZMod 2, ((a.val : ℤ) : ZMod 2) = a := by decide
    have hF : ∀ f ∈ K, ∀ (c : Fin N → ℤ) (u : (Fin m ⊕ Fin m) → ℤ) (H : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ), (∀ i, (c i : ZMod 2) = f i) → ∑ i, c i = 0 → (∀ k, ∑ i, c i * x i k = 2 * u k) →
      (∀ k l, Tm x c k l = 2 * H k l) → (∀ k, (2:ℤ) ∣ H k k) → ∀ v,
      Qf Sum.inl Sum.inr (ea y f (g f).2 v) = ∑ j, (g f).2 j * v j + psiF (fun k l => (H k l : ZMod 2)) (ea y f (g f).2 v) ∧ ∑ k : Fin m, ea y f (g f).2 v (.inl k) (.inr k) = 0
       ∧ Pf Sum.inl Sum.inr (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Wb (g f).2 v) = 0 ∧
        ∀ b', Pf Sum.inl Sum.inr (fun k l => Tm y (fun i => f i * ∑ j, v j * y i (Sum.swap j)) k.swap l.swap) (Wb b' v) = 0 := by
      intro f hf c u H h1 h2 h3 h4 h5 v
      obtain ⟨c1, c2⟩ := C3 G' hG x σ lam hlam hσ rel gen y hy c u H h2 h3 h4 h5 f h1 _ _ hquad
      refine (hKel f hf).four hm1 hc0 _ _ hquad ?_ (fun k => (u k : ZMod 2)) (fun k l => (H k l : ZMod 2)) ?_ ?_ c1 c2 v
      · intro α' b' h6
        have h7 : f = Aw y (α', b') := funext h6
        rw [h7, hgA]
      · intro k l
        have h8 := h4 k l
        rw [Tsymm, h4] at h8
        have : H k l = H l k := by omega
        rw [this]
      · intro k
        have := dvd2_cast (a := H k k) (b := 0) (by simpa using h5 k)
        simpa using this
    have hlift : ∀ a, ∃ (c : Fin N → ℤ) (u : (Fin m ⊕ Fin m) → ℤ) (H : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℤ), (∀ i, (c i : ZMod 2) = (κ a : Fin N → ZMod 2) i) ∧ ∑ i, c i = 0 ∧ (∀ k, ∑ i, c i * x i k = 2 * u k) ∧
      (∀ k l, Tm x c k l = 2 * H k l) ∧ ∀ k, (2:ℤ) ∣ H k k := by
      intro a
      have h1 := hKel _ (κ a).2
      subst hy
      exact liftK x gen _ h1.s0 h1.s1 h1.s2
    choose c u H l1 l2 l3 l4 l5 using hlift
    have hφ : ∀ (φ : Fin k → ZMod 2) v, Qf Sum.inl Sum.inr (fun i l => Bl (fun c a => e c a i l) v φ) = Bl (fun c a => b a c) v φ
        + ∑ a, φ a * Bl (fun c a' => psiF (fun k l => (H a k l : ZMod 2)) (e c a')) v φ := by
      intro φ v
      have h1 := (hF _ (∑ a, φ a • κ a : K).2 (fun i => ∑ a, ((φ a).val : ℤ) * c a i) (fun k => ∑ a, ((φ a).val : ℤ) * u a k) (fun k l => ∑ a, ((φ a).val : ℤ) * H a k l)
        ?_ ?_ ?_ ?_ ?_ v).1
      · have hf : ∀ i, ((∑ a, φ a • κ a : K) : Fin N → ZMod 2) i = ∑ a, φ a * (κ a : Fin N → ZMod 2) i := by
          intro i; simp
        have hb1 : ∀ j, (g ((∑ a, φ a • κ a : K) : Fin N → ZMod 2)).2 j = ∑ a, φ a * b a j := by
          intro j; simp [b, map_sum, Prod.snd_sum]
        have hE : ea y ((∑ a, φ a • κ a : K) : Fin N → ZMod 2) (g ((∑ a, φ a • κ a : K) : Fin N → ZMod 2)).2 v = fun i l => Bl (fun c a => e c a i l) v φ := by
          funext i l
          have q1 : ∀ w : Fin m ⊕ Fin m → ZMod 2, ∀ i', ∑ j, w j * y i' (Sum.swap j) = ∑ c, w c * y i' (Sum.swap c) := fun _ _ => rfl
          simp only [Bl, he, ea, Wb, wdg, J2, Tm, hf, hb1, mul_add, Finset.sum_add_distrib]
          congr 1
          · simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i' _ => by ring
          · congr 1
            · congr 1
              · rw [Finset.sum_eq_single (Sum.swap l)]
                · simp only [if_true, mul_one, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun a _ => by ring
                · intro c _ hc; simp [Ne.symm hc]
                · simp
              · rw [Finset.sum_eq_single (Sum.swap i)]
                · simp only [if_true, mul_one, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun a _ => by ring
                · intro c _ hc; simp [Ne.symm hc]
                · simp
            · simp only [Finset.sum_mul]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hE] at h1
        rw [h1]
        congr 1
        · simp only [hb1, Bl, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        · have h2 : (fun k l => ((∑ a, ((φ a).val : ℤ) * H a k l : ℤ) : ZMod 2)) = fun k l => ∑ a, φ a * (H a k l : ZMod 2) := by
            funext k l; push_cast [hz]; simp
          rw [h2, psi_comm, psi_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [psi_smul, psi_comm]
          congr 1
          have h3 : (fun i l => Bl (fun c a => e c a i l) v φ) = fun i l => ∑ c, ∑ a, (v c * φ a) * e c a i l := rfl
          rw [h3, psi_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [psi_sum]
          exact Finset.sum_congr rfl fun a _ => psi_smul _ _ _
      · intro i
        push_cast [l1, hz]
        simp
      · rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, l2, mul_zero]
      · intro k
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun i _ => mul_assoc _ _ _, ← Finset.mul_sum, l3]; ring
      · intro k l
        simp only [Tm, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have := l4 a k l
        simp only [Tm] at this
        rw [Finset.sum_congr rfl fun i _ => mul_assoc _ _ _, ← Finset.mul_sum, this]; ring
      · intro k
        exact Finset.dvd_sum fun a _ => (l5 a k).mul_left _
    have hfin := ABS2 (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) e b hb s1 s2 h0 S0 hS (fun a k l => (H a k l : ZMod 2)) ?_ ?_
    · omega
    · intro c' a a'
      by_cases haa : a = a'
      · rw [haa]
      have r1 := hφ (Pi.single a 1 + Pi.single a' 1) (Pi.single c' 1)
      have r3 := (hF _ (κ a).2 _ _ _ (l1 a) (l2 a) (l3 a) (l4 a) (l5 a) (Pi.single c' 1))
      have r4 := (hF _ (κ a').2 _ _ _ (l1 a') (l2 a') (l3 a') (l4 a') (l5 a') (Pi.single c' 1))
      have r5 := polar4 hm1 (hKel _ (κ a).2) (hKel _ (κ a').2) hP (Pi.single c' 1) r3.2.1 r3.2.2.2 r4.2.2.2
      simp only [Bl_single, sum_two] at r1
      rw [Qf_add] at r1
      have t1 : ∀ a, ∑ j, (g (κ a)).2 j * (Pi.single c' 1 : (Fin m ⊕ Fin m) → ZMod 2) j = b a c' := by intro a; simp [b, Pi.single_apply]
      have r3' : Qf Sum.inl Sum.inr (e c' a) = b a c' + psiF (fun k l => (H a k l : ZMod 2)) (e c' a) := by rw [← t1]; exact r3.1
      have r4' : Qf Sum.inl Sum.inr (e c' a') = b a' c' + psiF (fun k l => (H a' k l : ZMod 2)) (e c' a') := by rw [← t1]; exact r4.1
      have r5' : Pf Sum.inl Sum.inr (e c' a) (e c' a') = 0 := r5
      have r1' : Qf Sum.inl Sum.inr (e c' a) + Qf Sum.inl Sum.inr (e c' a') + Pf Sum.inl Sum.inr (e c' a) (e c' a') = b a c' + b a' c' +
         (psiF (fun k l => (H a k l : ZMod 2)) (e c' a) + psiF (fun k l => (H a k l : ZMod 2)) (e c' a') + (psiF (fun k l => (H a' k l : ZMod 2)) (e c' a) + psiF (fun k l => (H a' k l : ZMod 2)) (e c' a'))) := r1
      rw [r3', r4', r5'] at r1'
      apply CharTwo.add_eq_zero.1
      linear_combination -r1'
    · intro v φ
      rw [Qh_eq, hφ, z2sq]
      have : ∑ a, φ a * ∑ c, ∑ a', v c * φ a' * psiF (fun k l => (H a k l : ZMod 2)) (e c a') = ∑ a, φ a * Bl (fun c a' => psiF (fun k l => (H a k l : ZMod 2)) (e c a')) v φ := rfl
      rw [this]
      linear_combination two_z (Bl (fun c a => b a c) v φ) + two_z (∑ a, φ a * Bl (fun c a' => psiF (fun k l => (H a k l : ZMod 2)) (e c a')) v φ)
  · obtain ⟨δ, hδ, hδ0⟩ := Submodule.exists_le_ker_of_notMem hJ
    have hδ1 : δ Jm = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hδ
    let ℓ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun A => ∑ k : Fin m, A (.inl k) (.inr k)
        map_add' := fun A B => by simp [Finset.sum_add_distrib]
        map_smul' := fun a B => by simp [Finset.mul_sum] }
    let S := S0 ⊔ Submodule.span (ZMod 2) {Jm}
    have hSd : Module.finrank (ZMod 2) S ≤ k := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank S0 (Submodule.span (ZMod 2) {Jm})
      have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {Jm}) ≤ 1 := by
        show Set.finrank (ZMod 2) {Jm} ≤ 1
        simpa using finrank_span_finset_le_card (R := ZMod 2) ({Jm} : Finset (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)))
      exact h1.trans (by omega)
    have hJS : Jm ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hS : ∀ c a, Matrix.of (e c a) ∈ S := by
      intro c a
      rw [hsplit c a]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (hmem c a)) (Submodule.smul_mem _ _ hJS)
    refine ABS1 (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) e b hb s1 s2 h0 S hS hSd (fun i l => (δ + ℓ) (Matrix.single i l 1)) ?_ ?_ Jm hJS hJ1
    · intro c a
      have h1 : ∑ i, ∑ l, (δ + ℓ) (Matrix.single i l 1) * e c a i l = (δ + ℓ) (Matrix.of (e c a)) := by
        conv_rhs => rw [Matrix.matrix_eq_sum_single (Matrix.of (e c a))]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        have : Matrix.single i l (Matrix.of (e c a) i l) = (e c a i l) • Matrix.single i l (1 : ZMod 2) := by simp
        rw [this, map_smul, smul_eq_mul, mul_comm]
      rw [h1, LinearMap.add_apply]
      have h2 : δ (Matrix.of (e c a)) = - (∑ k : Fin m, e c a (.inl k) (.inr k) + b a c) := by
        rw [hsplit c a (∑ k : Fin m, e c a (.inl k) (.inr k) + b a c), map_sub, map_smul, hδ1, hδ0 (hmem c a)]; simp
      have h3 : ℓ (Matrix.of (e c a)) = ∑ k : Fin m, e c a (.inl k) (.inr k) := rfl
      rw [h2, h3]
      linear_combination -(two_z (b a c))
    · intro a a' i l
      have h1 : ∀ a a', ∑ c, b a (Sum.swap c) * e c a' i l = ∑ i', (κ a : Fin N → ZMod 2) i' * (κ a' : Fin N → ZMod 2) i' * (y i' (Sum.swap i) * y i' (Sum.swap l))
          + (b a' i * b a l + b a' l * b a i + (∑ c, b a (Sum.swap c) * b a' c) * (if l = Sum.swap i then 1 else 0)) := by
        intro a a'
        have ha := hKel _ (κ a).2
        have ha' := hKel _ (κ a').2
        simp only [he, mul_add, Finset.sum_add_distrib]
        congr 1
        · have h2 : ∀ i', ∑ c, b a (Sum.swap c) * ((κ a' : Fin N → ZMod 2) i' * (y i' (Sum.swap c) * (y i' (Sum.swap i) * y i' (Sum.swap l)))) =
              (κ a : Fin N → ZMod 2) i' * (κ a' : Fin N → ZMod 2) i' * (y i' (Sum.swap i) * y i' (Sum.swap l)) - (g (κ a)).1 * ((κ a' : Fin N → ZMod 2) i' * (y i' (Sum.swap i) * y i' (Sum.swap l))) := by
            intro i'
            have h3 : ∑ c, b a (Sum.swap c) * y i' (Sum.swap c) = (κ a : Fin N → ZMod 2) i' - (g (κ a)).1 := by
              rw [sum_swap (fun c => b a c * y i' c), ha.aff i']; simp [b]
            have h5 : ∑ c, b a (Sum.swap c) * ((κ a' : Fin N → ZMod 2) i' * (y i' (Sum.swap c) * (y i' (Sum.swap i) * y i' (Sum.swap l)))) =
               (∑ c, b a (Sum.swap c) * y i' (Sum.swap c)) * ((κ a' : Fin N → ZMod 2) i' * (y i' (Sum.swap i) * y i' (Sum.swap l))) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
            rw [h5, h3]; ring
          simp only [Finset.mul_sum] at h2 ⊢
          rw [Finset.sum_comm, Finset.sum_congr rfl fun i' _ => h2 i', Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h6 := ha'.s2 (Sum.swap i) (Sum.swap l)
          simp only [Tm] at h6
          rw [h6]; simp
        · congr 1
          · congr 1
            · rw [Finset.sum_eq_single (Sum.swap l)]
              · simp; ring
              · intro c _ hc; simp [Ne.symm hc]
              · simp
            · rw [Finset.sum_eq_single (Sum.swap i)]
              · simp; ring
              · intro c _ hc; simp [Ne.symm hc]
              · simp
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [h1, h1]
      congr 1
      · exact Finset.sum_congr rfl fun i' _ => by ring
      · have h4 : ∑ c, b a (Sum.swap c) * b a' c = ∑ c, b a' (Sum.swap c) * b a c := by
          rw [← sum_swap (fun c => b a (Sum.swap c) * b a' c)]
          simp only [Sum.swap_swap]
          exact Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [h4]; ring

end Prove2MeErdos503.Proof_two_distance_bound

open Prove2MeErdos503.Proof_two_distance_bound

theorem Prove2MeErdos503.two_distance_bound
    (s a b : ℕ) (hs : 1 ≤ s) (ha : 0 < a) (hab : a < b) (hmod : a * b % 4 = 2)
    (P : Finset (EuclideanSpace ℝ (Fin (8 * s + 2))))
    (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      dist x y ^ 2 = 2 * (a : ℝ) ∨ dist x y ^ 2 = 2 * (b : ℝ)) :
    P.card ≤ (8 * s + 2) * (8 * s + 3) / 2 + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ : ∃ N, N = (8 * s + 2) * (8 * s + 3) / 2 + 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq (show N ≤ P.card by omega)
  let en := (Finset.equivFinOfCardEq hQ).symm
  obtain ⟨m, e, x, G', σ, lam, hme, hG, hlam, hσ, rel, gen⟩ := hub (d := 8 * s + 2) (N := N) (by omega) hmod (fun i => (en i : EuclideanSpace ℝ (Fin (8 * s + 2)))) (by
    intro i j hij
    exact hP _ (hQP (en i).2) _ (hQP (en j).2) (fun h => hij (en.injective (Subtype.ext h))))
  obtain ⟨hm, he⟩ := stageA hs hN hme x G' σ lam hG hlam rel gen
  subst he
  have h6 : N = 32 * (s * s) + 20 * s + 5 := by
    rw [hN, show (8 * s + 2) * (8 * s + 3) = 2 * (32 * (s * s) + 20 * s + 3) by ring]
    omega
  have hcd := card_Pr m
  have hmm : m * m = 16 * (s * s) + 8 * s + 1 := by rw [hm]; ring
  have eps0 : ∀ i j, epsG (fun k l => G' (.inl k) (.inl l)) (fun i k => x i (.inl k)) i j = epsG G' x i j := by
    intro i j; simp [epsG, Fintype.sum_sum_type]
  have q0 : ∀ i, qG .inl .inr (fun k l => G' (.inl k) (.inl l)) (fun i k => x i (.inl k)) i = qG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i := by
    intro i; simp only [qG, eps0]
  have g0 : ∀ i j, gG .inl .inr (fun k l => G' (.inl k) (.inl l)) (fun i k => x i (.inl k)) i j = gG (fun k => .inl (.inl k)) (fun k => .inl (.inr k)) G' x i j := by
    intro i j; simp only [gG, eps0, sJ]
  refine fin2 (N := N) (m := m) (by omega) (by omega) (by omega) (fun k l => G' (.inl k) (.inl l)) (fun k l => hG _ _) (fun i k => x i (.inl k)) σ lam hlam hσ ?_ ?_
  · intro i j
    rw [q0, q0, g0]; exact rel i j
  · intro a0 a
    obtain ⟨D, hD, e, h1, h2⟩ := gen a0 (Sum.elim a (fun _ => 0))
    exact ⟨D, hD, e, h1, fun k => h2 (.inl k)⟩

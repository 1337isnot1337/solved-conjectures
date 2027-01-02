import Conjectures.MetschPlaneBlockers.Points
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Section 7 of the note: the consequence for `PG(6,q)`

A family of lines of `PG(6,q)` blocking all planes meets every hyperplane in a
family blocking the planes of that hyperplane, a copy of `PG(5,q)`.  Double
counting over the hyperplanes gives `f(6,q) (q⁵ - 1) ≥ f(5,q) (q⁷ - 1)` (the
recursion the note cites as Theorem 1.7 of its source); it is proved here.
-/

namespace MetschPlaneBlockers

open Module

section Hyperplanes

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [FiniteDimensional K V]

noncomputable scoped instance instFintypeDual : Fintype (Module.Dual K V) :=
  haveI : Finite (Module.Dual K V) := Module.finite_of_finite K
  Fintype.ofFinite _

open Classical in
/-- The number of hyperplanes containing a subspace `W`:
`|{H ⊇ W}| · (q - 1) = q^(n - dim W) - 1`. -/
theorem card_hyperplanes_mul (W : Submodule K V) :
    (Finset.univ.filter fun H : Submodule K V =>
        finrank K H + 1 = finrank K V ∧ W ≤ H).card * (Fintype.card K - 1) =
      Fintype.card K ^ (finrank K V - finrank K W) - 1 := by
  classical
  have hW := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hdual : finrank K (Module.Dual K V) = finrank K V := Subspace.dual_finrank_eq
  -- points of the annihilator
  have h1 := card_ptSet_mul (K := K) (V := Module.Dual K V) W.dualAnnihilator
  rw [show finrank K W.dualAnnihilator = finrank K V - finrank K W by omega] at h1
  rw [← h1]
  congr 1
  -- hyperplanes ↔ one-dimensional subspaces of the annihilator ↔ its points
  have himg1 : (ptSet W.dualAnnihilator).image (fun x => x.submodule) =
      Finset.univ.filter fun Φ : Submodule K (Module.Dual K V) =>
        finrank K Φ = 1 ∧ Φ ≤ W.dualAnnihilator := by
    ext Φ
    simp only [Finset.mem_image, mem_ptSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.finrank_submodule, hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Projectivization.mk'' Φ h1, by rwa [Projectivization.submodule_mk''],
        Projectivization.submodule_mk'' Φ h1⟩
  have himg2 : (Finset.univ.filter fun H : Submodule K V =>
        finrank K H + 1 = finrank K V ∧ W ≤ H).image (fun H => H.dualAnnihilator) =
      Finset.univ.filter fun Φ : Submodule K (Module.Dual K V) =>
        finrank K Φ = 1 ∧ Φ ≤ W.dualAnnihilator := by
    ext Φ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨H, ⟨hH, hWH⟩, rfl⟩
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq H
      exact ⟨by omega, Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hWH⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Φ.dualCoannihilator, ⟨?_, ?_⟩, Subspace.dualCoannihilator_dualAnnihilator_eq⟩
      · have := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
        omega
      · rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
          Subspace.dualCoannihilator_dualAnnihilator_eq]
        exact h2
  rw [← Finset.card_image_of_injective _ (Projectivization.submodule_injective), himg1, ← himg2,
    Finset.card_image_of_injective _ (fun H H' h => Subspace.dualAnnihilator_inj.mp h)]

end Hyperplanes

section Restriction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

open Classical in
/-- Restricting a blocking family of lines to a subspace `H`. -/
theorem restrict_blocking [FiniteDimensional K V] (S : Finset (Submodule K V))
    (hS : IsLineFamily S) (hB : BlocksPlanes S) (H : Submodule K V) :
    IsLineFamily ((S.filter (· ≤ H)).image (Submodule.comap H.subtype)) ∧
      BlocksPlanes ((S.filter (· ≤ H)).image (Submodule.comap H.subtype)) ∧
      ((S.filter (· ≤ H)).image (Submodule.comap H.subtype)).card ≤ (S.filter (· ≤ H)).card := by
  classical
  refine ⟨?_, ?_, Finset.card_image_le⟩
  · intro ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hℓ
    obtain ⟨hmS, hmH⟩ := Finset.mem_filter.mp hm
    rw [← hS m hmS]
    exact (Submodule.comapSubtypeEquivOfLe hmH).finrank_eq
  · intro π' hπ'
    have hπ : finrank K (π'.map H.subtype) = 3 := by
      rw [← hπ']
      exact (Submodule.equivMapOfInjective _ H.injective_subtype π').finrank_eq.symm
    obtain ⟨m, hmS, hmπ⟩ := hB _ hπ
    have hmH : m ≤ H := hmπ.trans (Submodule.map_subtype_le H π')
    refine ⟨m.comap H.subtype, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hmS, hmH⟩), ?_⟩
    intro x hx
    have : (x : V) ∈ π'.map H.subtype := hmπ hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp this
    have : y = x := Subtype.ext hyx
    exact this ▸ hy

end Restriction

/-- **Section 7 (conditional on Metsch's conjecture for `K`).** Every family of
lines of `PG(6,q) = ℙ(K⁷)` blocking all planes satisfies
`|S| (q⁵ - 1) ≥ F(q) (q⁷ - 1)`. -/
theorem pg6_bound_of_conjecture (K : Type*) [Field K] [Fintype K] (h : MetschConjecture K)
    (S : Finset (Submodule K (Fin 7 → K))) (hS : IsLineFamily S) (hB : BlocksPlanes S) :
    metschF (Fintype.card K) * (Fintype.card K ^ 7 - 1) ≤
      S.card * (Fintype.card K ^ 5 - 1) := by
  classical
  set q := Fintype.card K with hq
  have h7 : finrank K (Fin 7 → K) = 7 := Module.finrank_fin_fun K
  set hyps := Finset.univ.filter fun H : Submodule K (Fin 7 → K) => finrank K H + 1 = 7
    with hhyps
  -- every hyperplane contains at least `F(q)` members
  have hlow : ∀ H ∈ hyps, metschF q ≤ (S.filter (· ≤ H)).card := by
    intro H hH
    have hH6 : finrank K H = finrank K (Fin 6 → K) := by
      have := (Finset.mem_filter.mp hH).2
      rw [Module.finrank_fin_fun]; omega
    obtain ⟨h1, h2, h3⟩ := restrict_blocking S hS hB H
    obtain ⟨h1', h2', h3'⟩ := transfer (LinearEquiv.ofFinrankEq _ _ hH6) _ h1 h2
    have := h _ h1' h2'
    rw [hq]; omega
  -- double counting
  have hdc : ∑ H ∈ hyps, (S.filter (· ≤ H)).card =
      ∑ m ∈ S, (hyps.filter fun H => m ≤ H).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlines : ∀ m ∈ S, (hyps.filter fun H => m ≤ H).card * (q - 1) = q ^ 5 - 1 := by
    intro m hm
    have := card_hyperplanes_mul (K := K) m
    have e : hyps.filter (fun H => m ≤ H) = Finset.univ.filter fun H : Submodule K (Fin 7 → K) =>
        finrank K H + 1 = finrank K (Fin 7 → K) ∧ m ≤ H := by
      ext H; simp [hhyps, h7]
    rw [e, this, h7, hS m hm]
  have hall : hyps.card * (q - 1) = q ^ 7 - 1 := by
    have := card_hyperplanes_mul (K := K) (⊥ : Submodule K (Fin 7 → K))
    have e : hyps = Finset.univ.filter fun H : Submodule K (Fin 7 → K) =>
        finrank K H + 1 = finrank K (Fin 7 → K) ∧ ⊥ ≤ H := by
      ext H; simp [hhyps, h7]
    rw [e, this, h7, finrank_bot]
  have hsum1 : hyps.card * metschF q ≤ ∑ H ∈ hyps, (S.filter (· ≤ H)).card := by
    rw [mul_comm]
    have := Finset.card_nsmul_le_sum hyps (fun H => (S.filter (· ≤ H)).card) (metschF q) hlow
    simpa [mul_comm] using this
  have hsum2 : (∑ m ∈ S, (hyps.filter fun H => m ≤ H).card) * (q - 1) = S.card * (q ^ 5 - 1) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl hlines, Finset.sum_const, smul_eq_mul]
  calc metschF q * (q ^ 7 - 1) = hyps.card * metschF q * (q - 1) := by
        rw [← hall]; ring
    _ ≤ (∑ H ∈ hyps, (S.filter (· ≤ H)).card) * (q - 1) := Nat.mul_le_mul_right _ hsum1
    _ = S.card * (q ^ 5 - 1) := by rw [hdc, hsum2]

/-- Section 7 for `q = 2` and `q = 3`, conditional on Metsch's conjecture for the
field in question: a family of lines of `PG(6,q)` blocking all planes has at
least `500` members for `q = 2` and at least `8726` for `q = 3`. -/
theorem pg6_values_of_conjecture (K : Type*) [Field K] [Fintype K] (h : MetschConjecture K)
    (S : Finset (Submodule K (Fin 7 → K))) (hS : IsLineFamily S) (hB : BlocksPlanes S) :
    (Fintype.card K = 2 → 500 ≤ S.card) ∧ (Fintype.card K = 3 → 8726 ≤ S.card) := by
  have := pg6_bound_of_conjecture K h S hS hB
  refine ⟨fun h2 => ?_, fun h3 => ?_⟩
  · rw [h2] at this; simp only [metschF] at this; omega
  · rw [h3] at this; simp only [metschF] at this; omega

end MetschPlaneBlockers

import Conjectures.UnitriangularCliques.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Chains of a nilpotent map

Independence of the vectors `v, T v, T² v, …`, and the coordinates that they give together with
one further vector. This replaces the choice of a Jordan basis.
-/

namespace UnitriangularCliques

open Finset

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The nonzero vectors in a chain of a nilpotent map are linearly independent. -/
theorem chain_coeff_eq_zero (T : Module.End F V) (v : V) {k : ℕ} (hv : (T ^ (k - 1)) v ≠ 0)
    (hv0 : (T ^ k) v = 0) (c : ℕ → F) (hc : ∑ j ∈ range k, c j • (T ^ j) v = 0) :
    ∀ j < k, c j = 0 := by
  have hz : ∀ r, k ≤ r → (T ^ r) v = 0 := by
    intro r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [pow_add, Module.End.mul_apply, hv0, map_zero]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h := congrArg (T ^ (k - 1 - j)) hc
    rw [map_sum, map_zero, sum_eq_single_of_mem j (mem_range.2 hj)] at h
    · rw [map_smul, ← Module.End.mul_apply, ← pow_add, show k - 1 - j + j = k - 1 by omega] at h
      exact (smul_eq_zero.1 h).resolve_right hv
    · intro i hi hij
      rw [mem_range] at hi
      rcases lt_or_gt_of_ne hij with h1 | h1
      · rw [ih i h1 hi, zero_smul, map_zero]
      · rw [map_smul, ← Module.End.mul_apply, ← pow_add, hz _ (by omega), smul_zero]

/-- A chain of length `dim V - 1` together with one vector outside its span gives coordinates. -/
theorem chain_exists_coeff [FiniteDimensional F V] (T : Module.End F V) (v b : V) {k : ℕ}
    (hdim : Module.finrank F V = k + 1) (hv : (T ^ (k - 1)) v ≠ 0) (hv0 : (T ^ k) v = 0)
    (hb : ∀ c : ℕ → F, b ≠ ∑ j ∈ range k, c j • (T ^ j) v) (x : V) :
    ∃ (c : ℕ → F) (β : F), x = ∑ j ∈ range k, c j • (T ^ j) v + β • b := by
  have hsum : ∀ g : Fin k → F, ∑ j, g j • (T ^ (j : ℕ)) v =
      ∑ j ∈ range k, (fun j => if h : j < k then g ⟨j, h⟩ else 0) j • (T ^ j) v := by
    intro g
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (fun j => if h : j < k then g ⟨j, h⟩ else 0) j • (T ^ j) v) k]
    exact sum_congr rfl fun j _ => by simp
  have hli : LinearIndependent F (fun j : Fin k => (T ^ (j : ℕ)) v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    rw [hsum g] at hg
    simpa using chain_coeff_eq_zero T v hv hv0 _ hg j j.2
  have hli' : LinearIndependent F (Fin.cons b (fun j : Fin k => (T ^ (j : ℕ)) v) :
      Fin (k + 1) → V) := by
    refine linearIndependent_finCons.2 ⟨hli, fun h => ?_⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 h
    exact hb _ (hg.symm.trans (hsum g))
  have hs := hli'.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
    (hs ▸ Submodule.mem_top : x ∈ Submodule.span F (Set.range _))
  refine ⟨fun j => if h : j < k then g (Fin.succ ⟨j, h⟩) else 0, g 0, ?_⟩
  rw [← hg, Fin.sum_univ_succ, Fin.cons_zero, add_comm]
  congr 1
  simp only [Fin.cons_succ]
  exact hsum fun j => g j.succ

/-! ### Matrix versions -/

section Matrix

open Matrix

variable {n : ℕ}

/-- The combination `∑ c_j X^(j+1)` of positive powers. -/
def powSum {R : Type*} [Ring R] [Module F R] {r : ℕ} (X : R) (c : Fin r → F) : R :=
  ∑ j, c j • X ^ (j.1 + 1)

theorem mulVec_chain_coeff_eq_zero (X : Matrix (Fin n) (Fin n) F) (v : Fin n → F) {k : ℕ}
    (hv : X ^ (k - 1) *ᵥ v ≠ 0) (hv0 : X ^ k *ᵥ v = 0) (c : ℕ → F)
    (hc : ∑ j ∈ range k, c j • (X ^ j *ᵥ v) = 0) : ∀ j < k, c j = 0 := by
  have h : ∀ j, (toLin' X ^ j) v = X ^ j *ᵥ v := by
    intro j; rw [← toLin'_pow, toLin'_apply]
  refine chain_coeff_eq_zero (toLin' X) v ?_ ?_ c ?_
  · rwa [h]
  · rwa [h]
  · simpa only [h] using hc

theorem mulVec_chain_exists_coeff (X : Matrix (Fin n) (Fin n) F) (v b : Fin n → F) {k : ℕ}
    (hn : n = k + 1) (hv : X ^ (k - 1) *ᵥ v ≠ 0) (hv0 : X ^ k *ᵥ v = 0)
    (hb : ∀ c : ℕ → F, b ≠ ∑ j ∈ range k, c j • (X ^ j *ᵥ v)) (x : Fin n → F) :
    ∃ (c : ℕ → F) (β : F), x = ∑ j ∈ range k, c j • (X ^ j *ᵥ v) + β • b := by
  have h : ∀ j, (toLin' X ^ j) v = X ^ j *ᵥ v := by
    intro j; rw [← toLin'_pow, toLin'_apply]
  have := chain_exists_coeff (toLin' X) v b (k := k) (by simp [hn]) (by rwa [h]) (by rwa [h])
    (by simpa only [h] using hb) x
  simpa only [h] using this

theorem powSum_mulVec {r : ℕ} (X : Matrix (Fin n) (Fin n) F) (c : Fin r → F) (v : Fin n → F) :
    powSum X c *ᵥ v = ∑ j, c j • (X ^ (j.1 + 1) *ᵥ v) := by
  simp [powSum, Matrix.sum_mulVec, Matrix.smul_mulVec]

theorem powSum_commute {R : Type*} [Ring R] [Algebra F R] {r : ℕ} {X Y : R} (h : Commute X Y)
    (c : Fin r → F) : Commute (powSum X c) Y :=
  Commute.sum_left _ _ _ fun _ _ => (h.pow_left _).smul_left _

theorem StrictUpper.powSum {r : ℕ} {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X)
    (c : Fin r → F) : StrictUpper (powSum X c) :=
  StrictUpper.sum _ _ fun _ _ => (hX.pow (Nat.succ_ne_zero _)).smul _

end Matrix

end UnitriangularCliques

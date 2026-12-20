import Conjectures.CliqueFreePackingSharpMultiplier
import Conjectures.CliqueFreePackingSharpReads
import Conjectures.CliqueFreePackingSharpMoments

/-! Apply one independent update coordinate to each member of the
chosen family. Each multiplier tests the original neighboring weights
before any of the deletions have occurred. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) (N : I → Finset I) (x : I → ℝ)
    (F : Finset (Finset I))

def own (i : I) (A : Finset I) (s : S) := if i ∈ A then D.value s else 1

def Z (F : Finset (Finset I)) (i : I) (σ : ↥F → S) :=
  ∏ a : ↥F, D.own i a.val (σ a)

def markAt (i : I) (σ : ↥F → S) :=
  ∑ a : ↥F, if i ∈ a.val then D.mark (σ a) else 0

def M (i : I) (σ : ↥F → S) :=
  D.Z F i σ * ∏ a : ↥F, gate R (load N x i a.val) (D.value (σ a))

def payment (i : I) :=
  β * ∑ a : ↥F, load N x i a.val * D.psi (load N x i a.val)

variable {N x F} {i j : I}

theorem Z_mem (h : Groups N x p g F) (a : ↥F) (ha : i ∈ a.val) (σ : ↥F → S) :
    D.Z F i σ = D.value (σ a) := by
  rw [Z,prod_eq_single a]
  · exact ite_eq_left ha
  · intro b _ hn
    exact ite_eq_right fun hb => hn (Subtype.ext (h.unique b.property a.property hb ha))
  simp

theorem Z_out (hi : i ∉ covered F) (σ : ↥F → S) : D.Z F i σ = 1 :=
  prod_eq_one fun a _ => ite_eq_right fun ha => hi (subset_covered a.property ha)

theorem mark_mem (h : Groups N x p g F) (a : ↥F) (ha : i ∈ a.val) (σ : ↥F → S) :
    D.markAt F i σ = D.mark (σ a) := by
  rw [markAt,sum_eq_single a]
  · exact ite_eq_left ha
  · intro b _ hn
    exact ite_eq_right fun hb => hn (Subtype.ext (h.unique b.property a.property hb ha))
  simp

theorem mark_out (hi : i ∉ covered F) (σ : ↥F → S) : D.markAt F i σ = 0 :=
  sum_eq_zero fun a _ => ite_eq_right fun ha => hi (subset_covered a.property ha)

theorem mark_cases (h : Groups N x p g F) (i : I) (σ : ↥F → S) :
    D.markAt F i σ = 0 ∨ D.markAt F i σ = 1 := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    rw [D.mark_mem h ⟨A,ha⟩ hj]
    exact D.marks _
  exact Or.inl (D.mark_out hi σ)

theorem unchanged (h : Groups N x p g F) (i : I) (σ : ↥F → S)
    (hs : D.markAt F i σ = 0) : D.Z F i σ = 1 := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    rw [D.mark_mem h ⟨A,ha⟩ hj] at hs
    rw [D.Z_mem h ⟨A,ha⟩ hj]
    exact D.steady _ hs
  exact D.Z_out hi σ

theorem Z_bounds (h : Groups N x p g F) (hu : 1 ≤ U) (i : I) (σ : ↥F → S) :
    0 ≤ D.Z F i σ ∧ D.Z F i σ ≤ U := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    rw [D.Z_mem h ⟨A,ha⟩ hj]
    exact D.bounds _
  rw [D.Z_out hi]
  exact ⟨zero_le_one,hu⟩

theorem factor (N : I → Finset I) (x : I → ℝ) (i : I) (σ : ↥F → S) :
    D.M N x F i σ = if ∀ a : ↥F, load N x i a.val * D.value (σ a) ≤ R
      then D.Z F i σ else 0 := by
  unfold M
  split
  next h => simp [gate,h]
  next h =>
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [prod_eq_zero (mem_univ a) (show gate R (load N x i a.val) (D.value (σ a)) = 0
      from ite_eq_right (not_le.mpr ha)),mul_zero]

theorem M_bounds (h : Groups N x p g F) (hu : 1 ≤ U) (i : I) (σ : ↥F → S) :
    0 ≤ D.M N x F i σ ∧ D.M N x F i σ ≤ D.Z F i σ := by
  have hz := (D.Z_bounds h hu i σ).1
  rw [D.factor]
  split <;> simp [hz]

theorem member (i : I) (σ τ : ↥F → S)
    (hs : ∀ a ∈ memberOf F i, σ a = τ a) : D.Z F i σ = D.Z F i τ := by
  refine prod_congr rfl fun a _ => ?_
  by_cases h : i ∈ a.val
  · rw [hs a (mem_memberOf.mpr h)]
  simp [own,h]

theorem reads (hx : ∀ i, 0 ≤ x i) (hu : 0 < U) (i : I) (σ τ : ↥F → S)
    (hs : ∀ a ∈ affectedBy N x U R F i, σ a = τ a) :
    D.M N x F i σ = D.M N x F i τ ∧ D.markAt F i σ = D.markAt F i τ := by
  have hm (a : ↥F) (ha : i ∈ a.val) := hs a (mem_affectedBy.mpr (Or.inl ha))
  constructor
  · rw [M,M,D.member i σ τ (fun a ha => hm a (mem_memberOf.mp ha))]
    congr 1
    refine prod_congr rfl fun a _ => ?_
    by_cases ha : R/U ≤ load N x i a.val
    · rw [hs a (mem_affectedBy.mpr (Or.inr ha))]
    have h (z : S) : load N x i a.val * D.value z ≤ R :=
      (mul_le_mul_of_nonneg_left (D.bounds z).2 (load_nonneg hx _ _)).trans
        ((lt_div_iff₀ hu).mp (lt_of_not_ge ha)).le
    simp [gate,h]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : i ∈ a.val
  · rw [hm a ha]
  simp [ha]

end
end CliqueFreePacking.Sharp.Multiplier

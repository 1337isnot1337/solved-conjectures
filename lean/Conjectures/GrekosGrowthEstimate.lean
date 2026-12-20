import Conjectures.GrekosGrowthLower
import Conjectures.GrekosGrowthReal
import Conjectures.GrekosGrowthInfinite

/-! Prescribed deletion orders and the asymptotic value of S(h).
The index set starts at zero. One basis and one sequence of marks
work for all subsets of indices at once. -/

namespace GrekosOrderGrowth
open Pointwise Filter
open scoped Topology
noncomputable section

theorem prescribed_order {h : ℕ} (hh : 3 ≤ h) (k : ℕ → ℕ)
    (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) :
    ∃ A : Set ℤ, ∃ b : ℕ → ℤ,
      A ⊆ Set.Ici (0:ℤ) ∧ 0 ∈ A ∧ StrictMono b ∧ (∀ i, 0 < b i ∧ b i ∈ A) ∧
      ∀ J : Set ℕ,
        let l := sSup (insert h (k '' J))
        order (A \ b '' J) = (l : ℕ∞) ∧ l • (A \ b '' J) = Set.Ici (0:ℤ) := by
  obtain ⟨A,b,p⟩ := prescribed_nat hh k hk
  obtain ⟨nn,z,mono,mem⟩ := p.marked
  exact ⟨integers A,fun i => b i,nn,z,mono,mem,p.all_orders hh hk⟩

theorem lower_construction (h : ℕ) (hh : 3 ≤ h) : LowerConstruction h := by
  obtain ⟨_,_,p⟩ := prescribed_nat hh (fun _ => 2*h-2) (fun _ => ⟨by omega,le_rfl⟩)
  exact p.lower hh (fun _ => rfl)

theorem S_bounds (h : ℕ) (hh : 3 ≤ h) :
    ((2*h-2 : ℕ) : ℕ∞) ≤ S h ∧ S h ≤ ((2*h-1 : ℕ) : ℕ∞) :=
  bounds_of_construction h hh (lower_construction h hh)

theorem S_attained (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℤ, BddBelow A ∧ order A ≤ h ∧ typicalOrder A = S h := by
  obtain ⟨lo,hi⟩ := S_bounds h hh
  have ne := (hi.trans_lt (ENat.natCast_lt_top _)).ne
  have ht := ENat.toNat_le_toNat lo ne
  rw [ENat.toNat_natCast] at ht
  by_contra! bad
  have contra : S h ≤ (((S h).toNat - 1 : ℕ) : ℕ∞) := by
    refine iSup_le fun A => iSup_le fun hb => iSup_le fun ha => ?_
    have hl : typicalOrder A < S h := lt_of_le_of_ne
      (le_iSup_of_le A (le_iSup_of_le hb (le_iSup_of_le ha le_rfl))) (bad A hb ha)
    have nt := (hl.trans_le le_top).ne
    rw [← ENat.natCast_toNat nt,← ENat.natCast_toNat ne] at hl
    have hu : (typicalOrder A).toNat < (S h).toNat := by exact_mod_cast hl
    rw [← ENat.natCast_toNat nt]
    exact_mod_cast (show (typicalOrder A).toNat ≤ (S h).toNat-1 by omega)
  have := ENat.toNat_le_of_le_natCast contra
  omega

theorem S_limit : Tendsto (fun h : ℕ => ((S h).toNat : ℝ)/h) atTop (𝓝 2) :=
  ratio_of_bounds S_bounds

end
end GrekosOrderGrowth

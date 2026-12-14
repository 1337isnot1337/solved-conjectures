import Conjectures.NonpowerWordPartsBlocks

/-! Count a part of size a with weight min(1,a/e). A merger saves one
unit apart from the shortfalls at its two inputs. A split costs at most one. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def cutoffSize (k : ℕ) : ℝ := (1 / (k + 1 : ℝ)) ^ 2

def countWeight (k : ℕ) (a : ℝ) := min 1 (a / cutoffSize k)

def shortfall (k : ℕ) (a : ℝ) := 1 - countWeight k a

def truncatedCount (k : ℕ) (s : Parts) := (s.map (countWeight k)).sum

def countError (k : ℕ) (s : Parts) := hit s (shortfall k)

variable {s : Parts} {a b : ℝ}

theorem cutoffSize_pos (k : ℕ) : 0 < cutoffSize k := by unfold cutoffSize; positivity

theorem countWeight_range (k : ℕ) (ha : 0 ≤ a) : countWeight k a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg ha (cutoffSize_pos k).le),min_le_left _ _⟩

theorem countWeight_mono (k : ℕ) (h : a ≤ b) : countWeight k a ≤ countWeight k b :=
  min_le_min le_rfl (div_le_div_of_nonneg_right h (cutoffSize_pos k).le)

theorem shortfall_nonneg (k : ℕ) (a : ℝ) : 0 ≤ shortfall k a :=
  sub_nonneg.mpr (min_le_left _ _)

theorem weighted_shortfall (k : ℕ) (ha : 0 ≤ a) : a * shortfall k a ≤ cutoffSize k := by
  rcases le_total a (cutoffSize k) with h|h
  · exact (mul_le_of_le_one_right ha (sub_le_self _ (countWeight_range k ha).1)).trans h
  rw [shortfall,countWeight,min_eq_left ((one_le_div (cutoffSize_pos k)).mpr h),sub_self,mul_zero]
  exact (cutoffSize_pos k).le

theorem countError_nonneg (k : ℕ) (hs : NonnegativeParts s) : 0 ≤ countError k s := by
  have h := hit_mono hs (f := fun _ => 0) (g := shortfall k) fun a _ => shortfall_nonneg k a
  rwa [hit_const,mul_zero] at h

theorem truncatedCount_bounds (k : ℕ) (hs : NonnegativeParts s) :
    0 ≤ truncatedCount k s ∧ truncatedCount k s ≤ s.sum / cutoffSize k := by
  induction s using Multiset.induction_on with
  | empty => simp [truncatedCount]
  | @cons a s ih =>
    obtain ⟨hl,hu⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    rw [truncatedCount,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,add_div]
    exact ⟨add_nonneg (countWeight_range k (hs a (by simp))).1 hl,add_le_add (min_le_right _ _) hu⟩

theorem truncatedCount_cons (k : ℕ) (a : ℝ) (s : Parts) :
    truncatedCount k (a ::ₘ s) = countWeight k a + truncatedCount k s := by simp [truncatedCount]

theorem truncatedCount_erase (k : ℕ) (ha : a ∈ s) :
    truncatedCount k (s.erase a) = truncatedCount k s - countWeight k a := by
  have h := congrArg (truncatedCount k) (Multiset.cons_erase ha)
  rw [truncatedCount_cons] at h
  linarith

theorem truncatedCount_join (k : ℕ) (ha : a ∈ s) (hb : b ∈ s.erase a) :
    truncatedCount k (partsJoin s a b) ≤ truncatedCount k s - 1 + shortfall k a + shortfall k b := by
  rw [partsJoin,truncatedCount_cons,truncatedCount_erase k hb,truncatedCount_erase k ha,shortfall,shortfall]
  linarith only [show countWeight k (a+b) ≤ 1 from min_le_left _ _]

theorem truncatedCount_split (k : ℕ) (ha : a ∈ s) {z : ℝ} (hz : 0 ≤ z) :
    truncatedCount k (partsSplit s a z) ≤ truncatedCount k s + 1 := by
  rw [partsSplit,truncatedCount_cons,truncatedCount_cons,truncatedCount_erase k ha]
  linarith only [countWeight_mono k (sub_le_self a hz),show countWeight k z ≤ 1 from min_le_left _ _]


end
end FerayNonpower

import Conjectures.NonpowerWordPartsEdits

/-! A uniform cut in length units and the merger of two distinct copies.
The factor converting relative to absolute length is the mass of the part. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def partsJoin (s : Parts) (a b : ℝ) := (a+b) ::ₘ (s.erase a).erase b

def partsSplit (s : Parts) (a z : ℝ) := z ::ₘ (a-z) ::ₘ s.erase a

def cutTest (F : RankTest) (s : Parts) (a z : ℝ) :=
  F (rankInsert z (rankInsert (a-z) (orderedParts (s.erase a))))

def cutSum (F : RankTest) (s : Parts) (a : ℝ) :=
  ∫ z in (0 : ℝ)..a, cutTest F s a z

variable {s : Parts} {a b z : ℝ} {i j : ℕ}

theorem parts_profile_erase (ha : a ∈ s) (t : ℝ) :
    partsProfile (s.erase a) t = partsProfile s t - reaches t a := by
  have h := congrArg partsProfile (Multiset.cons_erase ha)
  rw [parts_profile_cons] at h
  exact (eq_sub_of_add_eq (congrFun h t))

theorem partsJoin_comm (s : Parts) (a b : ℝ) : partsJoin s a b = partsJoin s b a := by
  rw [partsJoin,partsJoin,add_comm a,Multiset.erase_comm]

theorem ordered_join (hs : NonnegativeParts s) (hi : i < s.card) (hj : j < s.card)
    (hne : i ≠ j) : orderedParts (partsJoin s (orderedParts s i) (orderedParts s j)) =
      rankMerge i j (orderedParts s) := by
  obtain ⟨hn,_,_,_,hv⟩ := ordered_data hs
  refine Eq.trans (congrArg readRanks ?_) (merge_read hv hn hne)
  funext t
  simp only [partsJoin,parts_profile_cons,parts_profile_erase (ordered_pair hs hi hj hne),
    parts_profile_erase (ordered_mem hs hi),mergeProfile]
  ring

theorem continuous_cutTest (F : RankTest) (s : Parts) (a : ℝ) : Continuous (cutTest F s a) :=
  F.continuous.comp (continuous_insert (continuous_insert continuous_const
    (continuous_const.sub continuous_id)) continuous_id)

theorem cutTest_eq (F : RankTest) (hs : NonnegativeParts s) (hz : z ≤ a) :
    cutTest F s a z = F (orderedParts (partsSplit s a z)) := by
  rw [partsSplit,ordered_cons ((hs.erase a).cons (sub_nonneg.mpr hz)),
    ordered_cons (hs.erase a),cutTest]

theorem cutSum_rank (F : RankTest) (hs : NonnegativeParts s) (hi : i < s.card) :
    cutSum F s (orderedParts s i) = orderedParts s i *
      ∫ u, F (rankSplit i (orderedParts s) u) ∂unitUniform := by
  let a := orderedParts s i
  by_cases ha : a = 0
  · change cutSum F s a = a * _
    simp [ha,cutSum]
  have he (u : ℝ) : F (rankSplit i (orderedParts s) u) = cutTest F s a (u*a) := by
    rw [cutTest,show orderedParts (s.erase a) = _ from ordered_delete hs (ordered_mem hs hi)]
    rfl
  simp only [he,unitUniform]
  rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right _ ha,zero_mul,one_mul,smul_eq_mul,
    ← mul_assoc,show orderedParts s i * a⁻¹ = 1 from mul_inv_cancel₀ ha,one_mul]
  rfl


end
end FerayNonpower

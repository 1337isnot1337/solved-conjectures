import Conjectures.NonpowerWordFiniteDensity

/-! Connect erasure of one copy to deletion at a given rank. The
positive threshold profiles handle ties without choosing a tie order. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {s t : Parts} {a b : ℝ} {x : RankSpace} {i j : ℕ}

theorem NonnegativeParts.erase (hs : NonnegativeParts s) (a : ℝ) : NonnegativeParts (s.erase a) :=
  fun b hb => hs b (Multiset.mem_of_mem_erase hb)

theorem NonnegativeParts.cons (hs : NonnegativeParts s) (ha : 0 ≤ a) : NonnegativeParts (a ::ₘ s) := by
  intro b hb
  rcases Multiset.mem_cons.mp hb with rfl|h
  · exact ha
  exact hs b h

theorem NonnegativeParts.add (hs : NonnegativeParts s) (ht : NonnegativeParts t) : NonnegativeParts (s+t) :=
  fun a ha => (Multiset.mem_add.mp ha).elim (hs a) (ht a)

theorem NonnegativeParts.mass (hs : NonnegativeParts s) : 0 ≤ s.sum :=
  Multiset.sum_nonneg hs

theorem erase_total (ha : a ∈ s) : (s.erase a).sum = s.sum - a := by
  have h := congrArg Multiset.sum (Multiset.cons_erase ha)
  rw [Multiset.sum_cons] at h
  linarith

theorem NonnegativeParts.bound (hs : NonnegativeParts s) (ha : a ∈ s) : a ≤ s.sum := by
  have h := (hs.erase a).mass
  rwa [erase_total ha,sub_nonneg] at h

theorem parts_profile_cons (a : ℝ) (s : Parts) :
    partsProfile (a ::ₘ s) = fun t => partsProfile s t + reaches t a := by
  funext t
  simp [partsProfile,add_comm]

theorem ordered_cons (hs : NonnegativeParts s) (a : ℝ) :
    orderedParts (a ::ₘ s) = rankInsert a (orderedParts s) := by
  obtain ⟨hn,_,_,_,hv⟩ := ordered_data hs
  rw [orderedParts,parts_profile_cons]
  exact (hv.insert a).read (insert_nonneg hn a)

theorem parts_view_delete (h : RankView x (partsProfile s)) (hi : x i ∈ s) :
    RankView (rankDelete i x) (partsProfile (s.erase (x i))) := by
  have he := congrArg partsProfile (Multiset.cons_erase hi)
  rw [parts_profile_cons] at he
  have he' : (fun u => partsProfile s u - reaches u (x i)) = partsProfile (s.erase (x i)) := by
    funext u
    exact sub_eq_of_eq_add (congrFun he.symm u)
  rw [← he']
  exact h.delete i

theorem ordered_delete (hs : NonnegativeParts s) (hi : orderedParts s i ∈ s) :
    orderedParts (s.erase (orderedParts s i)) = rankDelete i (orderedParts s) :=
  (parts_view_delete (ordered_data hs).2.2.2.2 hi).read (fun _ => (ordered_data hs).1 _)

theorem ordered_mem (hs : NonnegativeParts s) (hi : i < s.card) : orderedParts s i ∈ s :=
  (congrArg (fun t : Parts => orderedParts s i ∈ t) (ordered_data hs).2.2.2.1).mpr
    (Multiset.mem_map.mpr ⟨i,mem_range.mpr hi,rfl⟩)

theorem prefix_erase (x : RankSpace) {n i : ℕ} (hi : i < n) :
    (prefixParts x n).erase (x i) = ((range n).erase i).val.map x := by
  have he : x i ::ₘ ((range n).erase i).val.map x = prefixParts x n := by
    rw [← Multiset.map_cons]
    exact congrArg (Multiset.map x) (Multiset.cons_erase (show i ∈ (range n).val from mem_range.mpr hi))
  rw [← he,Multiset.erase_cons_head]

theorem ordered_pair (hs : NonnegativeParts s) (hi : i < s.card) (hj : j < s.card)
    (hne : i ≠ j) : orderedParts s j ∈ s.erase (orderedParts s i) := by
  have h := congrArg (fun t : Parts => t.erase (orderedParts s i)) (ordered_data hs).2.2.2.1
  change s.erase (orderedParts s i) = (prefixParts (orderedParts s) s.card).erase (orderedParts s i) at h
  rw [h,prefix_erase _ hi]
  exact Multiset.mem_map.mpr ⟨j,mem_erase.mpr ⟨hne.symm,mem_range.mpr hj⟩,rfl⟩


end
end FerayNonpower

import Conjectures.NonpowerWordComparisonLimit

/-! Finite mass partitions with multiplicities. The sorted sequence is
padded with zeroes and the threshold profile counts equal pieces. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

abbrev Parts := Multiset ℝ

def NonnegativeParts (s : Parts) := ∀ a ∈ s, 0 ≤ a

def prefixParts (x : RankSpace) (n : ℕ) := (range n).val.map x

def partsProfile (s : Parts) (t : ℝ) := (s.map (reaches t)).sum

def orderedParts (s : Parts) : RankSpace := readRanks (partsProfile s)

variable {s : Parts} {x : RankSpace} {n : ℕ}

theorem prefixParts_sum (x : RankSpace) (n : ℕ) : (prefixParts x n).sum = headSum n x := rfl

theorem prefixParts_map (x : RankSpace) (n : ℕ) (f : ℝ → ℝ) :
    ((prefixParts x n).map f).sum = ∑ i ∈ range n, f (x i) := by
  rw [prefixParts,Multiset.map_map]
  rfl

theorem finite_ranks (hn : ∀ i, 0 ≤ x i) (hd : Antitone x)
    (hz : ∀ i ≥ n, x i = 0) (hp : s = prefixParts x n) :
    RankView x (partsProfile s) ∧ orderedParts s = x := by
  suffices h : RankView x (partsProfile s) from ⟨h,h.read hn⟩
  intro t ht
  let I := (range n).filter fun i => t ≤ x i
  refine ⟨I.card,?_,fun k => ?_⟩
  · rw [hp,partsProfile,prefixParts_map]
    simp only [reaches,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  constructor
  · intro hk
    have hkn : k < n := by
      by_contra! h
      rw [hz k h] at hk
      exact ht.not_ge hk
    have hs : range (k+1) ⊆ I := by
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (hi'.trans_lt hkn),hk.trans (hd hi')⟩
    exact Nat.lt_of_succ_le ((card_range _).symm.le.trans (card_le_card hs))
  intro h
  by_contra! hk
  have hs : I ⊆ range k := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge fun hi' => hk.not_ge
      (((mem_filter.mp hi).2).trans (hd hi')))
  exact h.not_ge ((card_le_card hs).trans_eq (card_range _))

theorem ordered_data (hs : NonnegativeParts s) :
    (∀ i, 0 ≤ orderedParts s i) ∧ Antitone (orderedParts s) ∧
    (∀ i ≥ s.card, orderedParts s i = 0) ∧
    s = prefixParts (orderedParts s) s.card ∧ RankView (orderedParts s) (partsProfile s) := by
  let l := s.sort (· ≥ ·)
  have he : (l : Parts) = s := Multiset.sort_eq _ _
  have hl : l.length = s.card := by rw [← he,Multiset.coe_card]
  let z : RankSpace := fun i => if h : i < l.length then l[i] else 0
  have hn (i : ℕ) : 0 ≤ z i := by
    unfold z
    split
    · exact hs _ (by rw [← he]; exact List.getElem_mem _)
    exact le_rfl
  have hd : Antitone z := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    by_cases hj : j < l.length
    · rw [show z j = l[j] from dite_eq_left hj,show z i = l[i] from dite_eq_left (h.trans hj)]
      exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s (· ≥ ·)) i j _ _ h
    rw [show z j = 0 from dite_eq_right hj]
    exact hn _
  have hz (i : ℕ) (hi : s.card ≤ i) : z i = 0 := dite_eq_right (by omega)
  have hp : s = prefixParts z s.card := by
    rw [prefixParts,Finset.range_val,← Multiset.coe_range,Multiset.map_coe,← hl]
    refine he.symm.trans (congrArg (fun w : List ℝ => (w : Parts)) ?_)
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [z,hi]
  obtain ⟨hv,ho⟩ := finite_ranks hn hd hz hp
  rw [ho]
  exact ⟨hn,hd,hz,hp,hv⟩

theorem ordered_unit (hs : NonnegativeParts s) (hm : s.sum = 1) : massPartition (orderedParts s) := by
  obtain ⟨hn,hd,hz,hp,_⟩ := ordered_data hs
  refine ⟨hn,hd,?_⟩
  have he : ∑ i ∈ range s.card, orderedParts s i = 1 :=
    (prefixParts_sum _ _).symm.trans ((congrArg Multiset.sum hp.symm).trans hm)
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun i hi => hz i (not_lt.mp (mt mem_range.mpr hi))


end
end FerayNonpower

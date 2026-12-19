import Conjectures.JointWordPowerMoment

/-! Sort a countable mass function without identifying different
slots of equal positive mass. Ties use the original index order. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

def ahead (x : RankSpace) (i : ℕ) := {j | x i < x j ∨ x i = x j ∧ j < i}

def place (x : RankSpace) (i : ℕ) := (ahead x i).ncard

variable {i j : ℕ}

theorem ahead_lt (h : j ∈ ahead x i) : ahead x j ⊂ ahead x i := by
  constructor
  · intro k hk
    rcases h with h | ⟨h,h'⟩ <;> rcases hk with hk | ⟨hk,hk'⟩
    · exact Or.inl (h.trans hk)
    · exact Or.inl (h.trans_eq hk)
    · exact Or.inl (h.trans_lt hk)
    exact Or.inr ⟨h.trans hk,hk'.trans h'⟩
  exact fun hh => (show j ∉ ahead x j by simp [ahead]) (hh h)

theorem ahead_bound {t : ℝ} {s : Finset ℕ} (hs : ∀ j, j ∈ s ↔ t ≤ x j) (hi : t ≤ x i) :
    ahead x i ⊂ (s : Set ℕ) := by
  constructor
  · intro j hj
    exact (hs j).mpr (hi.trans (hj.elim LT.lt.le (fun h => h.1.le)))
  exact fun hh => (show i ∉ ahead x i by simp [ahead]) (hh ((hs i).mpr hi))

theorem place_injective (hx : Summable x) :
    Set.InjOn (place x) {i | 0 < x i} := by
  have ha {a b} (h : 0 < x b) (he : a ∈ ahead x b) : place x a < place x b := by
    obtain ⟨s,hs⟩ := finite_level hx h
    exact Set.ncard_lt_ncard (ahead_lt he)
      (s.finite_toSet.subset (ahead_bound hs le_rfl).1)
  intro a ha' b hb' he
  by_contra hh
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · exact (ha ha' (show b ∈ ahead x a from Or.inl h)).ne he.symm
  · rcases lt_or_gt_of_ne hh with hl | hl
    · exact (ha hb' (show a ∈ ahead x b from Or.inr ⟨h.symm,hl⟩)).ne he
    exact (ha ha' (show b ∈ ahead x a from Or.inr ⟨h,hl⟩)).ne he.symm
  exact (ha hb' (show a ∈ ahead x b from Or.inl h)).ne he

theorem place_has_value (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (hi : 0 < x i) :
    rankAt x (place x i) = x i := by
  apply le_antisymm
  · by_contra! hh
    obtain ⟨s,hs⟩ := finite_level hx (hi.trans hh)
    have he := (rankAt_level hx hn (hi.trans hh) hs (place x i)).mp le_rfl
    have hf : (s : Set ℕ) ⊆ ahead x i :=
      fun j hj => Or.inl (hh.trans_le ((hs j).mp hj))
    obtain ⟨q,hq⟩ := finite_level hx hi
    have hb := Set.ncard_le_ncard hf (q.finite_toSet.subset (ahead_bound hq le_rfl).1)
    rw [Set.ncard_coe_finset] at hb
    exact he.not_ge hb
  obtain ⟨s,hs⟩ := finite_level hx hi
  rw [rankAt_level hx hn hi hs,place,← Set.ncard_coe_finset]
  exact Set.ncard_lt_ncard (ahead_bound hs le_rfl) s.finite_toSet

end
end FerayNonpower.Joint

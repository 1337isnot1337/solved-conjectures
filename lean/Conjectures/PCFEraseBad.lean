import Conjectures.PCFMaskCert

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C] {f : V → Option C}
    {T : Finset V} {a : V}

def Same (f : V → Option C) (a b : V) : Prop :=
  ∃ c, f a = some c ∧ f b = some c

def doubleMatch (f : V → Option C) (t : Witness V) : Prop :=
  Same f t.1.1 t.1.2 ∧ Same f t.2.1 t.2.2

theorem partner (ha : a ∈ nonsingles f T) :
    a ∈ T ∧ ∃ b ∈ T, b ≠ a ∧ Same f a b := by
  obtain ⟨at',n⟩ := mem_sdiff.mp ha
  have e : f a ≠ none := fun h => n (mem_union_left _ (mem_filter.mpr ⟨at',h⟩))
  refine ⟨at',?_⟩
  by_contra h
  apply n
  refine mem_union_right _ (mem_filter.mpr ⟨at',e,fun b hbt eq => ?_⟩)
  by_contra ne
  apply h
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp e
  exact ⟨b,hbt,ne,c,hc,eq.trans hc⟩

theorem double_of_many (h : 2 < (nonsingles f T).card) :
    ∃ t, feet t ⊆ T ∧ Distinct t ∧ doubleMatch f t := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (nonsingles f T).card)
  obtain ⟨at',b,bt,ba,ab⟩ := partner ha
  have ns : ¬nonsingles f T ⊆ {a,b} := by
    intro e
    have l := (card_le_card e).trans (card_insert_le _ _)
    simp only [card_singleton] at l
    omega
  obtain ⟨c,hc,nc⟩ := not_subset.mp ns
  obtain ⟨ct,d,dt,dc,cd⟩ := partner hc
  simp only [mem_insert,mem_singleton,not_or] at nc
  obtain ⟨x,ax,bx⟩ := ab
  obtain ⟨y,cy,dy⟩ := cd
  have sub (t : Witness V) (ha : t.1.1 ∈ T) (hb : t.1.2 ∈ T) (hc : t.2.1 ∈ T) (hd : t.2.2 ∈ T) : feet t ⊆ T := by simp [feet,subset_iff,ha,hb,hc,hd]
  by_cases da : d = a
  · subst d
    refine ⟨((a,b),(a,c)),sub _ at' bt at' ct,?_,⟨x,ax,bx⟩,⟨y,dy,cy⟩⟩
    exact ⟨ba,ba,nc.1,nc.1,Ne.symm nc.2⟩
  by_cases db : d = b
  · subst d
    refine ⟨((b,a),(b,c)),sub _ bt at' bt ct,?_,⟨x,bx,ax⟩,⟨y,dy,cy⟩⟩
    exact ⟨Ne.symm ba,Ne.symm ba,nc.2,nc.2,Ne.symm nc.1⟩
  exact ⟨((a,b),(d,c)),sub _ at' bt dt ct,
    ⟨ba,Ne.symm db,nc.1,Ne.symm dc,Ne.symm nc.2⟩,⟨x,ax,bx⟩,⟨y,dy,cy⟩⟩

end
end PCF

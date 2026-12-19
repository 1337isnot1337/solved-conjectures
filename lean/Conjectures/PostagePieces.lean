import Conjectures.PostageSlices

namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


theorem meet_unique (hf : f ∈ N.family) (hg : g ∈ N.family)
    {a : T × Fin m} (h₁ : a ∈ N.piece f) (h₂ : a ∈ N.piece g) : f = g := by
  obtain ⟨i,_,hi⟩ := mem_map.mp h₁
  obtain ⟨j,_,hj⟩ := mem_map.mp h₂
  exact N.distinct hf hg (hi.trans hj.symm)

theorem piece_inj : Set.InjOn N.piece N.family := by
  intro f hf g hg he
  obtain ⟨a,ha⟩ := N.piece_nonempty hf
  exact N.meet_unique hf hg ha (he ▸ ha)

theorem pairwise : (N.groups : Set (Finset (T × Fin m))).PairwiseDisjoint id := by
  intro a ha b hb hab
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  exact disjoint_left.mpr fun _ h₁ h₂ => hab (congrArg _ (N.meet_unique hf hg h₁ h₂))

theorem inside_sum : ∑ f ∈ N.family, (N.inside f).card = h := by
  simpa only [inside,card_univ,Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s:=univ) (t:=N.family) (f:=N.F) (fun i _ => N.mem i)).symm

theorem total_size (hh : 0 < h) :
    ∑ a ∈ N.groups, a.card = h * (N.groups.card-1) := by
  have ht := sum_congr (s₁:=N.family) rfl (fun f _ => N.piece_size f)
  rw [sum_add_distrib,N.inside_sum,sum_const,smul_eq_mul,mul_comm] at ht
  rw [groups,card_image_of_injOn N.piece_inj,sum_image N.piece_inj]
  apply Nat.add_right_cancel (m:=h)
  rw [ht,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := N.many hh;omega)]

theorem pattern (hh : 0 < h) : Joint.Pattern h N.groups := by
  refine ⟨?_,N.pairwise,?_,?_,N.total_size hh⟩
  · rw [groups,card_image_of_injOn N.piece_inj]
    exact N.many hh
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    exact N.piece_nonempty hf
  intro a ha
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  exact N.piece_small hf

theorem outside_pool (i : Fin h) : G.lab e i ∉ Joint.pool N.groups := by
  intro ha
  obtain ⟨a,ha,hv⟩ := mem_biUnion.mp ha
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  exact N.avoids hf i hv

end
end Postage.Place.Stage.Net

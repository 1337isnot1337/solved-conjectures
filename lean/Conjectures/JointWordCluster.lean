import Conjectures.JointWordCarry

/-! Track a single finite group of parts along an unmarked history. Its
members admit every balanced residue exchange. Splitting a member adds
both children, and merging a member with an outsider absorbs its mass. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

variable {P Ω G : Type*} [Fintype Ω] [AddCommGroup G]
    {X : Ω → P → G} {i j : P} {S : Finset P}

def Cluster (X : Ω → P → G) (S : Finset P) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Shares X i j

theorem single_cluster (X : Ω → P → G) (i : P) : Cluster X {i} := by
  intro k hk l hl
  rw [mem_singleton.mp hk,mem_singleton.mp hl]
  exact Shares.refl X i

theorem Cluster.pool (h : Cluster X S) (hij : i ≠ j) :
    Cluster (fun w => Joint.pool i j (X w)) (S.image (joinedSlot i j)) := by
  intro k hk l hl
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  exact (h u hu v hv).pool hij

def children (i : P) (S : Finset P) : Finset (Option P) :=
  if i ∈ S then insert none (S.image some) else S.image some

theorem Cluster.branch [Fintype G] (h : Cluster X S) (i : P) :
    Cluster (branched i X) (children i S) := by
  have he : Cluster (branched i X) (S.image some) := by
    intro k hk l hl
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    exact (h u hu v hv).branch i
  unfold children
  split
  · next hi =>
    have hx : some i ∈ S.image some := mem_image_of_mem _ hi
    have hh (k) (hk : k ∈ insert none (S.image some)) : Shares (branched i X) k (some i) := by
      rcases mem_insert.mp hk with hkn | hkm
      · rw [hkn]; exact new_exchange i X
      exact he _ hkm _ hx
    intro k hk l hl
    exact (hh k hk).trans (hh l hl).symm
  exact he

theorem Cluster.relabel {Q : Type*} (h : Cluster X S) (e : P ≃ Q) :
    Cluster (fun w => X w ∘ e.symm) (S.map e.toEmbedding) := by
  intro k hk l hl
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hk
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hl
  exact (h u hu v hv).relabel e

theorem Cluster.uniform [Fintype G] [Nonempty Ω] {K : Type*} [Fintype K]
    (h : Cluster X S) (e : K ↪ P) (he : ∀ y, e y ∈ S) (hs : Fintype.card K < S.card)
    (f : (K → G) → ℝ) :
    uniformMean (fun w => f (X w ∘ e)) = uniformMean f := by
  have hn : ¬ S ⊆ univ.map e := by
    intro hh
    have hc := card_le_card hh
    rw [card_map,card_univ] at hc
    exact hs.not_ge hc
  obtain ⟨j,hj,hne⟩ := not_subset.mp hn
  exact uniform_slots e (fun y => ⟨j,fun ⟨k,hk⟩ =>
    hne (mem_map.mpr ⟨k,mem_univ k,hk⟩),h _ (he y) j hj⟩) f

end
end FerayNonpower.Joint

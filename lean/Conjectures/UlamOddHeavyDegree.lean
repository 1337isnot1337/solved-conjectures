import Conjectures.UlamOddHeavyCount

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

variable [Fintype V] {H S : Finset V}

theorem bound_through (r : Uniform (d+1) F) (S : Finset V) :
    codegree F S ≤ Fintype.card V ^ (d+1-S.card) := by
  rw [← around_card]
  exact (r.around S).capacity

theorem count_marked {G : ↥F → Finset V} (sub : ∀ i, G i ⊆ i.val)
    (r : Uniform (d+1) F) (S : Finset V) :
    (univ.filter fun i => S ⊆ G i).card ≤ Fintype.card V ^ (d+1-S.card) := by
  refine le_trans ?_ (bound_through r S)
  apply card_le_card_of_injOn (fun x : ↥F => x.val)
  · intro x h
    exact mem_filter.mpr ⟨x.property,((mem_filter.mp h).2).trans (sub x)⟩
  exact Subtype.val_injective.injOn

theorem meet_count {G : ↥F → Finset V} (sub : ∀ i, G i ⊆ i.val)
    (r : Uniform (d+1) F) (S : Finset V) :
    ((univ.filter fun i => ¬ Disjoint S (G i)).card:ℝ) ≤ S.card*(Fintype.card V:ℝ)^d := by
  let J (x : V) := univ.filter fun i => {x} ⊆ G i
  refine le_trans ?_ (count_union S J (L := (Fintype.card V:ℝ)^d) ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,hg⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mpr hg⟩⟩
  intro x _
  have t := count_marked sub r {x}
  rw [card_singleton,Nat.add_sub_cancel] at t
  exact_mod_cast t

theorem forbidden_count (r : Uniform (d+1) R) (h : Labels d R l L) (lo : 1 ≤ j) (hi : j ≤ d) (pos : 0 ≤ L)
    (size : H.card = d+1-j)
    (I : Finset V) :
    ((forbidden R l H I).card:ℝ) ≤ (Fintype.card V:ℝ)^(j-1)*(I.card*L) := by
  let J := (univ.powersetCard d).filter (H ⊆ ·)
  have c : J.card ≤ Fintype.card V ^ (j-1) := by
    have u : Uniform d (univ.powersetCard d : System V) := fun _ g => (mem_powersetCard.mp g).2
    have b := (u.around H).capacity
    rw [around_card,size] at b
    rwa [show d-(d+1-j) = j-1 by omega] at b
  have cover : forbidden R l H I ⊆ J.biUnion (fun T => forbidden R l T I) := by
    intro e he
    obtain ⟨hr,k,b⟩ := mem_filter.mp he
    obtain ⟨T,a,z,m⟩ := exists_subsuperset_card_eq k (n := d)
      (by omega) (by rw [r _ hr]; omega)
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,m⟩,a⟩,
      mem_filter.mpr ⟨hr,z,b⟩⟩
  refine (Nat.cast_le.mpr (card_le_card cover)).trans ((count_union J _
    (fun T t => h.cost (mem_powersetCard.mp (mem_filter.mp t).1).2)).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)

end
end Ulam.Odd.Align.Heavy

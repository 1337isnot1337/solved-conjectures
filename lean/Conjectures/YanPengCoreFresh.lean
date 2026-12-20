import Conjectures.YanPengCoreCount

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

theorem strong_fresh (u : IsUniform r G) (onU : On G U) (xy : x ≠ y)
    (s : Strong r t U.card G x y) (Z : Finset V) (sz : Z.card ≤ space r t) :
    ∃ e ∈ G, {x,y} ⊆ e ∧ Disjoint (e \ {x,y}) Z := by
  by_contra! bad
  have sub : pairStar G x y ⊆
      (G.filter ({x,y} ⊆ ·)).filter fun e => ((e \ {x,y}) ∩ Z).Nonempty := by
    intro e he
    obtain ⟨⟨a,b⟩,c⟩ := mem_pairStar.mp he
    have m : {x,y} ⊆ e := by simp [subset_iff,b,c]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,m⟩,not_disjoint_iff_nonempty_inter.mp (bad e a m)⟩
  exact not_lt_of_ge (((card_le_card sub).trans
    (meet_bound u onU (card_pair xy))).trans (Nat.mul_le_mul_right _ sz)) s

theorem fresh_image {Z : Finset V} (f : Fin t → V) {p : Finset (Fin t)}
    (hs : p.image f ⊆ e) (hZ : univ.image f ⊆ Z) (d : Disjoint (e \ p.image f) Z) :
    e ∩ univ.image f = p.image f := by
  apply Subset.antisymm _ (subset_inter hs (image_mono f (subset_univ _)))
  intro x hx
  obtain ⟨m,a⟩ := mem_inter.mp hx
  by_contra h
  exact disjoint_left.mp d (mem_sdiff.mpr ⟨m,h⟩) (hZ a)

def Chosen (G : Graph V) (φ : Fin t → V) (D : Finset (Finset (Fin t)))
    (d : Finset (Fin t) → Finset V) :=
  (∀ p ∈ D, d p ∈ G ∧ d p ∩ univ.image φ = p.image φ) ∧
    Set.PairwiseDisjoint ↑D (fun p => d p \ univ.image φ)

variable {D : Finset (Finset (Fin t))} {d : Finset (Fin t) → Finset V}

theorem Chosen.size (h : Chosen G φ D d) (u : IsUniform r G) (sub : D ⊆ missing F) :
    (univ.image φ ∪ D.biUnion d).card ≤ space r t := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using (card_image_le (s:=univ) (f:=φ))
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl fun p hp => u _ (h.1 p hp).1,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (((card_le_card sub).trans (missing_card F)).trans
    (Nat.le_succ _))

end
end YanPengSparsePerfection.Turan

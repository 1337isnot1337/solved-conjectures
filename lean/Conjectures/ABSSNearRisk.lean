import Conjectures.ABSSNearProb

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable {A : Round S} {τ γ t r : ℝ} {b : Bool} {x i j C D : V}
variable (h : A.Rarity τ γ t r)
include h

theorem Rarity.row_prob (x : V) : A.failure (A.rowTest γ x) ≤ 2*r := by
  apply h.track_prob (b:=false) (filter_subset _ _) _ (zero_lt_one.trans_le h.limits.d1)
    h.limits.wideD h.row
  refine le_trans ?_ (A.sh.degree x)
  exact_mod_cast card_le_card (filter_subset_filter (G.R x) (subset_univ S.X))

theorem Rarity.foes_prob (i D : V) (edge : G.linked (G.g i) D) :
    A.failure (A.track γ true (S.foes i D) A.Q) ≤ 2*r := by
  refine h.track_prob (fun _ e => (G.mem_pool.mp (mem_filter.mp e).1).1)
    ?_ (zero_lt_one.trans_le h.limits.q1) h.limits.wideQ h.col
  refine le_trans ?_ (A.sh.forb i D edge)
  have sub : S.part true D ⊆ G.group D := fun _ m => G.mem_group.mpr (G.mem_pool.mp m).2
  exact_mod_cast card_le_card (filter_subset_filter (G.L i) sub)

theorem Rarity.linked_prob (i : V) :
    A.failure (fun ω => ∀ D, G.linked (G.g i) D → A.track γ true (S.foes i D) A.Q ω)
      ≤ 2*(1+2*A.B*A.d)*r := by
  let U := univ.filter (G.linked (G.g i))
  have size : (U.card:ℝ) ≤ (1+2*A.B*A.d) :=
    (Nat.cast_le.mpr (card_le_card (subset_insert (G.g i) U))).trans
      ((Label.read_size A.sh (G.g i)).trans_eq (add_comm _ _))
  have hp := A.failure_all (F:=fun D => A.track γ true (S.foes i D) A.Q)
    (mul_nonneg (by norm_num) h.r0) size
    (fun D hd => h.foes_prob i D (mem_filter.mp hd).2)
  rw [show 2*(1+2*A.B*A.d)*r = (1+2*A.B*A.d)*(2*r) by ring]
  simpa only [U,mem_filter,mem_univ,true_and] using hp

theorem Rarity.col_prob (hi : i ∈ S.I) :
    A.failure (A.colTest γ i) ≤ 2*(1+2*A.B*A.d)*r + 2*A.B*r := by
  refine A.failure_and (h.linked_prob i) ?_
  exact A.failure_all (F:=fun j => (A.gram i j).near A γ)
    h.r0 (part_size (A:=A) true _) fun _ hj => h.trial_prob (h.thin.gram i hi _ hj)

end Round

end
end ABSS

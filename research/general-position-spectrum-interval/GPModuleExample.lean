import GPModule

/-! # A seven-vertex example outside the one-vertex case

Attach a pair of adjacent vertices to the centre of a five-vertex
path. The three arms give a sharp bound of five on path order. -/

namespace GPInterval.Rank.Pair.Top.ThreeArms
open Finset

abbrev edge (x y : Fin 7) : Prop :=
  (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 3 ∧ (y = 2 ∨ y = 4)) ∨
  (x = 5 ∧ (y = 2 ∨ y = 6)) ∨ (x = 6 ∧ y = 2)

abbrev graph (x y : Fin 7) : Prop := edge x y ∨ edge y x

private theorem sym (x y) : graph x y ↔ graph y x := or_comm

private theorem loopless : ∀ x, ¬ graph x x := by decide

/-- The last vertex of each occupied arm is followed either by 2 or
by the end of the path. Thus no path can use all three arms. -/
theorem path_bound (T : Finset (Fin 7)) (path : HasPath graph T) : T.card ≤ 5 := by
  obtain ⟨r,ord⟩ := path
  by_contra! big
  have arm (H : Finset (Fin 7)) (two : H.card = 2)
      (only : ∀ x ∈ H, ∀ y, graph x y → y = 2 ∨ y ∈ H) :
      ∃ x ∈ H, x ∈ T ∧ (r x + 1 = T.card ∨ r x + 1 = r 2) := by
    have nonempty : (T ∩ H).Nonempty := by
      apply card_pos.mp
      have size := card_union_add_card_inter T H
      have bound := card_le_univ (T ∪ H)
      rw [Fintype.card_fin] at bound
      omega
    obtain ⟨x,hx,last⟩ := exists_max_image _ r nonempty
    obtain ⟨xt,xh⟩ := mem_inter.mp hx
    refine ⟨x,xh,xt,?_⟩
    rcases (Nat.succ_le_of_lt (ord.lt x xt)).eq_or_lt with eq|lt
    · exact .inl eq
    obtain ⟨y,hy,ry⟩ := ord.onto _ lt
    have hit := only x xh y (ord.next _ xt _ hy ry.symm)
    have eq := hit.resolve_right fun yh => (last y (mem_inter.mpr ⟨hy,yh⟩)).not_gt (by omega)
    exact .inr (eq ▸ ry.symm)
  obtain ⟨a,ha,at',ra⟩ := arm {0,1} (by decide) (by decide)
  obtain ⟨b,hb,bt,rb⟩ := arm {3,4} (by decide) (by decide)
  obtain ⟨c,hc,ct,rc⟩ := arm {5,6} (by decide) (by decide)
  have ne {x y : Fin 7} {C D : Finset (Fin 7)} (xc : x ∈ C) (xt : x ∈ T)
      (yd : y ∈ D) (yt : y ∈ T) (dis : Disjoint C D) : r x ≠ r y :=
    fun e => disjoint_left.mp dis xc ((ord.inj _ xt _ yt e).symm ▸ yd)
  have := ne ha at' hb bt (by decide)
  have := ne ha at' hc ct (by decide)
  have := ne hb bt hc ct (by decide)
  omega

/-- The exact spectrum is three through seven, although deleting any
single vertex still leaves a graph with no spanning path. -/
theorem spectrum (t : ℕ) : (∃ D, Orients graph D ∧ score D = t) ↔ 3 ≤ t ∧ t ≤ 7 := by
  have leaf : ∀ v, graph 0 v → v = 1 := by decide
  constructor
  · rintro ⟨D,o,rfl⟩
    obtain ⟨S,_,n⟩ := score_max D
    have top := card_le_univ S
    rw [Fintype.card_fin] at top
    have low : ¬ score D ≤ 2 := by
      intro small
      have b := path_bound univ (leaf_two_path sym o small (z := 0) (c := 1) (by decide) leaf)
      rw [card_fin] at b
      omega
    omega
  rintro ⟨lo,hi⟩
  let A : Finset (Fin 7) := {0,1,2,3,4}
  let B : Finset (Fin 7) := {5,6}
  have left : HasPath graph A := by
    have all : ∀ i : Fin 5, ∃ x ∈ A, x.val = i.val := by decide
    refine ⟨Fin.val,by decide,?_,by decide,by decide⟩
    intro i hi
    exact all ⟨i,hi.trans_eq (by decide)⟩
  have right : HasPath graph B := by
    have all : ∀ i : Fin 2, ∃ x ∈ B, x.val - 5 = i.val := by decide
    refine ⟨fun x => x.val - 5,by decide,?_,by decide,by decide⟩
    intro i hi
    exact all ⟨i,hi.trans_eq (by decide)⟩
  let : DecidableRel edge := fun _ _ => by unfold edge; infer_instance
  let : DecidableRel graph := fun _ _ => by unfold graph; infer_instance
  have o : Orients graph edge := by unfold Orients; decide
  have tr : TransitiveOn edge univ := by unfold TransitiveOn; decide
  have low := trans_bound o (Subset.refl univ) tr
  rw [card_fin] at low
  exact traceable_module_band graph sym loopless A B (by decide) (by decide)
    (by decide) left right ⟨2,by decide,5,by decide,by decide⟩ t lo (hi.trans low)

end GPInterval.Rank.Pair.Top.ThreeArms

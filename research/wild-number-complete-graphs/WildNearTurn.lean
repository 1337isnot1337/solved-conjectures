import WildNearLoad

/-!
# Following two colours out of an affected square

If x lies on the ac-hexagon but not the ab-hexagon, its b-mate
is on an ac-square and the next step by c enters the ab-hexagon.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

private theorem turn_corner (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (hit : x ∈ pivot F a b c) :
    F.mate b x ∉ hole F a c ∧ F.mate c (F.mate b x) ∈ hole F a b := by
  obtain ⟨⟨y,z⟩,out⟩ := pivot_mem.mp hit
  have rev : x ∉ hole F b a := by rw [reverse_hole]; exact out
  have no : F.mate b x ∉ hole F a c :=
    fun k => (toggle nv ab.flip bc ac z rev).mp k y
  refine ⟨no,?_⟩
  let w := F.mate c (F.mate b x)
  have wz : w ∈ hole F b c := bc.step'.mpr (bc.step.mpr z)
  have off : w ∉ hole F a c := fun k => no (ac.step'.mp k)
  by_contra bad
  have opposite : w ∉ hole F b a := by rw [reverse_hole]; exact bad
  have bmem : F.mate b w ∈ pivot F a b c :=
    pivot_mem.mpr ⟨⟨(toggle nv ab.flip bc ac wz opposite).mpr off,bc.step.mpr wz⟩,
      fun k => bad (ab.step'.mp k)⟩
  have distinct : F.mate b w ≠ x := by
    intro eq
    have e : w = F.mate b x := by simpa only [F.invol] using congrArg (F.mate b) eq
    exact F.ne c _ e
  have diff : F.mate b w ≠ F.mate c x := by
    intro eq
    have e := congrArg (F.mate b) eq
    rw [F.invol] at e
    exact bc.hit.mp z e.symm
  obtain ⟨le,_,_,_,triple⟩ := intersections nv ab ac bc
  have lower := card_le_card (show ({F.mate b w,x} : Finset V) ⊆ pivot F a b c
    by simp [insert_subset_iff,bmem,hit])
  rw [card_pair distinct] at lower
  have cmem : F.mate c x ∈ pivot F a b c := by
    have u := ac.step'.mpr y
    have v := bc.step'.mpr z
    refine pivot_mem.mpr ⟨⟨u,v⟩,fun k => ?_⟩
    have p := card_pos.mpr ⟨_,mem_inter.mpr ⟨mem_inter.mpr ⟨k,u⟩,v⟩⟩
    omega
  have sub : ({F.mate b w,F.mate c x,x} : Finset V) ⊆ pivot F a b c := by
    simp [insert_subset_iff,bmem,cmem,hit]
  have big := card_le_card sub
  rw [card_eq_three.mpr ⟨_,_,_,diff,distinct,F.ne c _,rfl⟩] at big
  omega

theorem turn (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (y : x ∈ hole F a c) (out : x ∉ hole F a b) :
    F.mate b x ∉ hole F a c ∧ F.mate c (F.mate b x) ∈ hole F a b := by
  by_cases z : x ∈ hole F b c
  · exact turn_corner nv ab ac bc (pivot_mem.mpr ⟨⟨y,z⟩,out⟩)
  have h : F.mate a x ∈ pivot F a b c :=
    pivot_mem.mpr ⟨⟨ac.step.mpr y,(toggle nv ab ac bc y out).mpr z⟩,
      fun k => out (ab.step.mp k)⟩
  obtain ⟨u,v⟩ := turn_corner nv ab ac bc h
  rw [← ab.square.mp out,ac.step] at u
  rw [← ab.square.mp out,← ac.square.mp u,ab.step] at v
  exact ⟨u,v⟩

end WildFour.Factorization.Rooted.Design.Tight.Near

import Conjectures.MooreRouteLarge
import Conjectures.MooreRectBasic

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem left_adj (ht : 1 ≤ t) (hx : x ∈ L G t a) : G.Adj x a := by
  have pos := (pow_pos ht 2).trans_le (mem_L.mp hx)
  obtain ⟨⟨⟨u,v⟩,z⟩,p⟩ := card_pos.mp pos
  obtain ⟨hp,eq⟩ := mem_filter.mp p
  subst x
  exact (mem_trip.mp (mem_pool.mp hp).1).1.symm

theorem right_adj (ht : 1 ≤ t) (hy : y ∈ R G t a) :
    G.Adj a (forbid G a y) ∧ G.Adj (forbid G a y) y ∧ y ≠ a := by
  obtain ⟨⟨⟨u,v⟩,z⟩,p⟩ := card_pos.mp (ht.trans (mem_R.mp hy))
  obtain ⟨hp,eq⟩ := mem_filter.mp p
  subst y
  obtain ⟨au,uv,_,ne,_⟩ := mem_trip.mp (mem_pool.mp hp).1
  have ex : ∃ b, G.Adj a b ∧ G.Adj b v := ⟨u,au,uv⟩
  change G.Adj a (forbid G a v) ∧ G.Adj (forbid G a v) v ∧ v ≠ a
  rw [forbid,dite_eq_left ex]
  exact ⟨ex.choose_spec.1,ex.choose_spec.2,ne⟩

theorem Thin.hit_eq (h : Thin G) (ht : 1 ≤ t) (x y : V) :
    ((hit G t x y).card:ℝ) = Rect.P (L G t) (R G t) (forbid G) x y := by
  rw [Rect.P_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg Nat.cast
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨p,hx,hy⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _,hx,hy,?_⟩
    rw [h.forbid_eq p]
    exact (mem_trip.mp p).2.2.2.1.symm
  · exact h.inject_left (filter_subset _ _)
  · intro a ha
    obtain ⟨_,hx,hy,ne⟩ := mem_filter.mp ha
    obtain ⟨ab,by',ya⟩ := right_adj ht hy
    exact ⟨(a,forbid G a y),mem_filter.mpr ⟨mem_trip.mpr
      ⟨left_adj ht hx,ab,by',ne.symm,ya⟩,hx,hy⟩,rfl⟩

end
end MooreGap.Route

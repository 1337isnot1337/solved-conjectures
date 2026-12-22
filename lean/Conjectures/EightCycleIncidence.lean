import Conjectures.EightCycleTwice

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


def neighbors [Fintype V] (R : U → V → Prop) (x : U) : Finset V :=
  univ.filter (R x)

@[simp] theorem mem_neighbors [Fintype V] {R : U → V → Prop} {x : U} {y : V} :
    y ∈ neighbors R x ↔ R x y := by simp [neighbors]

theorem pair_count [Fintype U] [Fintype V] (f : U → V) (P : U × V → Prop)
    (h : ∀ u v, P (u,v) ↔ v = f u) :
    (univ.filter P).card = Fintype.card U := by
  rw [← card_univ]
  symm
  refine card_bij (fun u _ => (u,f u)) ?_ ?_ ?_
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,(h u _).mpr rfl⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj he).1
  · rintro ⟨u,v⟩ hv
    exact ⟨u,mem_univ _,Prod.ext rfl ((h u v).mp (mem_filter.mp hv).2).symm⟩

variable [Field F] [Fintype J] [Fintype I] [Fintype F] [Fintype S]
  {T : Finset (Board J S F)}

theorem set_size (T : Finset (Board J S F)) (e : Index I J S F) :
    (neighbors (allows (T:=T)) e).card = T.card := by
  rw [← Fintype.card_coe T]
  apply pair_count (fun M : T => e.2 - act e.1 M.val)
  intro M v
  change e.2 = act e.1 M.val + v ↔ v = e.2 - act e.1 M.val
  rw [eq_sub_iff_add_eq,add_comm v,eq_comm]

theorem multiplicity (w : Point I J S F T) :
    (neighbors (flip (allows (T:=T))) w).card = Fintype.card (Board I J F) := by
  apply pair_count (fun X => act X w.1.val + w.2)
  exact fun _ _ => Iff.rfl

theorem index_size (I J S F : Type*) [Fintype I] [Fintype J] [Fintype S] [Fintype F] :
    Fintype.card (Index I J S F) =
      Fintype.card (Board I J F) * Fintype.card (Board I S F) := Fintype.card_prod _ _

omit [Field F] [Fintype J] in
theorem point_size (I : Type*) [Fintype I] (T : Finset (Board J S F)) :
    Fintype.card (Point I J S F T) = T.card * Fintype.card (Board I S F) := by
  unfold Point
  rw [Fintype.card_prod,Fintype.card_coe]

end
end EightCycle.Copies

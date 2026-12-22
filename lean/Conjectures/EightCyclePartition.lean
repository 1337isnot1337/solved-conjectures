import Conjectures.EightCycleOpposite

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

theorem live_tag {T : Type} (f : Y → T) (h : ∀ ⦃x y⦄, H.Adj x y → f x = f y)
    (o : Ordinary H) {x y} (hx : live H x) (hy : live H y) : f x = f y := by
  rcases o.diameter hx hy with (rfl|a|⟨u,a,b⟩|⟨u,v,a,b,c⟩)|⟨u,v,w,a,b,c,d⟩
  · rfl
  · exact h a
  · exact (h a).trans (h b)
  · exact (h a).trans ((h b).trans (h c))
  · exact (h a).trans ((h b).trans ((h c).trans (h d)))

theorem on_circuit {a : Y} {l : List Y} (c : Circuit H a l)
    {x : Y} (hx : x ∈ a::l) : live H x := by
  have eq : (steps a l).map Prod.fst = a::l := List.map_fst_zip (by simp)
  obtain ⟨⟨u,v⟩,hp,h⟩ := List.mem_map.mp (eq.symm ▸ hx)
  change u = x at h
  subst u
  exact ⟨v,c.edges _ hp⟩

theorem steps_map (f : Y → X) (a : Y) (l : List Y) :
    steps (f a) (l.map f) = (steps a l).map (Prod.map f f) := by
  simp [steps,← List.zip_map]

theorem uses_map (f : Y → X) {a x y : Y} {l : List Y} (h : Uses a l x y) :
    Uses (f a) (l.map f) (f x) (f y) := by
  unfold Uses
  rw [steps_map]
  exact h.imp (fun h => List.mem_map.mpr ⟨(x,y),h,rfl⟩)
    (fun h => List.mem_map.mpr ⟨(y,x),h,rfl⟩)

end Repeat

end
end EightCycle

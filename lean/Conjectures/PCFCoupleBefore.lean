import Conjectures.PCFCoupleOrder

namespace PCF
open Finset
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D] [Fintype D]
  {R : ℕ} {σ : V → Fin R} {x y : V}

theorem Chronology.cut (L : Chronology σ) (x : V) :
    ∃ t, L.order = L.prior x ++ x :: t := by
  have ix := List.idxOf_lt_length_iff.mpr (L.full x)
  have e := List.take_append_drop (L.order.idxOf x) L.order
  rw [List.drop_eq_getElem_cons ix,List.getElem_idxOf] at e
  exact ⟨_,e.symm⟩

theorem Chronology.ideal_at (L : Chronology σ) (M : System V D) (ω : V → Equiv.Perm D)
    (x : V) : M.ideal L.order ω x =
      pick (M.remaining (M.ideal (L.prior x) ω) x) (ω x) := by
  obtain ⟨t,e⟩ := L.cut x
  have n := L.unique
  rw [e] at n
  have off := (List.nodup_cons.mp (List.nodup_append'.mp n).2.1).1
  rw [e,System.ideal,List.foldl_append,List.foldl_cons,M.run_off t ω _ x off,
    System.insert,Function.update_self]
  rfl

theorem Chronology.ideal_old (L : Chronology σ) (M : System V D) (ω : V → Equiv.Perm D)
    (h : L.rank y < L.rank x) : M.ideal (L.prior x) ω y = M.ideal L.order ω y := by
  obtain ⟨t,e⟩ := L.cut x
  have n := L.unique
  rw [e] at n
  have off : y ∉ x :: t := List.disjoint_of_nodup_append n (L.mem_prior.mpr h)
  rw [e,System.ideal,System.ideal,List.foldl_append,M.run_off _ ω _ _ off]

theorem Chronology.ideal_new (L : Chronology σ) (M : System V D) (ω : V → Equiv.Perm D)
    (h : L.rank x ≤ L.rank y) : M.ideal (L.prior x) ω y = none :=
  M.run_off _ ω _ y (fun e => (not_lt.mpr h) (L.mem_prior.mp e))

theorem System.ideal_read (M : System V D) (l : List V) (u v : V → Equiv.Perm D)
    (e : ∀ x ∈ l, u x = v x) : M.ideal l u = M.ideal l v := by
  suffices ∀ f, l.foldl (M.insert u) f = l.foldl (M.insert v) f from this _
  induction l with
  | nil => exact fun _ => rfl
  | cons y l ih =>
    intro f
    rw [List.foldl_cons,List.foldl_cons,ih (fun x hx => e x (List.mem_cons_of_mem y hx))]
    rw [System.insert,System.insert,e y List.mem_cons_self]

end
end PCF

import Conjectures.EightCycleCore

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable {l : List α}

def arc (x : α) (l : List α) (y : α) := (x::l).zip (l++[y])

theorem arc_split (x y z : α) (p q : List α) :
    arc x (p++y::q) z = arc x p y ++ arc y q z := by
  induction p generalizing x with
  | nil => simp [arc]
  | cons b p ih =>
    unfold arc at *
    simp only [List.cons_append,List.zip_cons_cons,ih]

theorem spin (a x : α) (p q : List α) (e : α × α) :
    e ∈ steps a (p++x::q) ↔ e ∈ steps x (q++a::p) := by
  change e ∈ arc a (p++x::q) a ↔ e ∈ arc x (q++a::p) x
  rw [arc_split,arc_split,List.mem_append,List.mem_append,or_comm]

theorem Uses.mem (h : Uses a l x u) : x ∈ a::l := by
  have hz {U V : List α} (h : (x,u) ∈ U.zip V ∨ (u,x) ∈ U.zip V) :
      x ∈ U ∨ x ∈ V := by
    induction U generalizing V with
    | nil => simp at h
    | cons b U ih =>
      cases V with
      | nil => simp at h
      | cons c V =>
        simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h ⊢
        rcases h with (⟨rfl,_⟩|h)|(⟨_,rfl⟩|h)
        · simp
        · exact (ih (Or.inl h)).imp Or.inr Or.inr
        · simp
        · exact (ih (Or.inr h)).imp Or.inr Or.inr
  have ht := hz (U:=a::l) (V:=l++[a]) h
  simp only [List.mem_cons,List.mem_append] at ht ⊢
  tauto

theorem Joins.start (h : Joins G m x u y v) :
    ∃ l, Circuit G x l ∧ (x::l).length ≤ m ∧ Uses x l x u ∧ Uses x l y v := by
  obtain ⟨a,l,hc,hm,hx,hy⟩ := h
  rcases List.mem_cons.mp hx.mem with rfl|hl
  · exact ⟨l,hc,hm,hx,hy⟩
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hl
  have hn : (x::(q++a::p)).Nodup :=
    (List.nodup_append_comm (l₁:=a::p) (l₂:=x::q)).mp hc.simple
  have hh : (x::(q++a::p)).length = (a::(p++x::q)).length := by simp;omega
  refine ⟨q++a::p,⟨hn,hh.symm ▸ hc.long,fun e he => hc.edges _ ((spin _ _ _ _ _).mpr he)⟩,
    hh ▸ hm,?_,?_⟩
  · exact hx.imp (spin _ _ _ _ _).mp (spin _ _ _ _ _).mp
  · exact hy.imp (spin _ _ _ _ _).mp (spin _ _ _ _ _).mp

end
end EightCycle

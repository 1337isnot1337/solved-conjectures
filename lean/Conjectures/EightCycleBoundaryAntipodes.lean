import Conjectures.EightCycleBoundaryFar

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

variable {X : Type} {H : SimpleGraph X} {L : A → X} {P : B → X}

theorem View.coherent (v : View H S L P) (o : Ordinary H) : Coherent S := by
  intro x hx y hy ne none
  obtain ⟨b,hb⟩ := active_iff.mp hx
  obtain ⟨c,hc⟩ := active_iff.mp hy
  have sx : live H (L x) := ⟨P b,(v.iff _ _).mpr hb⟩
  have sy : live H (L y) := ⟨P c,(v.iff _ _).mpr hc⟩
  obtain ⟨i,j,k,l,m,n,cir⟩ := opposite_cycle o sx sy (v.far ne none)
  have edges := cir.edges
  simp [steps] at edges
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := edges
  obtain ⟨i,rfl⟩ := v.left a₁
  obtain ⟨j,rfl⟩ := v.right a₂
  obtain ⟨k,rfl⟩ := v.left a₃
  obtain ⟨l,rfl⟩ := v.left a₅
  obtain ⟨m,rfl⟩ := v.right a₆
  obtain ⟨n,rfl⟩ := v.left a₇
  have h := cir.simple
  simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true] at h
  have distinct : j ≠ m := fun e => h.2.2.1.2.2.2.1 (congrArg L e)
  have xj : x ≠ j := fun e => h.1.2.1 (congrArg L e)
  have xm : x ≠ m := fun e => h.1.2.2.2.2.2.1 (congrArg L e)
  have jy : j ≠ y := fun e => h.2.2.1.2.1 (congrArg L e)
  have ym : y ≠ m := fun e => h.2.2.2.2.1.2.1 (congrArg L e)
  have ik : i ≠ k := fun e => h.2.1.2.1 (congrArg P e)
  have ln : l ≠ n := fun e => h.2.2.2.2.2.1.2.1 (congrArg P e)
  have in' : i ≠ n := fun e => h.2.1.2.2.2.2.2.1 (congrArg P e)
  have kl : k ≠ l := fun e => h.2.2.2.1.2.1 (congrArg P e)
  have p := (v.iff _ _).mp a₁
  have q := (v.iff _ _).mp a₂.symm
  have r := (v.iff _ _).mp a₃
  have s := (v.iff _ _).mp a₄.symm
  have t := (v.iff _ _).mp a₅
  have u := (v.iff _ _).mp a₆.symm
  have f := (v.iff _ _).mp a₇
  have g := (v.iff _ _).mp a₈.symm
  exact ⟨j,m,distinct,⟨xj.symm,jy,i,k,ik,p,q,r,s⟩,⟨xm.symm,ym.symm,n,l,ln.symm,g,f,u,t⟩,
    ⟨xj,xm,i,n,in',q,p,g,f⟩,⟨jy.symm,ym,k,l,kl,r,s,t,u⟩⟩

end
end EightCycle.Boundary

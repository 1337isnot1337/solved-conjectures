import Conjectures.UlamOddLink

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo
variable [DecidableEq V] {T : Finset V} {i : ℕ}

def Petals (A : System V) (T : Finset V) (h : ℕ) :=
  ∃ M ⊆ around A T, Matching M ∧ h ≤ M.card

def Available (A : System V) (i h : ℕ) :=
  ∃ T : Finset V, T.card = i ∧ Petals A T h

def sizes (A : System V) (r h : ℕ) := (range r).filter fun i => Available A i h

theorem mem_sizes : i ∈ sizes A r h ↔ i < r ∧ Available A i h := by simp [sizes]

theorem share (a : Uniform r A) (b : Uniform r B)
    (ha : i ∈ sizes A r h) (hb : i ∈ sizes B r h) : Hit A B h := by
  obtain ⟨l,T,t,F,f,x,u⟩ := mem_sizes.mp ha
  obtain ⟨_,U,v,G,g,y,w⟩ := mem_sizes.mp hb
  have p : 0 < r-i := by omega
  have fa := a.around T
  have gb := b.around U
  rw [t] at fa
  rw [v] at gb
  exact restore (t.trans v.symm) (hit_match p (fun e he => fa e (f he))
    (fun e he => gb e (g he)) f g x y u w)

theorem missing_sharp (a : Uniform r A) (l : T.card < r) (no : ¬ Petals A T h) :
    ∃ C : Finset V, C.card ≤ r*(h-1) ∧ Disjoint C T ∧
      ∀ e ∈ A, T ⊆ e → ∃ x ∈ C, x ∈ e := by
  obtain ⟨M,sub,mat,top⟩ := maximum_matching (around A T)
  have small : M.card < h := lt_of_not_ge (fun e => no ⟨M,sub,mat,e⟩)
  refine ⟨supp M,?_,?_,?_⟩
  · have size := support_bound (fun e he => a.around T e (sub he))
    rw [mul_comm r]
    exact size.trans (Nat.mul_le_mul (show M.card ≤ h-1 by omega) (Nat.sub_le _ _))
  · apply disjoint_left.mpr
    intro x hx h
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (mem_around.mp (sub he)).1 hx h
  intro e he ht
  have hm : e \ T ∈ around A T := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ht⟩,rfl⟩
  have pos : 0 < (e \ T).card := by rw [card_sdiff_of_subset ht,a e he]; omega
  obtain ⟨x,hx,u⟩ := matching_cover sub mat top hm (card_pos.mp pos)
  exact ⟨x,u,(mem_sdiff.mp hx).1⟩

theorem missing (a : Uniform r A) (l : T.card < r) (no : ¬ Petals A T h) :
    ∃ C : Finset V, C.card ≤ r*h ∧ Disjoint C T ∧
      ∀ e ∈ A, T ⊆ e → ∃ x ∈ C, x ∈ e := by
  obtain ⟨C,b,q⟩ := missing_sharp a l no
  exact ⟨C,b.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)),q⟩

end
end Ulam.Odd

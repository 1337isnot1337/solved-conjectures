import Conjectures.UlamLinkPiece

/-! Successive centre choices. A step uses only the new centre among C and avoids every previously exposed vertex. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}


variable {C S : Finset V} {b : ℝ}

def free (A : System V) (C : Finset V) (F : System V) (x : V) :=
  avoid A (supp F ∪ C.erase x)

def picked (A B : System V) (C : Finset V) (b : ℝ) (S : Finset V) :=
  ∃ F ⊆ A, ∃ p, Carries p F B ∧ b*S.card ≤ F.card ∧
    ∀ x ∈ C, x ∉ S → x ∉ supp F

theorem extend (a : Triple A) (fresh : x ∉ S)
    (sub : F ⊆ A) (hp : Carries p F B)
    (size : b*S.card ≤ F.card) (away : ∀ v ∈ C, v ∉ S → v ∉ supp F)
    (more : Hit (free A C F x) (avoid B ((supp F).map p.toEmbedding)) b) :
    picked A B C b (insert x S) := by
  obtain ⟨G,gs,q,hq,count⟩ := more
  have avoidF : G ⊆ avoid A (supp F) := by
    intro e he
    obtain ⟨ea,d⟩ := mem_avoid.mp (gs he)
    exact mem_avoid.mpr ⟨ea,d.mono_right subset_union_left⟩
  obtain ⟨r,into⟩ := merge hp avoidF hq
  refine ⟨F ∪ G,union_subset sub (avoidF.trans (avoid_sub _ _)),r,into,?_,?_⟩
  · rw [card_union_of_disjoint (separate a sub avoidF), card_insert_of_notMem fresh]
    push_cast
    linarith
  intro v hv nv mem
  obtain ⟨ne,out⟩ := not_or.mp (mt mem_insert.mpr nv)
  obtain ⟨e,he,hv'⟩ := mem_biUnion.mp mem
  rcases mem_union.mp he with f | g
  · exact away _ hv out (cover f hv')
  exact disjoint_left.mp (mem_avoid.mp (gs g)).2 hv'
    (mem_union_right _ (mem_erase.mpr ⟨ne,hv⟩))

theorem stopped (a : Triple A) (B : System V) (C : Finset V) (b : ℝ) :
    ∃ S ⊆ C, ∃ F ⊆ A, ∃ p, Carries p F B ∧ b*S.card ≤ F.card ∧
    ∀ x ∈ C, x ∉ S → x ∉ supp F ∧
      ∀ y, ¬ Hit (link (free A C F x) x) (link (avoid B ((supp F).map p.toEmbedding)) y) b := by
  let L := C.powerset.filter (picked A B C b)
  have pos : L.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),∅,empty_subset _,Equiv.refl _,?_,?_,?_⟩⟩
    · simp [Carries]
    · simp
    simp [supp]
  obtain ⟨S,hs,best⟩ := exists_max_image L Finset.card pos
  obtain ⟨sc,F,sub,p,hp,size,away⟩ := mem_filter.mp hs
  refine ⟨S,mem_powerset.mp sc,F,sub,p,hp,size,?_⟩
  intro x hx fresh
  refine ⟨away x hx fresh,?_⟩
  intro y hy
  have good := extend a fresh sub hp size away hy.lift
  have impossible := best _ (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp sc)),good⟩)
  rw [card_insert_of_notMem fresh] at impossible
  omega

end
end Ulam.Duo

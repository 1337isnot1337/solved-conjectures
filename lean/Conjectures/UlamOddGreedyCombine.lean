import Conjectures.UlamOddGreedyRow

namespace Ulam.Odd.Align.Greedy
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {Q R : System (Fin n)}
    {Y W T U B : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
    {F : Fin n → System (Fin n)} {f g : Fin n → Fin n} {y w : Fin n}
    {P : Batch (Fin n)}

theorem merge {A : Batch (Fin n)} (p : Within Q R l T W P g f)
    (q : Within Q R l T W A g f)
    (rows : ∀ i ∈ P, ∀ j ∈ A, Disjoint (i.1.image g) (j.1.image g))
    (images : ∀ j ∈ A, CleanAt T j.2 f)
    (labels : ∀ i ∈ P, ∀ j ∈ A, Disjoint (l (output g f i)) (l (output g f j))) :
    Within Q R l T W (P ∪ A) g f := by
  have never (i) (hi : i ∈ P) (x) (hx : x ∈ i.1) (j) (hj : j ∈ A) (y) (hy : y ∈ j.1)
      (e : g x = g y) : False :=
    disjoint_left.mp (rows i hi j hj) (mem_image_of_mem g hx) (mem_image.mpr ⟨y,hy,e.symm⟩)
  constructor
  · constructor
    · exact fun i hi => (mem_union.mp hi).elim (p.src i) (q.src i)
    · exact fun i hi => (mem_union.mp hi).elim (p.left i) (q.left i)
    · exact fun i hi => (mem_union.mp hi).elim (p.hit i) (q.hit i)
    · exact fun i hi => (mem_union.mp hi).elim (p.right i) (q.right i)
    · intro i hi x hx j hj y hy e
      rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
      · exact p.centers _ a _ hx _ b _ hy e
      · exact (never _ a _ hx _ b _ hy e).elim
      · exact (never _ b _ hy _ a _ hx e.symm).elim
      exact q.centers _ a _ hx _ b _ hy e
    · intro i hi x hx j hj y hy e
      rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
      · exact p.cols _ a _ hx _ b _ hy e
      · exact (images j b _ hy _ (p.cols_in _ a hx) e.symm).symm
      · exact images i a _ hx _ (p.cols_in _ b hy) e
      exact q.cols _ a _ hx _ b _ hy e
    intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact p.sep a b ne
    · exact labels _ a _ b
    · exact (labels _ b _ a).symm
    exact q.sep a b ne
  · exact fun i hi => (mem_union.mp hi).elim (p.head i) (q.head i)
  exact fun i hi => (mem_union.mp hi).elim (p.cols_in i) (q.cols_in i)

theorem Within.update (p : Within Q R l T W P g f) (fresh : y ∉ W) (w : Fin n) :
    Within Q R l T (insert y W) P (Function.update g y w) f := by
  have same (i) (hi : i ∈ P) (x) (hx : x ∈ i.1) : Function.update g y w x = g x := by
    obtain ⟨v,hv,h⟩ := p.head _ hi
    rw [h,mem_singleton] at hx
    exact update_of_ne (fun e : x = y => fresh ((hx.symm.trans e) ▸ hv)) _ _
  have im (i) (hi : i ∈ P) : i.1.image (Function.update g y w) = i.1.image g :=
    image_congr (same i hi)
  have eq (i) (hi : i ∈ P) : output (Function.update g y w) f i = output g f i := by
    rw [output,im _ hi,output]
  refine ⟨⟨p.src,p.left,?_,?_,?_,p.cols,?_⟩,?_,p.cols_in⟩
  · intro i hi
    rw [eq _ hi]
    exact p.hit i hi
  · intro i hi
    rw [im _ hi]
    exact p.right i hi
  · intro i hi x hx j hj v hv e
    rw [same _ hi _ hx,same _ hj _ hv] at e
    exact p.centers _ hi _ hx _ hj _ hv e
  · intro i hi j hj ne
    change Disjoint (l (output _ _ _)) (l (output _ _ _))
    rw [eq i hi,eq j hj]
    exact p.sep hi hj ne
  intro i hi
  obtain ⟨v,hv,b⟩ := p.head i hi
  exact ⟨v,mem_insert_of_mem hv,b⟩

end
end Ulam.Odd.Align.Greedy

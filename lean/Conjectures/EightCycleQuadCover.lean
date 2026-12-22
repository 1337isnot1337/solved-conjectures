import Conjectures.EightCycleQuadRoute

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

theorem last_far (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (p : (b,x,c) ∈ fourPaths S a z) :
    z ∈ farSet S a := by
  obtain ⟨bc,xa,xz,ab,xb,xc,zc⟩ := four_iff.mp p
  change b ≠ c at bc
  change x ≠ a at xa
  change x ≠ z at xz
  have no : ¬ R a c := fun e => bc (u.two xa (sub xb) (sub ab) (sub xc) e)
  refine far_iff.mpr ⟨⟨c,zc⟩,fun e => no (e ▸ sub zc),?_⟩
  rintro ⟨d,ad,zd⟩
  exact xz (u.three no (sub ab) (sub xb) (sub xc) (sub ad) (sub zd) (sub zc)).2

def pathEdges (R : A → B → Prop) (a : A) (b : B) (z : A) : Finset (A × B) :=
  let p := step R b z
  {(a,b),(p.1,b),(p.1,p.2),(z,p.2)}

theorem pathEdges_card (R : A → B → Prop) (a : A) (b : B) (z : A) :
    (pathEdges R a b z).card ≤ 4 := by
  unfold pathEdges
  dsimp only
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))

def cover (R S : A → B → Prop) (a : A) :=
  (links S a ×ˢ farSet S a).biUnion (fun p => pathEdges R a p.1 p.2)

theorem Closed.cover_path (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (p : (b,x,c) ∈ fourPaths S a z) :
    {(a,b),(x,b),(x,c),(z,c)} ⊆ cover R S a := by
  have hz := last_far u sub p
  obtain ⟨_,_,_,ab,xb,xc,zc⟩ := four_iff.mp p
  have no : ¬R z b := fun h => (far_iff.mp hz).2.2
    ⟨b,ab,g.full u sub zc ab h⟩
  have eq : Quad.step R b z = (x,c) := step_eq u no (sub xb) (sub xc) (sub zc)
  intro e he
  refine mem_biUnion.mpr ⟨(b,z),mem_product.mpr ⟨link_iff.mpr ab,hz⟩,?_⟩
  change e ∈ pathEdges R a b z
  rwa [pathEdges,eq]

theorem Closed.cover_branch (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (ab : S a b)
    (xa : x ≠ a) (xb : S x b) (bc : b ≠ c) (xc : S x c) :
    {(a,b),(x,b),(x,c)} ⊆ cover R S a := by
  obtain ⟨z,zx,zc⟩ := g.col xc
  have m : (b,x,c) ∈ fourPaths S a z :=
    four_iff.mpr ⟨bc,xa,zx.symm,ab,xb,xc,zc⟩
  refine Subset.trans ?_ (g.cover_path u sub m)
  simp [subset_iff]

theorem Closed.cover_first (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (ab : S a b)
    (xa : x ≠ a) (xb : S x b) :
    {(a,b),(x,b)} ⊆ cover R S a := by
  obtain ⟨c,cb,xc⟩ := g.row xb
  refine Subset.trans ?_ (g.cover_branch u sub ab xa xb cb.symm xc)
  simp [subset_iff]

end
end EightCycle.Quad

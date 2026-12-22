import Conjectures.Erdos1032UpperDefault
import Conjectures.Erdos1032UpperPalette

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}


def dirty (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n)
    (x : Fin n) : Finset (ID n) :=
  (G.neighborFinset x).biUnion fun y => I.filter fun i => f i x = f i y

theorem dirty_size (e : Errors G I f) (x : Fin n) : (dirty G I f x).card ≤ 2*n := by
  have bound (y) (hy : y ∈ G.neighborFinset x) := e x y ((G.mem_neighborFinset x y).mp hy)
  refine card_biUnion_le.trans ((sum_le_sum bound).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2 (at_most _)

theorem branch_drop (h : Preferred G I f p k) (full : (palette I f x).card = 3)
    {b : Fin 3} (ne : b ≠ p x) :
    mass (fiber I f x b \ dirty G I f x) f + k ≤ mass I f := by
  refine (Nat.add_le_add le_rfl (h _ full b ne)).trans ?_
  apply mass_drop (sdiff_subset.trans (filter_subset _ _))
  intro y hy
  obtain ⟨adj,mem⟩ := mem_filter.mp hy
  refine ⟨b,mem,?_⟩
  intro hb
  obtain ⟨i,m,q⟩ := mem_image.mp hb
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  obtain ⟨w,t⟩ := mem_filter.mp u
  exact v (mem_biUnion.mpr ⟨y,adj,mem_filter.mpr ⟨w,t.trans q.symm⟩⟩)

theorem branch_bound {B : ℕ} (e : Errors G I f) (h : Preferred G I f p k)
    (s : Seed I f p J)
    (ih : ∀ U ⊆ I, mass U f + k ≤ mass I f → U.card ≤ B) :
    (I \ J).card ≤ 2*n+3*B := by
  rcases s with rfl|⟨x,full,rfl⟩
  · simp
  let A := (univ : Finset (Fin 3)).erase (p x)
  let U (b : Fin 3) := fiber I f x b \ dirty G I f x
  have sub : I \ fiber I f x (p x) ⊆ dirty G I f x ∪ A.biUnion U := by
    intro i hi
    obtain ⟨m,bad⟩ := mem_sdiff.mp hi
    by_cases t : i ∈ dirty G I f x
    · exact mem_union_left _ t
    have out : f i x ≠ p x := fun eq => bad (mem_filter.mpr ⟨m,eq⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨f i x,mem_erase.mpr ⟨out,mem_univ _⟩,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,rfl⟩,t⟩⟩)
  have small (b) (hb : b ∈ A) : (U b).card ≤ B :=
    ih _ (sdiff_subset.trans (filter_subset _ _)) (branch_drop h full (mem_erase.mp hb).1)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (dirty_size e x) (card_biUnion_le.trans ((sum_le_sum small).trans ?_))))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (at_most _)

theorem cover_bound {B : ℕ} (e : Errors G I f) (big : 3*(4*n+2) < I.card)
    (no : ¬G.Colorable 3) (ok : ∀ x, p x ∈ palette I f x) (h : Preferred G I f p k)
    (ih : ∀ U ⊆ I, mass U f + k ≤ mass I f → U.card ≤ B) :
    I.card ≤ 4*n+2+(2*n+3*B)+(2*n+3*B) := by
  obtain ⟨J,j,K,t,small⟩ := seed_pair e big no ok
  have sub : I ⊆ ((J ∩ K) ∪ (I \ J)) ∪ (I \ K) := by
    intro i m
    by_cases l : i ∈ K
    · refine mem_union_left _ ?_
      by_cases r : i ∈ J
      · exact mem_union_left _ (mem_inter.mpr ⟨r,l⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨m,r⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,l⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add small (branch_bound e h j ih)))
      (branch_bound e h t ih)))
end
end Erdos1032.Upper

import Conjectures.ErdosFaudreeOrdmanFourSquareBoard

/-! Opposite pairs are complementary doubletons. The order within
each side and the order of the two sides may be chosen freely. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

abbrev Sees (i j : Face) := meet (masks 4) i j

theorem sees_iff {i j : Face} : Sees i j ↔ (i ∩ j).Nonempty := by
  simp only [Sees,meet,masks,mem_filter,mem_univ,true_and,Finset.Nonempty,mem_inter]

structure Opp (i j : Face) : Prop where
  size : i.card = 2
  size' : j.card = 2
  apart : ¬ Sees i j

variable {i j k : Face} {Y : Face → Face → ℝ} {x : Face → ℝ}

theorem Opp.symm (a : Opp i j) : Opp j i :=
  ⟨a.size',a.size,fun h => a.apart (meet_symm h)⟩

theorem Opp.compl (a : Opp i j) : iᶜ = j := by
  have ss : j ⊆ iᶜ := by
    intro z hz
    exact mem_compl.mpr fun h => a.apart (sees_iff.mpr ⟨z,mem_inter.mpr ⟨h,hz⟩⟩)
  exact (eq_of_subset_of_card_le ss (by simp [card_compl,a.size,a.size'])).symm

theorem Opp.hit (a : Opp i j) (nz : k ≠ ∅) : Sees k i ∨ Sees k j := by
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr nz
  by_cases h : z ∈ i
  · exact .inl (sees_iff.mpr ⟨z,mem_inter.mpr ⟨hz,h⟩⟩)
  rw [← a.compl]
  exact .inr (sees_iff.mpr ⟨z,mem_inter.mpr ⟨hz,mem_compl.mpr h⟩⟩)

theorem Opp.large (a : Opp i j) (big : 2 ≤ k.card) (ne : k ≠ j) : Sees k i := by
  by_contra no
  apply ne
  rw [← a.compl]
  refine eq_of_subset_of_card_le ?_ (by simpa [card_compl,a.size] using big)
  intro z hz
  exact mem_compl.mpr fun h => no (sees_iff.mpr ⟨z,mem_inter.mpr ⟨hz,h⟩⟩)

theorem Opp.only (a : Opp i j) (one : k.card = 1) (hit : Sees k i) : ¬ Sees k j := by
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  intro h
  simp only [sees_iff,Finset.Nonempty,mem_inter,mem_singleton,exists_eq_left] at hit h
  exact a.apart (sees_iff.mpr ⟨z,mem_inter.mpr ⟨hit,h⟩⟩)

structure Frame (Y : Face → Face → ℝ) (x : Face → ℝ) where
  a : Face
  b : Face
  c : Face
  d : Face
  ab : Opp a b
  cd : Opp c d
  ac : 527/1000 ≤ Y a c
  ad : 527/1000 ≤ Y a d
  bc : 527/1000 ≤ Y b c
  bd : 527/1000 ≤ Y b d
  pa : 0 < x a
  pb : 0 < x b
  pc : 0 < x c
  pd : 0 < x d

theorem frame (sq : Square x Y) : Nonempty (Frame Y x) := by
  have op : ∀ r ∈ range 3, (readMask (axis r 0)).card = 2 ∧
      (readMask (axis r 1)).card = 2 ∧
      ¬(readMask (axis r 0) ∩ readMask (axis r 1)).Nonempty := by decide +kernel
  have pair (r : ℕ) (hr : r ∈ range 3) :
      Opp (readMask (axis r 0)) (readMask (axis r 1)) :=
    ⟨(op r hr).1,(op r hr).2.1,mt sees_iff.mp (op r hr).2.2⟩
  obtain ⟨r,hr,h⟩ := sq
  have ac := h 0 (by decide)
  have ad := h 1 (by decide)
  have bc := h 2 (by decide)
  have bd := h 3 (by decide)
  exact ⟨⟨_,_,_,_,pair (first r) (by unfold first; split <;> decide),
    pair (second r) (by unfold second; split <;> decide),ac.2.2,ad.2.2,bc.2.2,bd.2.2,
    ac.1,bc.1,ac.2.1,ad.2.1⟩⟩

namespace Frame
variable (f : Frame Y x)

def inside (i : Face) := i = f.a ∨ i = f.b ∨ i = f.c ∨ i = f.d

def swapA : Frame Y x :=
  ⟨f.b,f.a,f.c,f.d,f.ab.symm,f.cd,f.bc,f.bd,f.ac,f.ad,f.pb,f.pa,f.pc,f.pd⟩

def swapB : Frame Y x :=
  ⟨f.a,f.b,f.d,f.c,f.ab,f.cd.symm,f.ad,f.ac,f.bd,f.bc,f.pa,f.pb,f.pd,f.pc⟩

def flip (h : Dual (masks 4) Y) : Frame Y x :=
  ⟨f.c,f.d,f.a,f.b,f.cd,f.ab,by rw [h.sym]; exact f.ac,by rw [h.sym]; exact f.bc,
    by rw [h.sym]; exact f.ad,by rw [h.sym]; exact f.bd,f.pc,f.pd,f.pa,f.pb⟩

theorem size (h : f.inside i) : i.card = 2 := by
  rcases h with rfl|rfl|rfl|rfl
  · exact f.ab.size
  · exact f.ab.size'
  · exact f.cd.size
  exact f.cd.size'

theorem active (h : f.inside i) : 0 < x i := by
  rcases h with rfl|rfl|rfl|rfl
  · exact f.pa
  · exact f.pb
  · exact f.pc
  exact f.pd

def board : Board :=
  ⟨diag Y f.a,diag Y f.b,diag Y f.c,diag Y f.d,Y f.a f.c,Y f.a f.d,Y f.b f.c,Y f.b f.d⟩

theorem good (h : Dual (masks 4) Y) : Good f.board :=
  ⟨edge h f.ac,edge h f.ad,edge h f.bc,edge h f.bd,
    le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _⟩

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle

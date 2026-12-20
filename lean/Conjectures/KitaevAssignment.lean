import Conjectures.KitaevOpenExtend
import Conjectures.KitaevOpenWord

/-!
# A single short visit

Start from the comparable pair itself. The insertion average pays for
each additional full visit, so no linear extension is required.
-/

namespace KitaevTours.OpenList
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D F : Costs V} {A : Finset V} {u v : V}

theorem comparable (H : Normalized G A D F) (hu : u ∉ A) (hv : v ∉ A)
    (ne : u ≠ v) (zero : F.c v u = 0) {k : ℕ} (budget : (univ \ A).card ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  let B := univ \ A
  let S := B.erase u
  have hbu : u ∈ B := mem_sdiff.mpr ⟨mem_univ _,hu⟩
  have hvs : v ∈ S := mem_erase.mpr ⟨ne.symm,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩
  have hus : u ∉ S := notMem_erase _ _
  have uniq : [u,v].Nodup := by simp [ne]
  have fresh (x : V) (hx : x ∈ S.erase v) : x ∉ [u,v] := by
    obtain ⟨nv,hx⟩ := mem_erase.mp hx
    simp [nv, (mem_erase.mp hx).1]
  have start : price G S F [u,v] = 0 := by simp [price,cost,step,hus,zero]
  have num : countIn S [u,v] = 1 := by simp [countIn,hus,hvs]
  obtain ⟨ys,uy,mem,_,card,small⟩ := fill_vertices (r:=1) H.graph
    (erase_subset v S) fresh uniq le_rfl (by omega)
  have cover (x : V) : x ∈ ys ↔ x ∉ A := by
    rw [mem,mem_erase,List.mem_cons,List.mem_singleton]
    by_cases e : x = u
    · simp [e,hu]
    by_cases e' : x = v
    · simp [e',hv]
    simp [S,B,e,e']
  have skip (y : V) (hy : y ∉ S) (ny : y ∉ A) (a : V) (ha : a ∈ A)
      (no : ¬G.Adj a y) (j : V) (e : G.Adj a j) : j ∈ S := by
    have eq : y = u := by
      by_contra h
      exact hy (mem_erase.mpr ⟨h,mem_sdiff.mpr ⟨mem_univ _,ny⟩⟩)
    have nj : j ∉ A := by
      intro hj
      have := H.between a ha j hj e.ne
      have := H.source a ha j e
      omega
    exact mem_erase.mpr ⟨fun h => no ((h.trans eq.symm) ▸ e),mem_sdiff.mpr ⟨mem_univ _,nj⟩⟩
  rw [card_erase_of_mem hvs,show S.card = B.card - 1 from card_erase_of_mem hbu] at card
  change B.card ≤ k at budget
  have large := card_pos.mpr (show S.Nonempty from ⟨v,hvs⟩)
  rw [show S.card = B.card - 1 from card_erase_of_mem hbu] at large
  have paid : price G S F ys + 2 ≤ k := by omega
  cases ys with
  | nil => exact (List.not_mem_nil ((cover u).mpr hu)).elim
  | cons x xs => exact short_word H skip x xs uy cover paid

end
end KitaevTours.OpenList

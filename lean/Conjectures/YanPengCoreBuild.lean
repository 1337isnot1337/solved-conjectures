import Conjectures.YanPengCoreFresh

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

variable {D : Finset (Finset (Fin t))} {d : Finset (Fin t) → Finset V}
  {p : Finset (Fin t)}

theorem Chosen.add (h : Chosen G φ D d) (hp : p ∉ D) (he : e ∈ G)
    (s : p.image φ ⊆ e) (fresh : Disjoint (e \ p.image φ) (univ.image φ ∪ D.biUnion d)) :
    Chosen G φ (insert p D) (Function.update d p e) := by
  have eq := fresh_image φ s subset_union_left fresh
  have off (j) (hj : j ∈ D) : Function.update d p e j = d j :=
    Function.update_of_ne (fun (a : j = p) => hp (a ▸ hj)) _ _
  have dis (j) (hj : j ∈ D) : Disjoint (e \ univ.image φ) (d j \ univ.image φ) := by
    refine fresh.mono ?_ ?_
    · exact sdiff_subset_sdiff Subset.rfl (image_mono φ (subset_univ _))
    exact fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,(mem_sdiff.mp hz).1⟩)
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ⟨he,eq⟩
    rw [off j hj]
    exact h.1 j hj
  intro i hi j hj ne
  simp only [Function.onFun]
  rcases mem_insert.mp hi with a|hi
  · subst i
    have m := (mem_insert.mp hj).resolve_left (Ne.symm ne)
    rw [Function.update_self,off j m]
    exact dis _ m
  rw [off i hi]
  rcases mem_insert.mp hj with b|hj
  · subst j
    rw [Function.update_self]
    exact (dis _ hi).symm
  rw [off j hj]
  exact h.2 hi hj ne

theorem Chosen.step (h : Chosen G φ D d) (u : IsUniform r G) (onU : On G U)
    (sub : D ⊆ missing F) (core : Core F G φ) {i j : Fin t} (ne : i ≠ j)
    (hp : ({i,j} : Finset _) ∉ D) (s : Strong r t U.card G (φ i) (φ j)) :
    ∃ d', Chosen G φ (insert {i,j} D) d' := by
  obtain ⟨e,m,g,z⟩ := strong_fresh u onU (core.1.ne ne) s _ (h.size u sub)
  exact ⟨_,h.add hp m (by simpa using g) (by simpa using z)⟩

end
end YanPengSparsePerfection.Turan

import Conjectures.PathPairEmbed

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {V P : Type} {G H : SimpleGraph V} [Fintype P] {x y : P → V}

theorem Routes.split_union (T : Finset P)
    (dis : Disjoint G.edgeSet H.edgeSet)
    (h : Routes G (fun i : ↥T => x i) (fun i : ↥T => y i))
    (k : Routes H (fun i : ↥(Tᶜ) => x i) (fun i : ↥(Tᶜ) => y i)) :
    Routes (G ⊔ H) x y := by
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨b,_,hb⟩ := k
  have get (i : P) : ∃ p : (G ⊔ H).Walk (x i) (y i),
      (∀ hi : i ∈ T, p.edges = (a ⟨i,hi⟩).edges) ∧
      (∀ hi : i ∈ Tᶜ, p.edges = (b ⟨i,hi⟩).edges) := by
    by_cases hi : i ∈ T
    · exact ⟨(a ⟨i,hi⟩).mapLe le_sup_left,fun _ => Walk.edges_mapLe_eq_edges _ _,
        fun he => False.elim (mem_compl.mp he hi)⟩
    exact ⟨(b ⟨i,mem_compl.mpr hi⟩).mapLe le_sup_right,fun he => False.elim (hi he),
      fun _ => Walk.edges_mapLe_eq_edges _ _⟩
  choose p left right using get
  apply Routes.of_walks p
  intro i j ne e hi hj
  have apart (u : ↥T) (v : ↥(Tᶜ)) (ea : e ∈ (a u).edges) (eb : e ∈ (b v).edges) : False :=
    Set.disjoint_left.mp dis ((a u).edges_subset_edgeSet ea) ((b v).edges_subset_edgeSet eb)
  by_cases u : i ∈ T
  · rw [left i u] at hi
    by_cases v : j ∈ T
    · rw [left j v] at hj
      exact ha _ _ (fun he => ne (congrArg Subtype.val he)) e hi hj
    rw [right j (mem_compl.mpr v)] at hj
    exact apart _ _ hi hj
  rw [right i (mem_compl.mpr u)] at hi
  by_cases v : j ∈ T
  · rw [left j v] at hj
    exact apart _ _ hj hi
  rw [right j (mem_compl.mpr v)] at hj
  exact hb _ _ (fun he => ne (congrArg Subtype.val he)) e hi hj

end
end PathPair

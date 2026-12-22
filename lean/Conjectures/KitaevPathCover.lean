import Conjectures.KitaevOrientation

namespace KitaevTours

variable {V : Type*} {G : SimpleGraph V}

private theorem chain_gain (u z : V) (vs rest : List V) (p : ℕ)
    (chain : List.IsChain G.Adj (u :: vs))
    (tail : ∀ v, rest.length ≤ edgeSteps G v z rest + p) :
    (vs ++ rest).length ≤ edgeSteps G u z (vs ++ rest) + p := by
  induction vs generalizing u with
  | nil => exact tail u
  | cons v vs ih =>
    obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp chain
    rw [List.cons_append, List.length_cons, edgeSteps, ite_eq_left he]
    have := ih v ht
    omega

/-- When paths are concatenated, at most one step per path can fail to
be an edge. This includes a possible failure on the closing step. -/
theorem edges_of_paths (paths : List (List V))
    (chains : ∀ path ∈ paths, List.IsChain G.Adj path) (u z : V) :
    paths.flatten.length ≤ edgeSteps G u z paths.flatten + paths.length := by
  induction paths generalizing u with
  | nil => simp
  | cons path paths ih =>
    have tail := fun v => ih (fun p hp => chains p (List.mem_cons_of_mem _ hp)) v
    rw [List.flatten_cons, List.length_cons]
    cases path with
    | nil =>
      rw [List.nil_append]
      have := tail u
      omega
    | cons v vs =>
      have h := chain_gain v z vs paths.flatten paths.length
        (chains _ (List.mem_cons_self ..)) tail
      rw [List.cons_append, List.length_cons, edgeSteps]
      omega

variable [DecidableEq V] [Fintype V] [Nontrivial V] {w : List V}

/-- A partition into p paths, allowing singletons, gives at most
⌊(n+p)/2⌋ copies of each letter in a uniform representation. -/
theorem Represents.path_cover (hw : Represents G w) (paths : List (List V))
    (chains : ∀ path ∈ paths, List.IsChain G.Adj path)
    (unique : paths.flatten.Nodup) (cover : ∀ v, v ∈ paths.flatten) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k ≤ (Fintype.card V + paths.length) / 2 ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  have hall : paths.flatten.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (cover v)
  have hn := List.toFinset_card_of_nodup unique
  rw [hall, Finset.card_univ] at hn
  cases hf : paths.flatten with
  | nil =>
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact (List.not_mem_nil (hf ▸ cover v)).elim
  | cons u vs =>
    have h := edges_of_paths paths chains u u
    rw [hf,edgeSteps,ite_eq_right (G.loopless.irrefl u)] at h
    rw [hf] at unique cover hn
    obtain ⟨k,out,hp,hb,hout⟩ := hw.tour u vs unique cover
    exact ⟨k,out,hp,by omega,hout⟩

end KitaevTours

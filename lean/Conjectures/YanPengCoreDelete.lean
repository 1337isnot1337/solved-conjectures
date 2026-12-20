import Conjectures.YanPengCoreDegree

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

variable {W Z : Finset V}

theorem restrict_sub (G : Graph V) (W : Finset V) : restrict G W ⊆ G :=
  filter_subset _ _

theorem restrict_restrict (G : Graph V) (s : W ⊆ U) :
    restrict (restrict G U) W = restrict G W := by
  ext e
  simp only [mem_restrict]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans s⟩,h.2⟩⟩

theorem restrict_eq (onU : On G U) : restrict G U = G :=
  filter_true_of_mem onU

omit [DecidableEq V] in
theorem partite_sub (p : Partite q G) (s : H ⊆ G) : Partite q H := by
  obtain ⟨c,m⟩ := p
  exact ⟨c,fun _ h => m _ (s h)⟩

theorem delete_size (onU : On G U) (W : Finset V) :
    G.card ≤ (restrict G W).card + ∑ x ∈ U \ W, degree G x := by
  have sub : G ⊆ restrict G W ∪ (U \ W).biUnion (star G) := by
    intro e h
    by_cases m : e ⊆ W
    · exact mem_union_left _ (mem_restrict.mpr ⟨h,m⟩)
    obtain ⟨x,hx,nx⟩ := not_subset.mp m
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨x,mem_sdiff.mpr ⟨onU _ h hx,nx⟩,mem_star.mpr ⟨h,hx⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_biUnion_le))

theorem delete_degree (u : IsUniform r G) (onU : On G U) (hx : x ∈ W) :
    degree G x ≤ degree (restrict G W) x + (U \ W).card * U.card^(r-2) := by
  have sub : star G x ⊆ star (restrict G W) x ∪ (U \ W).biUnion (pairStar G x) := by
    intro e h
    obtain ⟨m,p⟩ := mem_star.mp h
    by_cases s : e ⊆ W
    · exact mem_union_left _ (mem_star.mpr ⟨mem_restrict.mpr ⟨m,s⟩,p⟩)
    obtain ⟨y,hy,ny⟩ := not_subset.mp s
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨y,mem_sdiff.mpr ⟨onU _ m hy,ny⟩,mem_pairStar.mpr ⟨⟨m,p⟩,hy⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => U.card^(r-2)) ?_).trans ?_)
  · intro y hy
    exact pair_bound u onU (fun e => (mem_sdiff.mp hy).2 (e ▸ hx))
  rw [sum_const,smul_eq_mul]

theorem partite_free (p : Partite (t-1) G) (ht : 1 ≤ t) (F : Graph (Fin t)) :
    Free F G := by
  obtain ⟨c,h⟩ := p
  intro a
  obtain ⟨f,hf,all⟩ := a.covered
  have inj : Function.Injective (c ∘ f) := by
    intro i j eq
    by_contra ne
    obtain ⟨e,he,hi,hj⟩ := all i j ne
    exact ne (hf.1 (h e he hi hj eq))
  have no := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at no
  omega

end
end YanPengSparsePerfection.Turan

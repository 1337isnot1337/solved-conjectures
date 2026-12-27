import GPDegreePath

/-!
# Terminal sets built from several cliques

A distinguished vertex can meet several components of a disjoint union
of cliques. If one component is met partially and another is met at all,
the sink argument gives the size of the terminal set. For uniform
adjacencies and an induced three-vertex path in the terminal set,
first-entry distances give one more vertex if the complement is nonempty.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}

/-- A partial adjacency to C and any adjacency to a separate union of
cliques suffice for the sink argument. -/
theorem several_cliques {H C D : Finset V} {v c w : V}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U (univ \ H)) (hv : v ∈ H)
    (parts : ∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D)
    (vc : v ∉ C) (vd : v ∉ D) (dis : Disjoint C D)
    (cl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b)
    (dl : ¬ ContainsP3 U D)
    (sep : ∀ a ∈ C, ∀ b ∈ D, ¬ U a b)
    (hc : c ∈ C) (miss : ¬ U v c) (adj : ∃ u ∈ C, U v u)
    (hw : w ∈ D) (vw : U v w) : ∃ E, Orients U E ∧ score E = H.card := by
  apply cluster_cliques sym loopless path hv parts vc vd dis cl _ sep hc miss adj hw vw
  intro x hx y hy z hz xy yz ne
  by_contra gap
  exact dl ⟨x, hx, y, hy, z, hz, xy, yz, ne, gap⟩

/-- Ties place v last at a minimum and first at a maximum, so v is
never the middle of a directed two-edge path. Uniformity supplies the
shortcut when v is either endpoint. -/
private theorem cluster_entry_order (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) {H : Finset V} (v : V)
    (cl : ¬ ContainsP3 U (H.erase v))
    (uniform : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, U a b → U v a → U v b)
    (f : V → ℕ) (extreme : (∀ x ∈ H, f v ≤ f x) ∨ (∀ x ∈ H, f x ≤ f v)) :
    ∃ D, Orients U D ∧ TransitiveOn D H ∧
      ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x := by
  classical
  let low := ∀ x ∈ H, f v ≤ f x
  let k (x : V) := 3 * f x + (if x = v then if low then 0 else 2 else 1)
  obtain ⟨D, o, dec, short⟩ := key_order sym loopless k
  refine ⟨D, o, ?_, ?_⟩
  · intro a ha b hb c hc ab bc
    obtain ⟨ac, close⟩ := short _ _ _ ab bc
    have edge := (o a b).1 ab
    have next := (o b c).1 bc
    have bv : b ≠ v := by
      rintro rfl
      have av : a ≠ b := by rintro rfl; exact loopless a edge
      have cv : c ≠ b := by rintro rfl; exact loopless c next
      by_cases lo : low
      · have le := dec _ _ bc
        have := lo c hc
        simp [k, lo, cv] at le
        omega
      have le := dec _ _ ab
      have := extreme.resolve_left lo a ha
      simp [k, lo, av] at le
      omega
    have bh := mem_erase.mpr ⟨bv, hb⟩
    apply close
    by_cases av : a = v
    · subst a
      exact uniform b bh c (mem_erase.mpr ⟨ac.symm, hc⟩) next edge
    have ah := mem_erase.mpr ⟨av, ha⟩
    by_cases cv : c = v
    · subst c
      exact (sym v a).mp (uniform b bh a ah ((sym a b).mp edge) ((sym b v).mp next))
    by_contra gap
    exact cl ⟨a, ah, b, bh, c, mem_erase.mpr ⟨cv, hc⟩, edge, next, ac, gap⟩
  intro x _ y _ xy
  have le := dec _ _ xy
  unfold k at le
  split_ifs at le <;> omega

/-- A terminal union of cliques with a vertex v adjacent to whole
cliques admits its order plus one when it contains an induced path of
length two and the initial path is nonempty. Start at an outside
neighbour of v if possible. Otherwise v has infinite entry distance. -/
theorem entry_clusters (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {H : Finset V} (path : HasPath U (univ \ H)) (out : H ≠ univ)
    (v : V) (hv : v ∈ H) (p3 : ContainsP3 U H)
    (cl : ¬ ContainsP3 U (H.erase v))
    (uniform : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, U a b → U v a → U v b) :
    ∃ D, Orients U D ∧ score D = H.card + 1 := by
  obtain ⟨z, hz, extreme⟩ : ∃ z, z ∉ H ∧ (U z v ∨ ∀ u, u ∉ H → ¬ U u v) := by
    by_cases seen : ∃ z, z ∉ H ∧ U z v
    · obtain ⟨z, hz, zv⟩ := seen
      exact ⟨z, hz, .inl zv⟩
    obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
      by_contra! all
      exact out (eq_univ_of_forall all)
    exact ⟨z, hz, .inr (fun u hu uv => seen ⟨u, hu, uv⟩)⟩
  obtain ⟨D, state, high⟩ := entry_start sym loopless path z hz
    (fun f near far => cluster_entry_order sym loopless v cl uniform f
      (extreme.imp (near v hv) (far v hv)))
  obtain ⟨_, o, tr, _⟩ := cluster_entry_order sym loopless v cl uniform (fun _ => 0)
    (.inl (fun _ _ => le_rfl))
  have capacity : cap U H = H.card :=
    le_antisymm (capacity_le_card U H) (trans_bound o (Subset.refl H) tr)
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  rw [← capacity] at high ⊢
  exact cut_score U sym loopless H ha hb hc ab bc ac no state high

end GPInterval.Rank.Pair

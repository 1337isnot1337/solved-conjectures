import Conjectures.GyarfasNearlyBipartite.Routing

/-!
# Deleting vertices from a subdivision

If the parities of the paths of a subdivision are differences of vertex bits away from a set `D` of
branch vertices, deleting `D` leaves a bipartite graph. In a nearly bipartite subdivision an odd
closed walk gives such a set, namely its own vertices.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph Finset

variable {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}

/-- A proper colouring changes along a walk by the parity of its length. -/
theorem color_walk {c : V → ZMod 2} {u v : V} (p : G.Walk u v)
    (hc : ∀ x y, x ∈ p.support → y ∈ p.support → G.Adj x y → c x ≠ c y) :
    (p.length : ZMod 2) = c u + c v := by
  induction p with
  | nil => simp [CharTwo.add_self_eq_zero]
  | @cons u v w h p ih =>
    have h1 := hc u v (by simp) (by simp) h
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one,
      ih fun x y hx hy => hc x y (by simp [hx]) (by simp [hy])]
    have key : ∀ a b d : ZMod 2, a ≠ b → b + d + 1 = a + d := by decide
    exact key _ _ _ h1

theorem exists_getVert_of_mem_edges {u v x y : V} (p : G.Walk u v) (h : s(x, y) ∈ p.edges) :
    ∃ i < p.length, (p.getVert i = x ∧ p.getVert (i + 1) = y) ∨
      (p.getVert i = y ∧ p.getVert (i + 1) = x) := by
  induction p with
  | nil => simp at h
  | @cons u v w h' p ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · refine ⟨0, by simp, ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i + 1, by simpa using hi, by simpa using h⟩

/-- If path parities are differences of bits off `D`, deleting `D` leaves a bipartite graph. -/
theorem Subdivision.bipartiteOff [DecidableEq V] (S : Subdivision H G) (D : Finset W)
    (c : W → ZMod 2)
    (hc : ∀ {u v : W} (h : H.Adj u v), u ∉ D → v ∉ D →
      ((S.path h).length : ZMod 2) = c u + c v) :
    BipartiteOff G (D.image S.branch) := by
  classical
  rw [bipartiteOff_iff]
  -- Orient each edge, and measure from an end that is not deleted.
  let base : ∀ {u v : W}, H.Adj u v → ZMod 2 := fun {u v} h =>
    if u ∉ D then c u else c v + ((S.path h).length : ZMod 2)
  let Q : V → ZMod 2 → Prop := fun x t => ∃ (u v : W) (h : H.Adj u v) (i : ℕ),
    (s(u, v)).out = (u, v) ∧ i ≤ (S.path h).length ∧ (S.path h).getVert i = x ∧ t = base h + i
  let col : V → ZMod 2 := fun x => if h : ∃ w, x = S.branch w then c h.choose else
    if h : ∃ t, Q x t then h.choose else 0
  have hcolb : ∀ w, col (S.branch w) = c w := by
    intro w
    have h : ∃ w', S.branch w = S.branch w' := ⟨w, rfl⟩
    simp only [col, h, dite_true]
    rw [← S.branch_injective h.choose_spec]
  have hbase : ∀ {u v : W} (h : H.Adj u v), v ∉ D →
      base h + ((S.path h).length : ZMod 2) = c v := by
    intro u v h hv
    simp only [base]
    by_cases hu : u ∈ D
    · simp only [hu, not_true_eq_false, ite_false]
      have : ∀ a b : ZMod 2, a + b + b = a := by decide
      exact this _ _
    · simp only [hu, not_false_eq_true, ite_true]
      rw [hc h hu hv]
      have : ∀ a b : ZMod 2, a + (a + b) = b := by decide
      exact this _ _
  have hcol : ∀ {u v : W} (h : H.Adj u v), (s(u, v)).out = (u, v) →
      ∀ i ≤ (S.path h).length, (S.path h).getVert i ∉ D.image S.branch →
        col ((S.path h).getVert i) = base h + i := by
    intro u v h hout i hi hD
    have hsup : (S.path h).getVert i ∈ (S.path h).support := Walk.getVert_mem_support _ _
    by_cases hb : ∃ w, (S.path h).getVert i = S.branch w
    · obtain ⟨w, hw⟩ := hb
      rw [hw, hcolb]
      have hwD : w ∉ D := fun h' => hD (hw ▸ mem_image_of_mem _ h')
      rcases S.branch_mem h w (hw ▸ hsup) with rfl | rfl
      · have : i = 0 := (S.isPath h).getVert_injOn hi (Nat.zero_le _)
          (hw.trans (Walk.getVert_zero _).symm)
        subst this
        simp [base, hwD]
      · have : i = (S.path h).length := (S.isPath h).getVert_injOn hi (by simp)
          (hw.trans (Walk.getVert_length _).symm)
        subst this
        exact (hbase h hwD).symm
    · have hex : ∃ t, Q ((S.path h).getVert i) t := ⟨_, u, v, h, i, hout, hi, rfl, rfl⟩
      simp only [col, hb, hex, dite_false, dite_true]
      obtain ⟨u', v', h', j, hout', hj, hjx, ht⟩ := hex.choose_spec
      have hs : s(u, v) = s(u', v') := by
        by_contra hne
        exact hb (S.disjoint h h' hne _ hsup (hjx ▸ Walk.getVert_mem_support _ _))
      rw [hs, hout', Prod.mk.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      rw [ht, (S.isPath h).getVert_injOn hj hi hjx]
  refine ⟨col, fun x y hx hy hxy => ?_⟩
  obtain ⟨u, v, h, he⟩ := S.edge_cover hxy
  -- Use the chosen direction of this edge.
  obtain ⟨a, b, h', hout, he'⟩ : ∃ (a b : W) (h' : H.Adj a b), (s(a, b)).out = (a, b) ∧
      s(x, y) ∈ (S.path h').edges := by
    have h1 : s((s(u, v)).out.1, (s(u, v)).out.2) = s(u, v) := Quot.out_eq _
    rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨u, v, h, Prod.ext h2 h3, he⟩
    · refine ⟨v, u, h.symm, ?_, ?_⟩
      · rw [Sym2.eq_swap]; exact Prod.ext h2 h3
      · rw [S.path_symm h, Walk.edges_reverse, List.mem_reverse]; exact he
  obtain ⟨i, hi, h1⟩ := exists_getVert_of_mem_edges _ he'
  have key : ∀ t : ZMod 2, t ≠ t + 1 := by decide
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcol h' hout i hi.le hx, hcol h' hout (i + 1) hi hy, Nat.cast_succ, ← add_assoc]
    exact key _
  · rw [hcol h' hout i hi.le hy, hcol h' hout (i + 1) hi hx, Nat.cast_succ, ← add_assoc]
    exact (key _).symm

theorem Subdivision.deletableTo (S : Subdivision H G) {k : ℕ} (D : Finset W)
    (hD : D.card ≤ k) (c : W → ZMod 2)
    (hc : ∀ {u v : W} (h : H.Adj u v), u ∉ D → v ∉ D →
      ((S.path h).length : ZMod 2) = c u + c v) : DeletableTo G k := by
  classical
  exact ⟨_, card_image_le.trans hD, S.bipartiteOff D c hc⟩

/-- In a nearly bipartite subdivision of `H`, the vertices of a closed walk of `H` with odd lift
meet all odd cycles. -/
theorem Subdivision.deletableTo_of_odd (S : Subdivision H G) (hG : NearlyBipartite G) {u : W}
    (p : H.Walk u u) (hp : Odd (S.lift p).length) : DeletableTo G p.length := by
  classical
  obtain ⟨c, hc⟩ := bipartiteOff_iff.1 (hG.bipartiteOff_support _ hp)
  have hnil : ¬p.Nil := by
    intro h
    cases h
    simp [Routing.lift] at hp
  have hmem : ∀ x, x ∈ p.support.tail.toFinset ↔ x ∈ p.support := by
    intro x
    rw [List.mem_toFinset]
    refine ⟨List.mem_of_mem_tail, fun h => ?_⟩
    rw [← Walk.cons_tail_support, List.mem_cons] at h
    rcases h with rfl | h
    · exact Walk.end_mem_tail_support hnil
    · exact h
  refine S.deletableTo p.support.tail.toFinset ((List.toFinset_card_le _).trans (by simp))
    (fun w => c (S.branch w)) fun {a b} h ha hb => ?_
  rw [hmem] at ha hb
  refine color_walk _ ?_
  have hoff : ∀ x ∈ (S.path h).support, x ∉ (S.lift p).support.toFinset := by
    intro x hx hx'
    have hx1 : x ∈ (S.lift (Walk.cons h .nil)).support := by
      rw [Routing.lift, Walk.mem_support_append_iff]; exact Or.inl hx
    obtain ⟨w, rfl, h1, h2⟩ := S.lift_disjoint (Walk.cons h .nil) p (by
      intro e he he'
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      subst he
      exact ha (p.fst_mem_support_of_mem_edges he')) hx1 (List.mem_toFinset.1 hx')
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1
    rcases h1 with rfl | rfl
    · exact ha h2
    · exact hb h2
  exact fun x y hx hy hxy => hc x y (hoff x hx) (hoff y hy) hxy

end GyarfasNearlyBipartite

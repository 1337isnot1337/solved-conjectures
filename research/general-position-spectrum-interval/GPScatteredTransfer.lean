import GPPairTransfer

/-!
# Transfer when one component occupies two path segments

The path on B ends at q after q is appended. The fixed orientation F
on A needs no spanning path. At the target s + c(B), if no maximum
selection on A extends to the sink p, the singleton path q suffices.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U F : Arcs V}
    {A B : Finset V} {q p : V} {r : V → ℕ} {t : ℕ}

/-- Put all of B into the terminal part. The source path is just q. -/
private theorem singleton_cut (base : Cut U (insert q B) ∅ A q p r) (qb : q ∉ B) :
    Cut U {q} B A q p (fun _ => 0) := by
  have sub : ({q} : Finset V) ⊆ insert q B := singleton_subset_iff.mpr (mem_insert_self ..)
  have path : PathOrder U {q} (fun _ => 0) := by
    constructor
    · simp
    · simp
    · simp
    simp
  refine ⟨base.sym, base.loopless, path, mem_singleton_self _, by simp,
    disjoint_singleton_left.mpr qb, disjoint_of_subset_left sub base.aw,
    disjoint_of_subset_left (subset_insert ..) base.aw, fun h => base.qa (sub h),
    fun h => base.qa (mem_insert_of_mem h), base.qw, ?_, ?_, ?_⟩
  · intro v
    simpa only [mem_insert, mem_singleton, notMem_empty, false_or, or_assoc] using base.cover v
  · intro u hu v hv uv
    exact qb ((base.gate u (mem_insert_of_mem hu) v hv uv) ▸ hu)
  exact fun _ hu _ _ _ => mem_singleton.mp hu

variable [Fintype V]

/-- When adjoining p as a sink fails for every maximum selection on
A, counting p together with A never exceeds the original score. -/
private theorem no_extension_score (base : Cut U (insert q B) ∅ A q p r)
    (qb : q ∉ B) (right : ContainsP3 U B) (o : Orients U F)
    (no : ¬ ∃ T ⊆ A, General (restricted F A) T ∧ T.card = scoreOn F A ∧
      General (sideWithSink U F A p) (insert p T)) :
    ∃ D, Orients U D ∧ score D = scoreOn F A + cap U B := by
  let t := scoreOn F A + cap U B
  have cut := singleton_cut base qb
  obtain ⟨M, mb, anchored, mc⟩ := anchored_max o p B
  rw [anchored_ordinary o cut.qb] at mc
  obtain ⟨T, ta, g, tc⟩ := scoreOn_max F A
  obtain ⟨D, st, high⟩ := realize cut o ta g (mb.trans (subset_insert ..)) anchored
    (fun h => (cut.qb (mb h)).elim) ∅ (.inl rfl)
  have hi : t ≤ score D := by simpa only [t, card_empty, zero_add, tc, mc] using high
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := right
  obtain ⟨k, inj, small⟩ := excluding_order U base.sym base.loopless B ha hb hc ab bc ac gap
  by_contra miss
  obtain ⟨E, S, state, gen, big, tr, fw⟩ :=
    force cut st hi (fun E oe h => miss ⟨E,oe,h⟩) (subset_insert p B) k inj
  have sb := small _ inter_subset_right E state.o tr fw
  obtain ⟨_, ga, ext, _⟩ := parts cut state gen
  have sa := scoreOn_bound F A _ inter_subset_right ga
  let R := (S ∩ A) ∪ (S ∩ B)
  have split : S ⊆ insert q (insert p R) := by
    intro x hx
    rcases cut.cover x with eq | xb | xa | rfl
    · exact mem_insert.mpr (.inl (mem_singleton.mp eq))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx,xb⟩)))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx,xa⟩)))
    exact mem_insert_of_mem (mem_insert_self ..)
  have total : R.card ≤ (S ∩ A).card + (S ∩ B).card := card_union_le _ _
  unfold t at big
  by_cases ps : p ∈ S
  · have strict := lt_of_le_of_ne sa (fun eq => no ⟨_, inter_subset_right, ga, eq, ext ps⟩)
    have := (card_le_card split).trans (card_insert_le q _)
    have := card_insert_le p R
    omega
  have sub : S ⊆ insert q R := by
    intro x hx
    exact mem_insert.mpr ((mem_insert.mp (split hx)).imp_right fun (h : x ∈ insert p R) =>
      (mem_insert.mp h).resolve_left (fun e => ps (e ▸ hx)))
  have := (card_le_card sub).trans (card_insert_le q _)
  omega

omit [Fintype V] in
private theorem pair_ok (D : Arcs V) (x y : V) : General D {x,y} := by
  intro a ha b hb c hc ab bc ac
  simp only [mem_insert, mem_singleton] at ha hb hc
  grind

/-- Transfer from an arbitrary fixed side with an extra equality case
at the upper target. When all vertices are reachable, score two on the
fixed side is also allowed. -/
theorem scattered_transfer (base : Cut U (insert q B) ∅ A q p r)
    (adj : ∃ x ∈ insert q B, U x p) (qb : q ∉ B) (right : ContainsP3 U B)
    (o : Orients U F) (lo : scoreOn F A + 2 ≤ t) (hi : t ≤ scoreOn F A + cap U B)
    (lower : 2 ≤ scoreOn F A)
    (avoids : ∀ T ⊆ A, (∀ x ∈ T, ∀ n, ¬ Walk (sideWithSource U F A q) n q x) →
      T.card + 3 ≤ scoreOn F A ∨ (T.card + 2 ≤ scoreOn F A ∧ t = scoreOn F A + cap U B) ∨
      T = ∅) : ∃ D, Orients U D ∧ score D = t := by
  let bonus := ∃ T ⊆ A, General (restricted F A) T ∧ T.card = scoreOn F A ∧
    General (sideWithSink U F A p) (insert p T)
  by_cases special : t = scoreOn F A + cap U B ∧ ¬ bonus
  · rw [special.1]
    exact no_extension_score base qb right o special.2
  obtain ⟨e, small, status⟩ : ∃ e : ℕ, e ≤ 1 ∧ (e = 1 ↔ bonus) := by
    by_cases h : bonus
    · exact ⟨1, le_rfl, iff_of_true rfl h⟩
    exact ⟨0, Nat.zero_le _, iff_of_false Nat.zero_ne_one h⟩
  refine transfer base adj (e := e) ⟨o, small, status, ?_⟩ t lo (by rwa [erase_insert qb])
  intro T sub _ avoid
  rcases avoids T sub avoid with strict | ⟨weak, top⟩ | rfl
  · exact ⟨by omega, fun _ => by omega⟩
  · have pos := status.mpr (by_contra fun h => special ⟨top,h⟩)
    exact ⟨by omega, fun _ => by omega⟩
  rw [card_empty]
  refine ⟨by omega, fun eq => ?_⟩
  obtain ⟨S, sub, _, sz⟩ := scoreOn_max F A
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  exact ⟨{x}, singleton_subset_iff.mpr (sub hx), by simp [General],
    by rw [card_singleton]; omega, pair_ok _ q x, pair_ok _ p x⟩

end GPInterval.Rank.Pair

import GPPairClique

/-! # Transitive orientations across the first crossing of two ends -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {C D : Finset V} {a b y : V}

private theorem one_sink (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U C) (a : V) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert a C) ∧ ∀ u ∈ insert a C, ¬ E a u :=
  two_orientation (C := C) (D := ∅) sym loopless (fun _ => by simp) cl
    (by simp) (by simp)

omit [Fintype V] in
/-- Reverse the first transitive orientation. The only possible crossing
then goes from a source to a sink, so no two-step path uses it. -/
private theorem join_sinks (sym : ∀ u v, U u v ↔ U v u) {A B : Finset V}
    (dis : Disjoint A B) (sep : ∀ x ∈ A, ∀ z ∈ B, U x z → x = a ∧ z = b)
    (first : ∃ E, Orients U E ∧ TransitiveOn E A ∧ ∀ u ∈ A, ¬ E a u)
    (second : ∃ E, Orients U E ∧ TransitiveOn E B ∧ ∀ u ∈ B, ¬ E b u) :
    ∃ E, Orients U E ∧ TransitiveOn E (A ∪ B) := by
  obtain ⟨L, ol, tl, sl⟩ := first
  obtain ⟨R, or', tr, sr⟩ := second
  let E : Arcs V := fun u v =>
    if u ∈ A then (if v ∈ A then L v u else U u v) else v ∉ A ∧ R u v
  have o : Orients U E := by
    intro u v
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp only [E, hu, hv, ite_true]
      exact ⟨fun h => (sym v u).mp ((ol v u).1 h), (ol v u).2.1,
        fun h => ((ol u v).2.2 h).symm⟩
    · simp [E, hu, hv]
    · simp [E, hu, hv, sym u v]
    simpa [E, hu, hv] using or' u v
  refine ⟨E, o, ?_⟩
  intro u hu v hv w hw uv vw
  by_cases va : v ∈ A
  · have ua : u ∈ A := by
      by_contra no
      simp [E, va, no] at uv
    have vu : L v u := by simpa [E, ua, va] using uv
    have wa : w ∈ A := by
      by_contra no
      have wb := (mem_union.mp hw).resolve_left no
      have eq := (sep v va w wb ((o v w).1 vw)).1
      exact sl u ua (eq ▸ vu)
    have wv : L w v := by simpa [E, va, wa] using vw
    simpa [E, ua, wa] using tl w wa v va u ua wv vu
  have vb := (mem_union.mp hv).resolve_left va
  have wb : w ∈ B := (mem_union.mp hw).resolve_left fun wa => by simp [E, va, wa] at vw
  have wa := disjoint_left.mp dis.symm wb
  have next : R v w := by simpa [E, va, wa] using vw
  have ua : u ∉ A := by
    intro inside
    have eq := (sep u inside v vb ((o u v).1 uv)).2
    exact sr w wb (eq ▸ next)
  have ub := (mem_union.mp hu).resolve_left ua
  have prev : R u v := by simpa [E, ua, va] using uv
  simpa [E, ua, wa] using tr u ub v vb w wb prev next

omit [Fintype V] in
private theorem sole_pair (left : ∀ c ∈ C, ∀ d ∈ insert b D, ¬ U c d)
    (right : ∀ d ∈ D, ¬ U a d) :
    ∀ x ∈ insert a C, ∀ z ∈ insert b D, U x z → x = a ∧ z = b := by
  intro x hx z hz edge
  have xa := (mem_insert.mp hx).resolve_right fun h => left x h z hz edge
  exact ⟨xa, (mem_insert.mp hz).resolve_right fun h => right z h (xa ▸ edge)⟩

/-- The two cliques may have arbitrary adjacency to their respective
bridge endpoints. -/
theorem cross_bridge (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U C) (cr : Clique U D) (_ha : a ∉ C) (_hb : b ∉ D)
    (dis : Disjoint (insert a C) (insert b D))
    (left : ∀ c ∈ C, ∀ d ∈ insert b D, ¬ U c d)
    (right : ∀ d ∈ D, ¬ U a d) (_ab : U a b) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert a C ∪ insert b D) :=
  join_sinks sym dis (sole_pair left right)
    (one_sink sym loopless cl a) (one_sink sym loopless cr b)

/-- One extra vertex on the first side can have arbitrary neighbours
there, provided it misses the second side. -/
theorem cross_extra (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U C) (cr : Clique U D) (ha : a ∉ C) (_hb : b ∉ D)
    (dis : Disjoint (insert a C) (insert b D))
    (left : ∀ c ∈ C, ∀ d ∈ insert b D, ¬ U c d)
    (right : ∀ d ∈ D, ¬ U a d) (_ab : U a b)
    (hy : y ∉ insert a C ∪ insert b D) (miss : ∀ d ∈ insert b D, ¬ U y d) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert y (insert a C) ∪ insert b D) := by
  obtain ⟨yl, yr⟩ := not_or.mp (mt mem_union.mpr hy)
  obtain ⟨ya, yc⟩ := not_or.mp (mt mem_insert.mpr yl)
  refine join_sinks sym (disjoint_insert_left.mpr ⟨yr, dis⟩) ?_
    (clique_two_sink sym loopless cl y a yc ha ya) (one_sink sym loopless cr b)
  intro x hx z hz edge
  have old := (mem_insert.mp hx).resolve_left fun eq => miss z hz (eq ▸ edge)
  exact sole_pair left right x old z hz edge

/-- With both enlarged sides complete, y may have arbitrary neighbours
on the second side if it misses C. Direct edges from a, into b and from
D towards y. Inside D place neighbours of y before non-neighbours. -/
theorem cross_full_trans (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U (insert a C)) (cr : Clique U (insert b D)) (_ha : a ∉ C) (hb : b ∉ D)
    (dis : Disjoint (insert a C) (insert b D))
    (left : ∀ c ∈ C, ∀ d ∈ insert b D, ¬ U c d)
    (right : ∀ d ∈ D, ¬ U a d) (ab : U a b)
    (hy : y ∉ insert a C ∪ insert b D) (miss : ∀ c ∈ C, ¬ U c y) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert y (insert a C) ∪ insert b D) := by
  classical
  let H := insert y (insert a C) ∪ insert b D
  let f (v : V) := if v = a then 4 else if v = b then 0 else if v = y then 1
    else if U v y then 3 else 2
  have ba : b ≠ a := fun h => loopless b (h.symm ▸ ab)
  have ya : y ≠ a := fun h => hy (mem_union_left _ (mem_insert.mpr (.inl h)))
  have yb : y ≠ b := fun h => hy (mem_union_right _ (mem_insert.mpr (.inl h)))
  have fa : f a = 4 := by simp [f]
  have fb : f b = 0 := by simp [f, ba]
  have fy : f y = 1 := by simp [f, ya, yb]
  have top (v) (va : v ≠ a) : f v < 4 := by
    simp only [f, va, ite_false]
    split_ifs <;> decide
  have bottom (v) (vb : v ≠ b) : 0 < f v := by
    simp only [f, vb, ite_false]
    split_ifs <;> decide
  have middle (v) (vb : v ≠ b) (vy : v ≠ y) : 2 ≤ f v := by
    simp only [f, vb, vy, ite_false]
    split_ifs <;> decide
  have rank (v) (hv : v ∈ D) : 3 ≤ f v ↔ U v y := by
    have vb : v ≠ b := fun h => hb (h ▸ hv)
    have va : v ≠ a := fun h =>
      disjoint_left.mp dis (mem_insert.mpr (.inl h)) (mem_insert_of_mem hv)
    have vy : v ≠ y := fun h => hy (mem_union_right _ (mem_insert_of_mem (h ▸ hv)))
    by_cases near : U v y <;> simp [f, va, vb, vy, near]
  obtain ⟨E, o, key, chain⟩ := key_order sym loopless f
  refine ⟨E, o, ?_⟩
  intro u hu v hv w hw uv vw
  obtain ⟨ne, go⟩ := chain u v w uv vw
  apply go
  have first := (o u v).1 uv
  have last := (o v w).1 vw
  have before := key u v uv
  have after := key v w vw
  have diff : u ≠ v := fun h => loopless v (h ▸ first)
  have distinct : w ≠ v := fun h => loopless v (h ▸ last)
  rcases mem_union.mp hv with h | h
  · rcases mem_insert.mp h with rfl | h
    · have wb : w = b := by_contra fun no => by have := middle w no distinct; omega
      subst w
      rcases mem_union.mp hu with h | h
      · rcases mem_insert.mp ((mem_insert.mp h).resolve_left diff) with rfl | cu
        · exact ab
        exact (miss u cu first).elim
      exact cr u h b (mem_insert_self ..) ne
    rcases mem_insert.mp h with rfl | cv
    · have := top u diff
      omega
    have side (x) (hx : x ∈ H) (edge : U v x) : x ∈ insert a C := by
      have ny : x ≠ y := fun h => miss v cv (h ▸ edge)
      exact (mem_insert.mp ((mem_union.mp hx).resolve_right
        (fun xr => left _ cv _ xr edge))).resolve_left ny
    exact cl u (side u hu ((sym _ _).mp first)) w (side w hw last) ne
  rcases mem_insert.mp h with rfl | dv
  · have := bottom w distinct
    omega
  have side (x) (hx : x ∈ H) (edge : U x v) : x = y ∨ x ∈ insert b D := by
    rcases mem_union.mp hx with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact .inl rfl
      rcases mem_insert.mp h with rfl | cx
      · exact (right _ dv edge).elim
      exact (left _ cx _ (mem_insert_of_mem dv) edge).elim
    exact .inr h
  have low := middle v (fun h => hb (h ▸ dv))
    (fun h => hy (mem_union_right _ (mem_insert_of_mem (h ▸ dv))))
  have ur := (side u hu first).resolve_left fun h => by rw [h, fy] at before; omega
  rcases side w hw ((sym _ _).mp last) with rfl | wr
  · have du := (mem_insert.mp ur).resolve_left fun h => by rw [h, fb] at before; omega
    exact (rank u du).mp (((rank v dv).mpr last).trans before)
  exact cr u ur w wr ne

end GPInterval.Rank.Pair

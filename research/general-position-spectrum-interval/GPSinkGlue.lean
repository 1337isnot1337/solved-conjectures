import GPSinkGlueDefs

/-!
# Joining two orientations at a common sink

A walk that starts on one side stays there or ends at the sink. In
particular, the decision whether a maximum set can gain the sink depends
only on that side. Both sides must allow the extra vertex to gain a point.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [DecidableEq V] {U D E F : Arcs V} {A B S T : Finset V}
    {x y z : V} {n : ℕ}

omit [DecidableEq V] in
private theorem sink_source (edge : sideWithSink U D A z x y) : x ∈ A :=
  edge.elim (fun h => h.2.1) (fun h => h.1)

private theorem sink_target (edge : sideWithSink U D A z x y) : y ∈ insert z A :=
  mem_insert.mpr (edge.elim (fun h => .inr h.2.2) (fun h => .inl h.2.1))

omit [DecidableEq V] in
private theorem sink_edge (o : Orients U D) (edge : sideWithSink U D A z x y) : U x y := by
  rcases edge with h | ⟨_, rfl, e⟩
  · exact (o _ _).1 h.1
  exact e

omit [DecidableEq V] in
private theorem sink_asymm (o : Orients U D) (out : z ∉ A)
    (edge : sideWithSink U D A z x y) : ¬ sideWithSink U D A z y x := by
  intro opp
  have hx := sink_source edge
  have hy := sink_source opp
  rcases edge with h | ⟨_, rfl, _⟩
  · rcases opp with g | ⟨_, rfl, _⟩
    · exact (o _ _).2.1 h.1 g.1
    exact out hx
  exact out hy

private theorem sink_separate (dis : Disjoint A B) (out : z ∉ B)
    (edge : sideWithSink U D A z x y) : ¬ sideWithSink U E B z y x := by
  intro back
  have hy := sink_source back
  rcases mem_insert.mp (sink_target edge) with rfl | h
  · exact out hy
  exact disjoint_left.mp dis h hy

/-- The outgoing arcs on the enlarged side and incoming arcs on the
original side are determined independently of the opposite orientation. -/
private structure SinkSide (U D F : Arcs V) (A : Finset V) (z : V) : Prop where
  outgoing : ∀ x ∈ insert z A, ∀ y, F x y ↔ sideWithSink U D A z x y
  incoming : ∀ y ∈ A, ∀ x, F x y ↔ restricted D A x y

private theorem sink_side (dis : Disjoint A B) (az : z ∉ A) (bz : z ∉ B)
    (eq : ∀ x y, F x y ↔ sideWithSink U D A z x y ∨ sideWithSink U E B z x y) :
    SinkSide U D F A z := by
  constructor
  · intro x hx y
    rw [eq]
    refine or_iff_left ?_
    intro edge
    rcases mem_insert.mp hx with rfl | ha
    · exact bz (sink_source edge)
    exact disjoint_left.mp dis ha (sink_source edge)
  intro y hy x
  rw [eq]
  constructor
  · rintro (edge | edge)
    · rcases edge with h | ⟨_, rfl, _⟩
      · exact h
      exact (az hy).elim
    rcases mem_insert.mp (sink_target edge) with rfl | hb
    · exact (az hy).elim
    exact (disjoint_left.mp dis hy hb).elim
  exact fun h => .inl (.inl h)

private theorem SinkSide.walk_mem (s : SinkSide U D F A z)
    (hx : x ∈ insert z A) (w : Walk F n x y) : y ∈ insert z A := by
  induction n generalizing x with
  | zero => exact (show x = y from w) ▸ hx
  | succ n ih =>
    obtain ⟨v, e, rest⟩ := w
    exact ih (sink_target ((s.outgoing x hx v).mp e)) rest

private theorem SinkSide.walk_out (s : SinkSide U D F A z)
    (hx : x ∈ insert z A) : Walk F n x y ↔ Walk (sideWithSink U D A z) n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Walk, s.outgoing x hx]
    exact exists_congr fun v => and_congr_right fun e => ih (sink_target e)

private theorem SinkSide.walk_in (s : SinkSide U D F A z) (hy : y ∈ A) :
    Walk F n x y ↔ Walk (restricted D A) n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Walk, ih]
    refine exists_congr fun v => and_congr_left fun rest => s.incoming v ?_ x
    cases n with
    | zero => exact (show v = y from rest).symm ▸ hy
    | succ n =>
      obtain ⟨w, e, _⟩ := rest
      exact e.2.1

omit [DecidableEq V] in
private theorem general_of_walk_eq (eq : ∀ x ∈ S, ∀ y ∈ S, ∀ n,
    Walk D n x y ↔ Walk E n x y) : General D S ↔ General E S := by
  have same (x) (hx : x ∈ S) (y) (hy : y ∈ S) (v) (hv : v ∈ S) :
      Between D x y v ↔ Between E x y v := by
    simp only [Between, eq x hx y hy, eq y hy v hv, eq x hx v hv]
  constructor
  · exact fun h x hx y hy v hv a b c e => h x hx y hy v hv a b c ((same x hx y hy v hv).mpr e)
  exact fun h x hx y hy v hv a b c e => h x hx y hy v hv a b c ((same x hx y hy v hv).mp e)

private theorem SinkSide.general_out (s : SinkSide U D F A z) (sub : S ⊆ insert z A) :
    General F S ↔ General (sideWithSink U D A z) S :=
  general_of_walk_eq fun _ hx _ _ _ => s.walk_out (sub hx)

private theorem SinkSide.general_in (s : SinkSide U D F A z) (sub : S ⊆ A) :
    General F S ↔ General (restricted D A) S :=
  general_of_walk_eq fun _ _ _ hy _ => s.walk_in (sub hy)

omit [DecidableEq V] in
private theorem gen_subset (g : General D S) (sub : T ⊆ S) : General D T :=
  fun x hx y hy v hv => g x (sub hx) y (sub hy) v (sub hv)

private theorem SinkSide.part (s : SinkSide U D F A z) (g : General F S) :
    (S ∩ A).card ≤ scoreOn D A ∧
    (z ∈ S → (S ∩ A).card = scoreOn D A → sinkBonus U D A z) := by
  have sub : S ∩ A ⊆ A := inter_subset_right
  have internal := (s.general_in sub).mp (gen_subset g inter_subset_left)
  refine ⟨scoreOn_bound D A _ sub internal, fun hz eq => ⟨_, sub, eq, ?_⟩⟩
  exact (s.general_out (insert_subset_insert z sub)).mp
    (gen_subset g (insert_subset hz inter_subset_left))

private theorem side_selection {C : Finset V} (sub : T ⊆ B)
    (dis : Disjoint A B) (bz : z ∉ B) (hx : x ∈ (S ∪ T) ∪ C)
    (inside : x ∈ insert z A) : x ∈ S ∪ C := by
  rcases mem_union.mp hx with h | h
  · rcases mem_union.mp h with l | r
    · exact mem_union_left _ l
    rcases mem_insert.mp inside with rfl | left
    · exact (bz (sub r)).elim
    exact (disjoint_left.mp dis left (sub r)).elim
  exact mem_union_right _ h

private theorem merge_selections {C : Finset V} (l : SinkSide U D F A z)
    (r : SinkSide U E F B z) (dis : Disjoint A B) (az : z ∉ A) (bz : z ∉ B)
    (sa : S ⊆ A) (tb : T ⊆ B) (cz : C ⊆ {z})
    (gs : General F (S ∪ C)) (gt : General F (T ∪ C)) :
    General F ((S ∪ T) ∪ C) := by
  have sides (v) (hv : v ∈ (S ∪ T) ∪ C) : v ∈ insert z A ∨ v ∈ insert z B := by
    rcases mem_union.mp hv with h | h
    · exact (mem_union.mp h).imp (fun w => mem_insert_of_mem (sa w))
        (fun w => mem_insert_of_mem (tb w))
    exact .inl (mem_insert.mpr (.inl (mem_singleton.mp (cz h))))
  have left (v) (hv : v ∈ (S ∪ T) ∪ C) := side_selection tb dis bz hv
  have right (v) (hv : v ∈ (S ∪ T) ∪ C) :=
    side_selection sa dis.symm az (show v ∈ (T ∪ S) ∪ C by rwa [union_comm T S])
  rintro x hx y hy v hv xy yv xv ⟨m,n,p,q,short⟩
  rcases sides x hx with xa | xb
  · have ya := l.walk_mem xa p
    exact gs _ (left x hx xa) _ (left y hy ya) _ (left v hv (l.walk_mem ya q))
      xy yv xv ⟨m,n,p,q,short⟩
  have yb := r.walk_mem xb p
  exact gt _ (right x hx xb) _ (right y hy yb) _ (right v hv (r.walk_mem yb q))
    xy yv xv ⟨m,n,p,q,short⟩

open scoped Classical

omit [DecidableEq V] in
private theorem part_disjoint (dis : Disjoint A B) (sa : S ⊆ A) (tb : T ⊆ B) :
    Disjoint S T := dis.mono sa tb

variable [Fintype V]

private theorem total_score (l : SinkSide U D F A z) (r : SinkSide U E F B z)
    (dis : Disjoint A B) (cover : A ∪ B = univ.erase z) (az : z ∉ A) (bz : z ∉ B) :
    score F = scoreOn D A + scoreOn E B +
      if sinkBonus U D A z ∧ sinkBonus U E B z then 1 else 0 := by
  apply le_antisymm
  · obtain ⟨M, g, sc⟩ := score_max F
    obtain ⟨leA, moreA⟩ := l.part g
    obtain ⟨leB, moreB⟩ := r.part g
    have eq : (M ∩ A) ∪ (M ∩ B) = M.erase z := by
      rw [← inter_union_distrib_left, cover]
      ext x
      simp only [mem_inter, mem_erase, mem_univ, true_and, and_comm]
    have size := card_union_of_disjoint
      (part_disjoint dis (inter_subset_right : M ∩ A ⊆ A) (inter_subset_right : M ∩ B ⊆ B))
    rw [eq] at size
    by_cases hm : z ∈ M
    · have := card_erase_add_one hm
      split
      · omega
      next h => by_contra bad; exact h ⟨moreA hm (by omega), moreB hm (by omega)⟩
    rw [erase_eq_of_notMem hm] at size
    omega
  split
  · next h =>
      obtain ⟨⟨S, sa, cs, gs⟩, ⟨T, tb, ct, gt⟩⟩ := h
      have g := merge_selections (C := {z}) l r dis az bz sa tb (Subset.refl _)
        (by simpa using (l.general_out (insert_subset_insert z sa)).mpr gs)
        (by simpa using (r.general_out (insert_subset_insert z tb)).mpr gt)
      have miss : z ∉ S ∪ T := fun hz => (mem_union.mp hz).elim
        (fun h => az (sa h)) (fun h => bz (tb h))
      have bound := score_bound F _ g
      simpa [card_insert_of_notMem miss, card_union_of_disjoint (part_disjoint dis sa tb), cs, ct]
        using bound
  obtain ⟨S, sa, gs, cs⟩ := scoreOn_max D A
  obtain ⟨T, tb, gt, ct⟩ := scoreOn_max E B
  have g := merge_selections (C := ∅) l r dis az bz sa tb (empty_subset _)
    (by simpa using (l.general_in sa).mpr gs)
    (by simpa using (r.general_in tb).mpr gt)
  simpa [card_union_of_disjoint (part_disjoint dis sa tb), cs, ct] using score_bound F _ g

/-- Orient all contacts toward z. The bonus is the conjunction of two
independent tests on the given side orientations. -/
theorem sink_glue (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z : V) (A B : Finset V) (dis : Disjoint A B)
    (cover : A ∪ B = univ.erase z) (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ U a b)
    (D E : Arcs V) (o : Orients U D) (o' : Orients U E) :
    ∃ F, Orients U F ∧ score F = scoreOn D A + scoreOn E B +
      if sinkBonus U D A z ∧ sinkBonus U E B z then 1 else 0 := by
  let F : Arcs V := fun x y => sideWithSink U D A z x y ∨ sideWithSink U E B z x y
  have out : z ∉ A ∪ B := by rw [cover]; exact notMem_erase _ _
  have az : z ∉ A := fun h => out (mem_union_left _ h)
  have bz : z ∉ B := fun h => out (mem_union_right _ h)
  have sides (v) (ne : v ≠ z) : v ∈ A ∨ v ∈ B :=
    mem_union.mp (cover.symm ▸ mem_erase.mpr ⟨ne, mem_univ _⟩)
  have inward (v) (edge : U v z) : F v z := by
    rcases sides v (fun h => loopless z (h ▸ edge)) with h | h
    · exact .inl (.inr ⟨h, rfl, edge⟩)
    exact .inr (.inr ⟨h, rfl, edge⟩)
  have left : SinkSide U D F A z := sink_side dis az bz (fun _ _ => Iff.rfl)
  have right : SinkSide U E F B z := sink_side dis.symm bz az (fun _ _ => or_comm)
  refine ⟨F, ?_, total_score left right dis cover az bz⟩
  intro x y
  refine ⟨fun h => h.elim (sink_edge o) (sink_edge o'), ?_, ?_⟩
  · rintro (e | e) (b | b)
    · exact sink_asymm o az e b
    · exact sink_separate dis bz e b
    · exact sink_separate dis.symm az e b
    exact sink_asymm o' bz e b
  intro edge
  by_cases yz : y = z
  · subst y
    exact .inl (inward x edge)
  by_cases xz : x = z
  · subst x
    exact .inr (inward y ((sym z y).mp edge))
  rcases sides x xz with xa | xb <;> rcases sides y yz with ya | yb
  · exact ((o x y).2.2 edge).imp
      (fun h => .inl (.inl ⟨h, xa, ya⟩)) (fun h => .inl (.inl ⟨h, ya, xa⟩))
  · exact (sep x xa y yb edge).elim
  · exact (sep y ya x xb ((sym x y).mp edge)).elim
  exact ((o' x y).2.2 edge).imp
    (fun h => .inr (.inl ⟨h, xb, yb⟩)) (fun h => .inr (.inl ⟨h, yb, xb⟩))

end GPInterval.Rank

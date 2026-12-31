import GPModuleDefs

/-!
# Projecting a uniformly directed module cut

All arcs across the cut go from A to B. A walk from A to B can be
shortened by entering B at its target, since every contact sees all of B.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {A B S T : Finset V} {x y z b : V} {n : ℕ}

private theorem module_restrict (sub : S ⊆ A)
    (walk : ∀ x ∈ A, ∀ y ∈ A, ∀ n, Walk D n x y → Walk (restricted D A) n x y) :
    General D S ↔ General (restricted D A) S := by
  have lift {x y : V} {n : ℕ} : Walk (restricted D A) n x y → Walk D n x y :=
    lift_walk fun _ _ e => e.1
  constructor
  · rintro g x hx y hy z hz xy yz xz ⟨m, n, l, r, short⟩
    exact g x hx y hy z hz xy yz xz ⟨m, n, lift l, lift r,
      fun k hk w => short k hk (walk _ (sub hx) _ (sub hz) k w)⟩
  rintro g x hx y hy z hz xy yz xz ⟨m, n, l, r, short⟩
  exact g x hx y hy z hz xy yz xz ⟨m, n, walk _ (sub hx) _ (sub hy) m l,
    walk _ (sub hy) _ (sub hz) n r, fun k hk w => short k hk (lift w)⟩

private theorem sink_start (ne : x ≠ y) (w : Walk (sideWithSink U D A z) n x y) : x ∈ A := by
  cases n with
  | zero => exact (ne w).elim
  | succ n =>
    obtain ⟨_, e, _⟩ := w
    exact e.elim (fun h => h.2.1) (fun h => h.1)

variable [Fintype V] [DecidableEq V] (cut : ModuleCut U A B) (o : Orients U D)
    (into : ∀ a ∈ A, ∀ b ∈ B, U a b → D a b)
include cut o into

private theorem module_to_left (hy : y ∈ A) (w : Walk D n x y) :
    x ∈ A ∧ Walk (restricted D A) n x y := by
  induction n generalizing x with
  | zero => exact ⟨(show x = y from w).symm ▸ hy, w⟩
  | succ n ih =>
    obtain ⟨v, e, tail⟩ := w
    obtain ⟨hv, rest⟩ := ih tail
    have hx : x ∈ A := by
      refine (mem_union.mp (cut.cover.symm ▸ mem_univ x : x ∈ A ∪ B)).resolve_right fun hb => ?_
      exact (o x v).2.1 e (into v hv x hb ((cut.sym x v).mp ((o x v).1 e)))
    exact ⟨hx, v, ⟨e, hx, hv⟩, rest⟩

private theorem module_from_right (hx : x ∈ B) (w : Walk D n x y) :
    y ∈ B ∧ Walk (restricted D B) n x y := by
  induction n generalizing x with
  | zero => exact ⟨(show x = y from w) ▸ hx, w⟩
  | succ n ih =>
    obtain ⟨v, e, tail⟩ := w
    have hv : v ∈ B := by
      refine (mem_union.mp (cut.cover.symm ▸ mem_univ v : v ∈ A ∪ B)).resolve_left fun ha => ?_
      exact (o x v).2.1 e (into v ha x hx ((cut.sym x v).mp ((o x v).1 e)))
    obtain ⟨hy, rest⟩ := ih hv tail
    exact ⟨hy, v, ⟨e, hx, hv⟩, rest⟩

/-- For a selection contained in A, all relevant walks stay in A. -/
theorem module_left (sa : S ⊆ A) : General D S ↔ General (restricted D A) S :=
  module_restrict sa fun _ _ _ hy _ w => (module_to_left cut o into hy w).2

omit into in
/-- Stop at the first crossing and use the edge to the sink instead. -/
private theorem module_shorten (hz : z ∈ B) (hx : x ∈ A) (hb : b ∈ B) (w : Walk D n x b) :
    ∃ k ≤ n, Walk (sideWithSink U D A z) k x z := by
  induction n generalizing x with
  | zero => exact (disjoint_left.mp cut.dis hx ((show x = b from w).symm ▸ hb)).elim
  | succ n ih =>
    obtain ⟨v, e, tail⟩ := w
    rcases mem_union.mp (cut.cover.symm ▸ mem_univ v : v ∈ A ∪ B) with hv | hv
    · obtain ⟨k, hk, rest⟩ := ih hv tail
      exact ⟨k+1, Nat.succ_le_succ hk, v, .inl ⟨e, hx, hv⟩, rest⟩
    exact ⟨1, Nat.succ_pos _, z, .inr ⟨hx, rfl, (cut.hom x hx v hv z hz).mp ((o x v).1 e)⟩, rfl⟩

omit cut o [Fintype V] [DecidableEq V] in
private theorem module_lift (hz : z ∈ B) (w : Walk (sideWithSink U D A z) n x y) :
    Walk D n x y := by
  refine lift_walk ?_ w
  rintro a c (h | ⟨ha, rfl, e⟩)
  · exact h.1
  exact into a ha c hz e

omit o in
/-- Move the last arc of a walk to the sink to any specified vertex of B. -/
private theorem module_target (hz : z ∈ B) (hx : x ∈ A) (hb : b ∈ B)
    (w : Walk (sideWithSink U D A z) n x z) : Walk D n x b := by
  cases n with
  | zero => exact (disjoint_left.mp cut.dis hx ((show x = z from w).symm ▸ hz)).elim
  | succ n =>
    obtain ⟨a, pre, e⟩ := Two.last_arc w
    rcases e with h | ⟨ha, _, edge⟩
    · exact (disjoint_left.mp cut.dis h.2.2 hz).elim
    have ab := into a ha b hb ((cut.hom a ha z hz b hb).mp edge)
    exact Two.append (module_lift into hz pre) (show Walk D 1 a b from ⟨b, ab, rfl⟩)

/-- When T is nonempty, S ∪ T is in general position exactly when T is in
general position inside B and S ∪ {z} is in general position on the sink side.
The representative z can be any vertex of B. -/
theorem module_projection (hz : z ∈ B) (sa : S ⊆ A) (tb : T ⊆ B) (some : T.Nonempty) :
    General D (S ∪ T) ↔
      General (sideWithSink U D A z) (insert z S) ∧ General (restricted D B) T := by
  have left {x y : V} {k : ℕ} (hy : y ∈ A) (w : Walk D k x y) :
      Walk (sideWithSink U D A z) k x y :=
    lift_walk (fun _ _ e => .inl e) (module_to_left cut o into hy w).2
  have apart {a b : V} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
    fun e => disjoint_left.mp cut.dis ha (e.symm ▸ hb)
  constructor
  · intro g
    refine ⟨?_, (module_restrict tb (fun _ ha _ _ _ w =>
      (module_from_right cut o into ha w).2)).mp ?_⟩
    · rintro x hx y hy v hv xy yv xv ⟨m, n, l, r, short⟩
      have ax := sink_start xy l
      have ay := sink_start yv r
      have sx := (mem_insert.mp hx).resolve_left (apart ax hz)
      have sy := (mem_insert.mp hy).resolve_left (apart ay hz)
      have fail := g x (mem_union_left T sx) y (mem_union_left T sy)
      rcases mem_insert.mp hv with rfl | sv
      · obtain ⟨b, bt⟩ := some
        apply fail b (mem_union_right S bt) xy (apart ay (tb bt)) (apart ax (tb bt))
        refine ⟨m, n, module_lift into hz l, module_target cut into hz ay (tb bt) r, ?_⟩
        intro k hk w
        obtain ⟨j, hj, walk⟩ := module_shorten cut o hz ax (tb bt) w
        exact short j (hj.trans_lt hk) walk
      exact fail v (mem_union_left T sv) xy yv xv
        ⟨m, n, module_lift into hz l, module_lift into hz r, fun k hk w => short k hk (left (sa sv) w)⟩
    exact fun x hx y hy v hv =>
      g x (mem_union_right S hx) y (mem_union_right S hy) v (mem_union_right S hv)
  rintro ⟨g, h⟩ x hx y hy v hv xy yv xv ⟨m, n, l, r, short⟩
  have sel {u : V} (hu : u ∈ S ∪ T) (bu : u ∈ B) : u ∈ T :=
    (mem_union.mp hu).resolve_left fun su => disjoint_left.mp cut.dis (sa su) bu
  rcases mem_union.mp hx with sx | tx
  · have sy : y ∈ S := by
      refine (mem_union.mp hy).resolve_right fun ty => ?_
      have bv := (module_from_right cut o into (tb ty) r).1
      obtain ⟨j, hj, walk⟩ := module_shorten cut o hz (sa sx) (tb ty) l
      have pos : n ≠ 0 := by rintro rfl; exact yv r
      exact short j (by omega) (module_target cut into hz (sa sx) bv walk)
    have fail := g x (mem_insert_of_mem sx) y (mem_insert_of_mem sy)
    rcases mem_union.mp hv with sv | tv
    · exact fail v (mem_insert_of_mem sv) xy yv xv
        ⟨m, n, left (sa sy) l, left (sa sv) r, fun k hk w => short k hk (module_lift into hz w)⟩
    obtain ⟨j, hj, walk⟩ := module_shorten cut o hz (sa sy) (tb tv) r
    exact fail z (mem_insert_self _ _) xy (apart (sa sy) hz) (apart (sa sx) hz)
      ⟨m, j, left (sa sy) l, walk, fun k hk w =>
        short k (by omega) (module_target cut into hz (sa sx) (tb tv) w)⟩
  obtain ⟨by', l'⟩ := module_from_right cut o into (tb tx) l
  obtain ⟨bv, r'⟩ := module_from_right cut o into by' r
  exact h x tx y (sel hy by') v (sel hv bv) xy yv xv
    ⟨m, n, l', r', fun k hk w => short k hk (lift_walk (fun _ _ e => e.1) w)⟩

end GPInterval.Rank.Pair.Top

/-! ## Scores across a uniformly directed module cut -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
    {U D E : Arcs V} {A B : Finset V} {z : V}

/-- Keep the two prescribed internal orientations and direct every
crossing edge from A to B. -/
private theorem module_orientation (cut : ModuleCut U A B) (o : Orients U D) (e : Orients U E) :
    ∃ F, Orients U F ∧ (∀ a ∈ A, ∀ b ∈ B, U a b → F a b) ∧
      restricted F A = restricted D A ∧ restricted F B = restricted E B := by
  let F : Arcs V := fun x y =>
    if x ∈ A then (if y ∈ A then D x y else U x y) else (y ∉ A ∧ E x y)
  have miss {x : V} (h : x ∈ B) : x ∉ A := fun ha => disjoint_left.mp cut.dis ha h
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa [F, hx, hy] using o x y
    · simp [F, hx, hy]
    · simpa [F, hx, hy] using (cut.sym x y).mp
    simpa [F, hx, hy] using e x y
  · intro a ha b hb ab
    simpa [F, ha, miss hb] using ab
  · funext x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [restricted, F, hx, hy]
  funext x y
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · simp [restricted, F, miss hx, miss hy]
    simp [restricted, hy]
  simp [restricted, hx]

/-- A largest set either avoids B, or can be counted using a selection
in A compatible with the sink and a separate selection in B. -/
private theorem module_total {F : Arcs V} (cut : ModuleCut U A B) (hz : z ∈ B)
    (left : ∀ {S : Finset V}, S ⊆ A → (General F S ↔ General (restricted D A) S))
    (merge : ∀ {S T : Finset V}, S ⊆ A → T ⊆ B → T.Nonempty →
      (General F (S ∪ T) ↔ General (sideWithSink U D A z) (insert z S) ∧
        General (restricted E B) T)) :
    score F = max (scoreOn D A) (sinkScore U D A z + scoreOn E B) := by
  apply le_antisymm
  · obtain ⟨M, g, sc⟩ := score_max F
    have eq : (M ∩ A) ∪ (M ∩ B) = M := by
      rw [← inter_union_distrib_left, cut.cover, inter_univ]
    have sa : M ∩ A ⊆ A := inter_subset_right
    have tb : M ∩ B ⊆ B := inter_subset_right
    by_cases hit : (M ∩ B).Nonempty
    · obtain ⟨ga, gb⟩ := (merge sa tb hit).mp (by rwa [eq])
      rw [← sc, ← eq, card_union_of_disjoint (cut.dis.mono sa tb)]
      exact le_max_of_le_right (Nat.add_le_add (sinkScore_bound U D A z _ sa ga)
        (scoreOn_bound E B _ tb gb))
    rw [not_nonempty_iff_eq_empty.mp hit, union_empty] at eq
    rw [eq] at sa
    rw [← sc]
    exact le_max_of_le_left (scoreOn_bound D A _ sa ((left sa).mp g))
  apply max_le
  · obtain ⟨S, sa, g, size⟩ := scoreOn_max D A
    rw [← size]
    exact score_bound F S ((left sa).mpr g)
  obtain ⟨S, sa, gs, cs⟩ := sinkScore_max U D A z
  obtain ⟨T, tb, gt, ct⟩ := scoreOn_max E B
  have hit : T.Nonempty := by
    have one := scoreOn_bound E B {z} (singleton_subset_iff.mpr hz) (by simp [General])
    rw [card_singleton, ← ct] at one
    exact card_pos.mp one
  have lower := score_bound F _ ((merge sa tb hit).mpr ⟨gs, gt⟩)
  rwa [card_union_of_disjoint (cut.dis.mono sa tb), cs, ct] at lower

/-- For any orientation directing the cut into B, the score is the
larger of the two bounds obtained according to whether B is used. -/
theorem module_score (cut : ModuleCut U A B) (hz : z ∈ B) (o : Orients U D)
    (into : ∀ a ∈ A, ∀ b ∈ B, U a b → D a b) :
    score D = max (scoreOn D A) (sinkScore U D A z + scoreOn D B) :=
  module_total cut hz (fun sa => module_left cut o into sa)
    (fun sa tb hit => module_projection cut o into hz sa tb hit)

/-- Exact score of the orientation formed by directing the cut into the
module. For sets meeting the module, the projected sink is represented
by a maximum set in B and contributes no further vertex. -/
theorem module_glue (cut : ModuleCut U A B) (hz : z ∈ B) (o : Orients U D) (e : Orients U E) :
    ∃ F, Orients U F ∧ score F = max (scoreOn D A) (sinkScore U D A z + scoreOn E B) := by
  obtain ⟨F, f, into, da, eb⟩ := module_orientation cut o e
  refine ⟨F, f, module_total cut hz ?_ ?_⟩
  · intro S sa
    rw [← da]
    exact module_left cut f into sa
  intro S T sa tb hit
  have side : sideWithSink U F A z = sideWithSink U D A z := by
    unfold sideWithSink
    rw [da]
  rw [← side, ← eb]
  exact module_projection cut f into hz sa tb hit

end GPInterval.Rank.Pair.Top

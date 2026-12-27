import GPTwinDefs

/-!
# Two forced orders for a pair of selected vertices

Force the order off a fixed path, keeping its incoming arcs unchanged.
After making x a source, repeat with x protected as well. The order
places y last, so y is a sink even among unselected neighbours.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A B H K S : Finset V}
    {U D E : Arcs V} {x y : V} {s : V → ℕ} {t : ℕ}

/-- Sink moves in H preserve all arcs into a disjoint set K when no
arc from outside K enters K. Keep the full selected set, and force the
order on every arc within H whose tail is selected. -/
private theorem force_off (sym : ∀ u v, U u v ↔ U v u) (miss : Bip.Missing U t)
    (o : Orients U D) (hi : t ≤ score D)
    (closed : ∀ u v, v ∈ K → D u v → u ∈ K) (dis : Disjoint H K)
    (r : V → ℕ) (inj : ∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v) :
    ∃ E S, Orients U E ∧ (∀ u v, v ∈ K → (E u v ↔ D u v)) ∧
      General E S ∧ t < S.card ∧ ∀ a ∈ S ∩ H, ∀ b ∈ H, E a b → r a < r b := by
  let P (F : Arcs V) := Orients U F ∧ (∀ u v, v ∈ K → (F u v ↔ D u v)) ∧ t ≤ score F
  obtain ⟨E, ⟨oe, fixed, big⟩, best⟩ := extremal U sym H r inj P
    ⟨D, o, fun _ _ _ => Iff.rfl, hi⟩ (fun _ h => h.1)
  obtain ⟨S, g, size⟩ := score_max E
  have high : t < S.card := size.symm ▸ lt_of_le_of_ne big (miss E oe).symm
  refine ⟨E, S, oe, fixed, g, high, ?_⟩
  intro a ha b hb
  obtain ⟨hs, hh⟩ := mem_inter.mp ha
  obtain ⟨F, ofF, out, src, fresh⟩ := Track.make_source U (Bip.rev E) sym
    (Bip.orients_rev sym oe) a S (Bip.general_rev g) hs
  have same : Outside E (Bip.rev F) a := fun u v hu hv => out v u hv hu
  have keep (u v : V) (hv : v ∈ K) : Bip.rev F u v ↔ D u v := by
    have ak := disjoint_left.mp dis hh
    by_cases ua : u = a
    · subst u
      exact iff_of_false (src v) (fun e => ak (closed _ _ hv e))
    exact (same _ _ ua (fun h => ak (h ▸ hv))).symm.trans (fixed _ _ hv)
  have more : t ≤ score (Bip.rev F) := by
    have := score_bound (Bip.rev F) _ (Bip.general_rev fresh)
    have := card_erase_add_one hs
    omega
  have orient := Bip.orients_rev sym ofF
  exact best a hh (Bip.rev F) ⟨orient, keep, more⟩ same
    (fun u e => ((orient u a).2.2 e).resolve_right (src u)) b hb

omit [Fintype V] [DecidableEq V] in
private theorem source_enters (src : ∀ u, ¬ D u x)
    (bar : ∀ u v, v ∈ A → D u v → u = x ∨ u ∈ A)
    {a b : V} (hb : b ∈ A) {n : ℕ} (w : Walk D n a b) :
    a = x ∨ (a ∈ A ∧ Walk (restricted D A) n a b) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := w
    exact .inr ⟨hb, rfl⟩
  | succ n ih =>
    obtain ⟨c, e, rest⟩ := w
    rcases ih rest with rfl | ⟨hc, p⟩
    · exact (src _ e).elim
    rcases bar _ _ hc e with ax | ha
    · exact .inl ax
    exact .inr ⟨ha, c, ⟨e, ha, hc⟩, p⟩

omit [Fintype V] in
/-- No walk starting in A can enter the source. Thus between vertices
of A the ambient walks are precisely those of the restriction. -/
private theorem source_path_count (ord : PathOrder U A s) (hx : x ∉ A)
    (src : ∀ u, ¬ D u x) (bar : ∀ u v, v ∈ A → D u v → u = x ∨ u ∈ A)
    (rank : Ranked (restricted D A) A s A.card) (g : General D S) :
    (S ∩ A).card ≤ 2 := by
  have gen : General (restricted D A) (S ∩ A) := by
    rintro a ha b hb c hc ab bc ac ⟨i, j, p, q, shortest⟩
    have ax : a ≠ x := fun e => hx (e ▸ (mem_inter.mp ha).2)
    refine g a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1 ab bc ac
      ⟨i, j, lift_walk (fun _ _ e => e.1) p, lift_walk (fun _ _ e => e.1) q, ?_⟩
    intro n h w
    exact shortest n h ((source_enters src bar (mem_inter.mp hc).2 w).resolve_left ax).2
  refine rank_count _ _ s 1 gen ?_ ?_
  · intro a ha b hb c hc
    exact ranked_between _ _ _ _ rank (mem_inter.mp ha).2 (mem_inter.mp hb).2 (mem_inter.mp hc).2
  intro j
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ha, ea⟩ := mem_filter.mp ha
  obtain ⟨hb, eb⟩ := mem_filter.mp hb
  exact ord.inj a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 (ea.trans eb.symm)

private theorem forced_last (sym : ∀ u v, U u v ↔ U v u) (miss : Bip.Missing U t)
    (o : Orients U D) (hi : t ≤ score D)
    (closed : ∀ u v, v ∈ K → D u v → u ∈ K) (dis : Disjoint (insert y B) K)
    (yb : y ∉ B) (k : V → ℕ) (inj : ∀ u ∈ B, ∀ v ∈ B, k u = k v → u = v)
    (small : ∀ T ⊆ B, ∀ F, Orients U F → TransitiveOn F T →
      (∀ u ∈ T, ∀ v ∈ T, F u v → k u < k v) → T.card + 3 ≤ t) :
    ∃ E S, Orients U E ∧ (∀ u v, v ∈ K → (E u v ↔ D u v)) ∧
      General E S ∧ t < S.card ∧ (S ∩ B).card + 3 ≤ t ∧
      (y ∈ S → ∀ v ∈ B, ¬ E y v) := by
  let r (a : V) := if a = y then B.sup k + 1 else k a
  have agree (a : V) (ha : a ∈ B) : r a = k a := ite_eq_right (fun e : a = y => yb (e ▸ ha))
  have last (a : V) (ha : a ∈ B) : r a < r y := by
    rw [agree a ha, show r y = B.sup k + 1 from ite_eq_left rfl]
    exact Nat.lt_succ_of_le (le_sup ha)
  have inject : ∀ u ∈ insert y B, ∀ v ∈ insert y B, r u = r v → u = v := by
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl | ua <;> rcases mem_insert.mp hv with rfl | va
    · rfl
    · exact ((last _ va).ne e.symm).elim
    · exact ((last _ ua).ne e).elim
    rw [agree u ua, agree v va] at e
    exact inj u ua v va e
  obtain ⟨E, S, oe, keep, g, high, fwd⟩ :=
    force_off sym miss o hi closed dis r inject
  refine ⟨E, S, oe, keep, g, high, small _ inter_subset_right E oe ?_ ?_, ?_⟩
  · exact fun _ a _ b _ c => general_transitive oe g _ (inter_subset_left a) _
      (inter_subset_left b) _ (inter_subset_left c)
  · intro a ha b hb ab
    obtain ⟨hs, aB⟩ := mem_inter.mp ha
    have bB := (mem_inter.mp hb).2
    rw [← agree a aB, ← agree b bB]
    exact fwd a (mem_inter.mpr ⟨hs, mem_insert_of_mem aB⟩) b (mem_insert_of_mem bB) ab
  intro ys v hv yv
  exact (last v hv).not_gt
    (fwd y (mem_inter.mpr ⟨ys, mem_insert_self ..⟩) v (mem_insert_of_mem hv) yv)

private theorem both_selected (eq : B = ((univ \ A).erase x).erase y)
    (high : t < S.card) (left : (S ∩ A).card ≤ 2) (right : (S ∩ B).card + 3 ≤ t) :
    x ∈ S ∧ y ∈ S := by
  let T := (S ∩ A) ∪ (S ∩ B)
  have outside (v : V) (hv : v ∈ S) (no : v ∉ T) : v = x ∨ v = y := by
    by_cases va : v ∈ A
    · exact (no (mem_union_left _ (mem_inter.mpr ⟨hv, va⟩))).elim
    by_contra! h
    exact no (mem_union_right _ (mem_inter.mpr ⟨hv, by simp [eq, va, h.1, h.2]⟩))
  have many : T.card + 1 < S.card := by
    have bound : T.card ≤ (S ∩ A).card + (S ∩ B).card := card_union_le _ _
    omega
  have no (w : V) (sub : S ⊆ insert w T) : False :=
    many.not_ge ((card_le_card sub).trans (card_insert_le _ _))
  constructor
  · by_contra absent
    apply no y
    intro v hv
    by_cases h : v ∈ T
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl ((outside _ hv h).resolve_left (fun e => absent (e ▸ hv))))
  by_contra absent
  apply no x
  intro v hv
  by_cases h : v ∈ T
  · exact mem_insert_of_mem h
  exact mem_insert.mpr (.inl ((outside _ hv h).resolve_right (fun e => absent (e ▸ hv))))

/-- With capacity at least t off A but a forward transitive bound t−3
on B, every forced maximum set must select both x and y. The second
forcing keeps x a source and turns y into a sink. -/
theorem twin_force_pair (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (miss : Bip.Missing U t) (ord : PathOrder U A s) (hx : x ∉ A) (hy : y ∉ A)
    (xy : x ≠ y) (eq : B = ((univ \ A).erase x).erase y)
    (hi : t ≤ cap U (univ \ A)) (k : V → ℕ)
    (inj : ∀ u ∈ B, ∀ v ∈ B, k u = k v → u = v)
    (small : ∀ T ⊆ B, ∀ D, Orients U D → TransitiveOn D T →
      (∀ u ∈ T, ∀ v ∈ T, D u v → k u < k v) → T.card + 3 ≤ t) :
    ∃ D S, Orients U D ∧ (∀ v, ¬ D v x) ∧ (∀ v, ¬ D y v) ∧
      Ranked (restricted D A) A s A.card ∧ (∀ u v, v ∈ A → D u v → u = x ∨ u ∈ A) ∧
      General D S ∧ t < S.card ∧ x ∈ S ∧ y ∈ S ∧ (S ∩ A).card ≤ 2 := by
  have comp : univ \ (univ \ A) = A := Finset.sdiff_sdiff_eq_self (subset_univ _)
  have yb : y ∉ B := by simp [eq]
  have dis : Disjoint (insert y B) (insert x A) := by
    apply disjoint_left.mpr
    intro v hv
    rcases mem_insert.mp hv with rfl | hb
    · simp [xy.symm, hy]
    simp only [eq, mem_erase, mem_sdiff] at hb
    simp [hb.2.1, hb.2.2.2]
  obtain ⟨D, R, st, rank, _, size, gen⟩ := initial U sym loopless (univ \ A)
    (show PathOrder U (univ \ (univ \ A)) s by rwa [comp])
  rw [comp] at rank
  have big := hi.trans (size.symm.trans_le (score_bound D R gen))
  have closed (u v : V) (hv : v ∈ A) (e : D u v) := (rank.step u v hv e).1
  obtain ⟨E, S, oe, same, g, high, few, _⟩ :=
    forced_last sym miss st.o big closed (dis.mono_right (subset_insert x A)) yb k inj small
  have rankE : Ranked E A s A.card :=
    ⟨rank.lt, rank.onto, fun u hu v hv h => (same _ _ hv).mpr (rank.next u hu v hv h),
      fun u v hv e => rank.step u v hv ((same _ _ hv).mp e)⟩
  have state : Bip.State U (univ \ A) E :=
    ⟨oe, s, by rw [comp]; exact ord, by rw [comp]; exact rankE⟩
  have sub : S ∩ A ⊆ S \ (univ \ A) := by
    intro u h
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).1, fun ha => (mem_sdiff.mp ha).2 (mem_inter.mp h).2⟩
  have xS := (both_selected eq high ((card_le_card sub).trans (state.path_count g)) few).1
  obtain ⟨F, ofF, out, src, fresh⟩ := Track.make_source U E sym oe x S g xS
  have more : t ≤ score F := by
    have := score_bound F _ fresh
    have := card_erase_add_one xS
    omega
  have ne {v : V} (h : v ∈ A) : v ≠ x := fun e => hx (e ▸ h)
  have safe (u v : V) (hv : v ∈ insert x A) (e : F u v) : u ∈ insert x A := by
    rcases mem_insert.mp hv with rfl | va
    · exact (src _ e).elim
    by_cases ux : u = x
    · exact mem_insert.mpr (.inl ux)
    exact mem_insert_of_mem (rankE.step u v va ((out u v ux (ne va)).mpr e)).1
  obtain ⟨G, T, og, keep, general, large, rest, last⟩ :=
    forced_last sym miss ofF more safe dis yb k inj small
  have fixed (u v : V) (ua : u ∈ A) (va : v ∈ A) : G u v ↔ E u v :=
    (keep _ _ (mem_insert_of_mem va)).trans (out u v (ne ua) (ne va)).symm
  have source (u : V) (e : G u x) : False := src u ((keep _ _ (mem_insert_self ..)).mp e)
  have bar (u v : V) (va : v ∈ A) (e : G u v) : u = x ∨ u ∈ A :=
    mem_insert.mp (safe u v (mem_insert_of_mem va) ((keep _ _ (mem_insert_of_mem va)).mp e))
  have rG : Ranked (restricted G A) A s A.card := by
    refine ⟨rankE.lt, rankE.onto, ?_, ?_⟩
    · intro u ua v va h
      exact ⟨(fixed u v ua va).mpr (rankE.next u ua v va h), ua, va⟩
    intro u v va e
    exact rankE.step u v va ((fixed u v e.2.1 va).mp e.1)
  have left := source_path_count ord hx source bar rG general
  obtain ⟨xt, yt⟩ := both_selected eq large left rest
  refine ⟨G, T, og, source, ?_, rG, bar, general, large, xt, yt, left⟩
  intro v edge
  have vx : v ≠ x := fun e => source y (e ▸ edge)
  have vy : v ≠ y := fun e => (og y y).2.1 (e ▸ edge) (e ▸ edge)
  have va : v ∉ A := fun h => (bar _ _ h edge).elim xy.symm hy
  exact last yt v (by simp [eq, vx, vy, va]) edge

end GPInterval.Rank.Pair

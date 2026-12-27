import GPHamiltonianCut

/-!
# Moving a degree-two vertex onto an initial geodesic

Write the vertex set as A, x and B. The path on A starts at x's only
neighbour in A. An exclusion order on B forces x into a maximum set
if the target score is missing. Making x a source then extends the
geodesic, and the same order on B gives a contradiction.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V} {A B : Finset V}
    {x p q : V} {s : V → ℕ}

omit [Fintype V] in
/-- The new source can enter the old geodesic only at its first vertex. -/
private theorem prepend_source (ord : PathOrder U A s) (hp : p ∈ A) (first : s p = 0)
    (hx : x ∉ A) (adj : ∀ y ∈ A, U x y ↔ y = p)
    (rank : Ranked D A s A.card) (o : Orients U E) (same : Outside D E x)
    (src : ∀ v, ¬ E v x) :
    ∃ r, PathOrder U (insert x A) r ∧ Ranked E (insert x A) r (insert x A).card := by
  let r (u : V) := if u = x then 0 else s u + 1
  have zero : r x = 0 := ite_eq_left rfl
  have ne {u : V} (hu : u ∈ A) : u ≠ x := fun e => hx (e ▸ hu)
  have inc {u : V} (hu : u ∈ A) : r u = s u + 1 := ite_eq_right (ne hu)
  have size := card_insert_of_notMem hx
  have lt (u : V) (hu : u ∈ insert x A) : r u < (insert x A).card := by
    rcases mem_insert.mp hu with rfl | ha
    · omega
    rw [inc ha, size]
    exact Nat.succ_lt_succ (ord.lt u ha)
  have onto (j : ℕ) (hj : j < (insert x A).card) : ∃ u ∈ insert x A, r u = j := by
    cases j with
    | zero => exact ⟨x, mem_insert_self .., zero⟩
    | succ j =>
      obtain ⟨u, hu, e⟩ := ord.onto j (by omega)
      exact ⟨u, mem_insert_of_mem hu, by rw [inc hu, e]⟩
  have next (u : V) (hu : u ∈ insert x A) (v : V) (hv : v ∈ insert x A)
      (step : r u + 1 = r v) : E u v := by
    rcases mem_insert.mp hv with rfl | va
    · omega
    rw [inc va] at step
    rcases mem_insert.mp hu with rfl | ua
    · have eq := ord.inj v va p hp (by omega)
      exact ((o _ _).2.2 ((adj v va).mpr eq)).resolve_right (src v)
    rw [inc ua] at step
    exact (same _ _ (ne ua) (ne va)).mp (rank.next u ua v va (by omega))
  refine ⟨r, ⟨lt, onto, ?_, fun u hu v hv e => (o u v).1 (next u hu v hv e)⟩,
    lt, onto, next, ?_⟩
  · intro u hu v hv e
    rcases mem_insert.mp hu with rfl | ua <;> rcases mem_insert.mp hv with rfl | va
    · rfl
    · have := inc va
      omega
    · have := inc ua
      omega
    rw [inc ua, inc va] at e
    exact ord.inj u ua v va (Nat.succ.inj e)
  intro u v hv uv
  rcases mem_insert.mp hv with rfl | va
  · exact (src _ uv).elim
  by_cases e : u = x
  · subst u
    have vp := (adj v va).mp ((o x v).1 uv)
    exact ⟨mem_insert_self .., by rw [inc va, vp, first, zero]⟩
  obtain ⟨ua, le⟩ := rank.step u v va ((same _ _ e (ne va)).mpr uv)
  exact ⟨mem_insert_of_mem ua, by rw [inc ua, inc va]; omega⟩

/-- A sufficient condition involving only the capacity outside A and
the anchored capacity after deleting the prospective source x. -/
theorem gate_with_bound (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U A s) (hp : p ∈ A) (first : s p = 0) (hx : x ∉ A)
    (adj : ∀ y ∈ A, U x y ↔ y = p) (eq : B = (univ \ A).erase x)
    (hq : q ∈ B) (p3 : ContainsP3 U B) (gap : anchoredCap U q B < cap U (univ \ A)) :
    ∃ D, Orients U D ∧ score D = cap U (univ \ A) := by
  by_contra no
  have miss : Bip.Missing U (cap U (univ \ A)) := fun D o e => no ⟨D, o, e⟩
  obtain ⟨k, inj, small⟩ := leaf_order sym loopless hq p3
  have comp : univ \ (univ \ A) = A := Finset.sdiff_sdiff_eq_self (subset_univ _)
  obtain ⟨D, R, st, rank, _, size, gen⟩ := initial U sym loopless (univ \ A)
    (show PathOrder U (univ \ (univ \ A)) s by rwa [comp])
  rw [comp] at rank
  have hi := size.symm.trans_le (score_bound D R gen)
  -- With the fixed side empty, force the order only on B, retaining
  -- the path ranks and the full selected set.
  have := ord.lt p hp
  obtain ⟨a, ha, last⟩ := ord.onto (A.card - 1) (by omega)
  have cut : Cut U A B ∅ a x s := by
    refine ⟨sym, loopless, ord, ha, by omega, ?_, disjoint_empty_right _,
      disjoint_empty_right _, hx, by simp [eq], by simp, ?_, by simp, by simp⟩
    · rw [eq]
      exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (mem_of_mem_erase hb)).2 ha
    intro y
    by_cases ya : y ∈ A
    · exact .inl ya
    by_cases yx : y = x
    · exact .inr (.inr (.inr yx))
    exact .inr (.inl (by simp [eq, yx, ya]))
  have state : State U D A B ∅ a x s D := by
    refine ⟨st.o, rank, by simp, ?_, by simp⟩
    exact fun u hu v hv e => ((st.o u v).2.2 e).resolve_right
      (fun vu => hv (rank.step v u hu vu).1)
  obtain ⟨E, S, se, g, big, tr, fwd⟩ := force cut state hi miss (subset_insert x B) k inj
  have bound := small _ inter_subset_right E se.o tr fwd
  have xs : x ∈ S := by
    by_contra absent
    have path := (parts cut se g).1
    have sub : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
      intro y hy
      by_cases ya : y ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hy, ya⟩)
      have yx : y ≠ x := fun e => absent (e ▸ hy)
      exact mem_union_right _ (mem_inter.mpr ⟨hy, by simp [eq, yx, ya]⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  -- The source move loses at most one selected vertex. The enlarged
  -- geodesic leaves only B available for a second application of k.
  obtain ⟨F, ofF, same, src, fresh⟩ := Track.make_source U E sym se.o x S g xs
  have high : cap U (univ \ A) ≤ score F := by
    have := score_bound F _ fresh
    have := card_erase_add_one xs
    omega
  have sf : Bip.State U B F := by
    have rest : univ \ B = insert x A := by
      ext y
      by_cases yx : y = x <;> simp [eq, yx]
    refine ⟨ofF, ?_⟩
    rw [rest]
    exact prepend_source ord hp first hx adj se.rank ofF same src
  obtain ⟨T, sub, G, og, tg, fw, many⟩ := selected_order U sym B k inj sf high miss
  have := small T sub G og tg fw
  omega

/-- If x has exactly the two neighbours p and q, appending x to an
anchored transitive set in B supplies the required strict gain. -/
theorem degree_gate (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U A s) (hp : p ∈ A) (first : s p = 0)
    (hx : x ∉ A) (hq : q ∉ A) (qx : q ≠ x) (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (eq : B = (univ \ A).erase x) (p3 : ContainsP3 U B) :
    ∃ D, Orients U D ∧ score D = cap U (univ \ A) := by
  have qb : q ∈ B := by simp [eq, qx, hq]
  have only (y : V) (hy : y ∈ A) : U x y ↔ y = p := by
    have yq : y ≠ q := fun e => hq (e ▸ hy)
    simp [adj, yq]
  refine gate_with_bound sym loopless ord hp first hx only eq qb p3 ?_
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨M, sub, ⟨E, oe, tr, sink⟩, size⟩ := anchored_max o q B
  have incl : M ⊆ univ \ A := sub.trans (by rw [eq]; exact erase_subset _ _)
  have out : x ∉ M := fun h => (show x ∉ B by simp [eq]) (sub h)
  let R : Arcs V := fun u v => E v u
  have ro : Orients U R := fun u v =>
    ⟨fun e => (sym v u).mp ((oe v u).1 e), (oe v u).2.1, fun e => ((oe u v).2.2 e).symm⟩
  have rt : TransitiveOn R M := fun u hu v hv w hw uv vw => tr w hw v hv u hu vw uv
  have pred : ∀ u ∈ M, u ≠ x → ∀ v ∈ M, R u v → U v x → U u x := by
    intro u hu _ v hv uv vx
    have vp : v ≠ p := fun e => (mem_sdiff.mp (incl hv)).2 (e.symm ▸ hp)
    have vq := ((adj v).mp ((sym v x).mp vx)).resolve_left vp
    subst v
    exact (sink hv u hu uv).elim
  obtain ⟨F, ofF, tf, _, _⟩ := insert_sink sym loopless ro rt x pred
  have added : insert x M ⊆ univ \ A := insert_subset (mem_sdiff.mpr ⟨mem_univ _, hx⟩) incl
  have := trans_bound ofF added tf
  rw [card_insert_of_notMem out, size] at this
  exact this

end GPInterval.Rank.Pair

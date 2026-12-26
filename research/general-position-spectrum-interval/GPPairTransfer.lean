import GPPairForce
import GPPairCount
import GPPairLower
import GPPairOrder
import GPPairClique

/-!
# Transferring scores from one side of a separating pair

The path A ends at p. The second distinguished vertex q has some
neighbour on that path, which may be p. No adjacency of p and q is
required. Both the reachability condition and a clique on the fixed
side suffice for this transfer.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D F : Arcs V} {A B W : Finset V}
    {p q y : V} {r h : V → ℕ} {e l t : ℕ}

private def UniformAt (U : Arcs V) (q : V) (B : Finset V) : Prop :=
  (∀ x ∈ B, U x q) ∨ (∀ x ∈ B, ¬ U x q)

private theorem uniform_p3
    (out : q ∉ B) (cl : Clique U B) (no : ¬ ContainsP3 U (insert q B)) :
    UniformAt U q B := by
  by_cases all : ∀ x ∈ B, U x q
  · exact .inl all
  push Not at all
  obtain ⟨x, hx, miss⟩ := all
  refine .inr fun y hy edge => no ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy,
    q, mem_insert_self _ _, cl _ hx _ hy ?_, edge, ?_, miss⟩
  · exact fun eq => miss (eq.symm ▸ edge)
  exact fun eq => out (eq ▸ hx)

variable [Fintype V]

private theorem clique_block (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (out : q ∉ B) (cl : Clique U B) :
    Anchored U q B ∧ (UniformAt U q B → Anchored U q (insert q B)) := by
  obtain ⟨D, o, _, step⟩ := key_order sym loopless (fun _ => 0)
  have tr : TransitiveOn D B := by
    intro x hx y _ z hz xy yz
    obtain ⟨ne, fwd⟩ := step _ _ _ xy yz
    exact fwd (cl x hx z hz ne)
  refine ⟨⟨D, o, tr, fun h => (out h).elim⟩, fun same => ?_⟩
  obtain ⟨E, oe, te, _, sink⟩ := insert_sink sym loopless o tr q (by
    intro u hu _ v hv _ vq
    exact (same.resolve_right (fun h => h v hv vq)) u hu)
  exact ⟨E, oe, te, fun _ x _ => sink x⟩

private theorem initial_state (cut : Cut U A B W p q r) (side : Side U F W p q e) :
    ∃ D, State U F A B W p q r D ∧
      scoreOn F W + anchoredCap U q (region q e B) ≤ score D := by
  obtain ⟨M, sub, ok, size⟩ := anchored_max side.o q (region q e B)
  have ex : ∃ S ⊆ W, General (restricted F W) S ∧ S.card = scoreOn F W ∧
      (q ∈ M → General (sideWithSink U F W q) (insert q S)) := by
    by_cases h : q ∈ M
    · have small := side.small
      have pos : e ≠ 0 := by
        rintro rfl
        exact cut.qb (sub h)
      obtain ⟨S, sw, gp, sz, good⟩ := side.bonus.mp (by omega)
      exact ⟨S, sw, gp, sz, fun _ => good⟩
    obtain ⟨S, sw, gp, sz⟩ := scoreOn_max F W
    exact ⟨S, sw, gp, sz, fun x => (h x).elim⟩
  obtain ⟨S, sw, gp, sz, good⟩ := ex
  obtain ⟨D, st, big⟩ := realize cut side.o sw gp (sub.trans (region_sub _ _ _)) ok good ∅ (.inl rfl)
  exact ⟨D, st, by simpa only [card_empty, zero_add, sz, size] using big⟩

/-- A missing score excludes every induced three-vertex path from
the chosen region. The unmarked prefix must therefore be a clique. -/
private theorem forced_block (cut : Cut U A B W p q r) (path : HasPath U B)
    (side : Side U F W p q e) (st : State U F A B W p q r D)
    (hi : t ≤ score D) (miss : Bip.Missing U t)
    (eq : scoreOn F W + anchoredCap U q (region q e B) = t) :
    Clique U B ∧ B.card + scoreOn F W + e = t ∧
      (¬ SourceWin U F W p e → UniformAt U q B) := by
  have small := side.small
  have no : ¬ ContainsP3 U (region q e B) := by
    intro p3
    have order : ∃ k : V → ℕ,
        (∀ u ∈ region q e B, ∀ v ∈ region q e B, k u = k v → u = v) ∧
        ∀ S ⊆ region q e B, ∀ E, Orients U E → TransitiveOn E S →
          (∀ x ∈ S, ∀ y ∈ S, E x y → k x < k y) →
          S.card < anchoredCap U q (region q e B) := by
      unfold region at *
      split at p3
      · rename_i zero
        rw [ite_eq_left zero, anchored_ordinary side.o cut.qb]
        obtain ⟨_, ha, _, hb, _, hc, ab, bc, ac, gap⟩ := p3
        exact excluding_order U cut.sym cut.loopless B ha hb hc ab bc ac gap
      rename_i pos
      rw [ite_eq_right pos]
      obtain ⟨k, inj, _, ok⟩ := prescribed_order cut.sym cut.loopless path cut.qb p3
      exact ⟨k, inj, ok⟩
    obtain ⟨k, inj, ok⟩ := order
    obtain ⟨E, S, state, g, big, tr, fwd⟩ :=
      force cut st hi miss (region_sub q e B) k inj
    have := ok _ inter_subset_right E state.o tr fwd
    have := (bounds cut side state g).1
    omega
  have cl : Clique U B := by
    refine (clique_or_path cut.sym path).resolve_right ?_
    rintro ⟨a, ha, b, hb, c, hc, edges⟩
    have sub : B ⊆ region q e B := by
      unfold region
      split
      · exact Subset.rfl
      exact subset_insert _ _
    exact no ⟨a, sub ha, b, sub hb, c, sub hc, edges⟩
  refine ⟨cl, ?_⟩
  by_cases zero : e = 0
  · subst e
    rw [region, ite_eq_left rfl, anchored_ordinary side.o cut.qb,
      clique_cap cut.sym cut.loopless cl] at eq
    refine ⟨by omega, fun fail => uniform_p3 cut.qb cl ?_⟩
    intro p3
    obtain ⟨k, inj, _, ok⟩ := prescribed_order cut.sym cut.loopless path cut.qb p3
    obtain ⟨E, S, state, g, big, tr, fwd⟩ :=
      force cut st hi miss (Subset.refl (insert q B)) k inj
    have := ok _ inter_subset_right E state.o tr fwd
    have := (bounds cut side state g).2.2.1 fail
    obtain ⟨M, sub, _, size⟩ := anchored_max side.o q (insert q B)
    have := card_le_card sub
    rw [card_insert_of_notMem cut.qb] at this
    omega
  rw [region, ite_eq_right zero] at no eq
  have same := uniform_p3 cut.qb cl no
  have ok := (clique_block cut.sym cut.loopless cut.qb cl).2 same
  have lower := anchored_le (Subset.refl _) ok
  obtain ⟨M, sub, _, size⟩ := anchored_max side.o q (insert q B)
  have upper := card_le_card sub
  rw [card_insert_of_notMem cut.qb] at lower upper
  exact ⟨by omega, fun _ => same⟩

/-- Return the last vertex of the clique to the beginning of the
geodesic. The old upper bound drops by one, and the extension
witness from the old cut attains this new bound. -/
private theorem change_cut (cut : Cut U A B W p q r) (hy : y ∈ B)
    (cut' : Cut U (insert y A) (B.erase y) W p q h) (first : h y = 0)
    (adj : (∀ x ∈ B, ¬ U x q) → ∃ x ∈ A, U x q)
    (side : Side U F W p q e) (cl : Clique U B)
    (win : SourceWin U F W p e ∨ (BothWin U F W p q e ∧ UniformAt U q B)) :
    ∃ D, Orients U D ∧ score D = B.card + scoreOn F W + e := by
  have size := card_erase_add_one hy
  have all (x : V) (hx : x ∈ B.erase y) : U y x :=
    cl y hy x (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm
  have cl' : Clique U (B.erase y) := fun x hx z hz =>
    cl x (mem_of_mem_erase hx) z (mem_of_mem_erase hz)
  have block := clique_block cut.sym cut.loopless cut'.qb cl'
  have finish (D : Arcs V) (st : State U F (insert y A) (B.erase y) W p q h D)
      (lo : B.card + scoreOn F W + e ≤ score D) :
      ∃ E, Orients U E ∧ score E = B.card + scoreOn F W + e := by
    obtain ⟨S, g, sz⟩ := score_max D
    have := (bounds cut' side st g).2.1
    exact ⟨D, st.o, by omega⟩
  rcases win with ⟨zero, S, sw, gp, sz, src⟩ | ⟨⟨S, sw, gp, sz, src, sink⟩, same⟩
  · have out := cut'.qb
    obtain ⟨D, st, lo⟩ := realize cut' side.o sw gp (subset_insert _ _) block.1
      (fun a => (out a).elim) {y} (.inr ⟨y, mem_insert_self _ _, rfl, first, all,
        fun a => (out a).elim, fun a => (out a).elim, src⟩)
    rw [card_singleton] at lo
    exact finish D st (by omega)
  have same' : UniformAt U q (B.erase y) :=
    same.imp (fun see x hx => see x (mem_of_mem_erase hx))
      (fun miss x hx => miss x (mem_of_mem_erase hx))
  have touch : ∃ x ∈ insert y A, U x q := by
    rcases same with see | miss
    · exact ⟨y, mem_insert_self _ _, see y hy⟩
    obtain ⟨x, hx, edge⟩ := adj miss
    exact ⟨x, mem_insert_of_mem hx, edge⟩
  obtain ⟨D, st, lo⟩ := realize cut' side.o sw gp (Subset.refl _) (block.2 same')
    (fun _ => sink) {y} (.inr ⟨y, mem_insert_self _ _, rfl, first, all,
      fun _ => same.symm.imp (fun miss x hx => miss x (mem_of_mem_erase hx)) (fun see => see y hy),
      fun _ => touch, src⟩)
  rw [card_singleton, card_insert_of_notMem cut'.qb] at lo
  exact finish D st (by omega)

/-- A side satisfying the reachability or clique condition supplies
a full interval whose upper endpoint uses the opposite capacity. -/
theorem transfer (base : Cut U A ∅ W p q r) (adj : ∃ x ∈ A, U x q)
    (side : Side U F W p q e) (t : ℕ)
    (lo : scoreOn F W + 2 ≤ t) (hi : t ≤ scoreOn F W + cap U (A.erase p)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨C, B, f, y, h, cut, path, level, hy, back, first, touch⟩ :=
    choose_cut base adj side.o e (t-scoreOn F W) (by omega) (by omega)
  have eq : scoreOn F W + anchoredCap U q (region q e B) = t := by omega
  obtain ⟨D, st, big⟩ := initial_state cut side
  rw [eq] at big
  by_contra bad
  have miss : Bip.Missing U t := fun E oe sz => bad ⟨E, oe, sz⟩
  obtain ⟨cl, size, same⟩ := forced_block cut path side st big miss eq
  obtain ⟨S, gp, sz⟩ := score_max D
  have win : SourceWin U F W p e ∨ (BothWin U F W p q e ∧ UniformAt U q B) := by
    have := miss D st.o
    have w := (bounds cut side st gp).2.2.2 (by omega)
    exact or_iff_not_imp_left.mpr (fun no => ⟨w.resolve_left no, same no⟩)
  exact bad (size ▸ change_cut cut hy back first touch side cl win)

theorem transfer_avoid (base : Cut U A ∅ W p q r) (adj : ∃ x ∈ A, U x q)
    (o : Orients U F) (avoid : AvoidBound U F W p) (t : ℕ)
    (lo : scoreOn F W + 2 ≤ t) (hi : t ≤ scoreOn F W + cap U (A.erase p)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨_, side⟩ := fixed_side o avoid q
  exact transfer base adj side t lo hi

theorem transfer_clique (base : Cut U A ∅ W p q r) (adj : ∃ x ∈ A, U x q)
    (cl : Clique U W) (meet : ∃ x ∈ W, U p x) (t : ℕ)
    (lo : W.card + 2 ≤ t) (hi : t ≤ W.card + cap U (A.erase p)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨F, o, size, gp, sink, avoid⟩ := clique_side base.sym base.loopless cl p q
    (disjoint_left.mp base.aw base.hp) base.qw meet
  have side : Side U F W p q 1 := by
    refine ⟨o, le_rfl, iff_of_true rfl ⟨W, Subset.rfl, gp, size.symm, sink⟩, ?_⟩
    intro T sub _ no
    obtain ⟨small, win⟩ := avoid T sub no
    refine ⟨by omega, fun h => ?_⟩
    exact ⟨W, Subset.rfl, gp, by rw [size], win (by omega), sink⟩
  exact transfer base adj side t (by rwa [size]) (by rwa [size])

end GPInterval.Rank.Pair

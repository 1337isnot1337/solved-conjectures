import GPPairUpper

/-!
# Lower bounds at the separating pair

Orient the selected transitive set M as a terminal block, together with
the sink q. A walk starting in M can leave M only by ending at q. This
works also when q is omitted from the selection.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U F D : Arcs V}

/-- Orient between blocks in order, prescribing a separate orientation
within each block. -/
private theorem by_blocks (sym : ∀ x y, U x y ↔ U y x)
    (k : V → ℕ) (inside : ℕ → Arcs V) (o : ∀ i, Orients U (inside i)) :
    ∃ D, Orients U D ∧
      (∀ x y, D x y → k x ≤ k y) ∧
      (∀ x y, k x < k y → U x y → D x y) ∧
      (∀ x y, k x = k y → (D x y ↔ inside (k x) x y)) := by
  let D : Arcs V := fun x y => (k x < k y ∧ U x y) ∨ k x = k y ∧ inside (k x) x y
  have tie (x y) (e : k x = k y) : D x y ↔ inside (k x) x y := by simp [D, e]
  have mono (x y) (d : D x y) : k x ≤ k y := d.elim (fun h => h.1.le) (fun h => h.1.le)
  refine ⟨D, ?_, mono, fun _ _ h e => .inl ⟨h, e⟩, tie⟩
  intro x y
  rcases lt_trichotomy (k x) (k y) with h | h | h
  · exact ⟨fun d => d.elim And.right (fun e => (h.ne e.1).elim),
      fun _ e => h.not_ge (mono _ _ e), fun e => .inl (.inl ⟨h, e⟩)⟩
  · rw [tie x y h, tie y x h.symm, h]
    exact o _ _ _
  exact ⟨fun e => (h.not_ge (mono _ _ e)).elim, fun e => (h.not_ge (mono _ _ e)).elim,
    fun e => .inr (.inl ⟨h, (sym _ _).mp e⟩)⟩

variable [DecidableEq V] {A B W M S : Finset V} {p q : V} {r : V → ℕ}

private theorem terminal_state (cut : Cut U A B W p q r) (o : Orients U F)
    (mr : M ⊆ insert q B) (comp : Anchored U q M) :
    ∃ D, State U F A B W p q r D ∧ TransitiveOn D M ∧
      (∀ x ∈ M, ∀ y, D x y → y ∈ insert q M) ∧ (∀ y, ¬ D q y) := by
  obtain ⟨P, op, tr, sink⟩ := comp
  obtain ⟨G, og, _, rank⟩ := prepare_order U F ∅ A ∅ ⟨cut.sym, by simp⟩ o
    (by simp) (by simp [TransitiveOn]) r cut.path
  let k : V → ℕ := fun x => if x ∈ A then 0 else if x ∈ M then 2 else if x = q then 3 else 1
  let inside : ℕ → Arcs V := fun i => if i = 0 then G else if i = 2 then P else F
  obtain ⟨D, od, mono, fwd, tie⟩ := by_blocks cut.sym k inside (by
    intro i
    unfold inside
    split_ifs
    · exact og
    · exact op
    exact o)
  have zero (x) : k x = 0 ↔ x ∈ A := by
    by_cases h : x ∈ A
    · simp [k, h]
    simp only [k, ite_eq_right h]
    split_ifs <;> simp [h]
  have one (x) (hx : x ∈ W) : k x = 1 := by
    have ne : x ≠ q := fun e => cut.qw (e ▸ hx)
    have out : x ∉ M := fun h => disjoint_left.mp cut.bw ((mem_insert.mp (mr h)).resolve_left ne) hx
    simp [k, disjoint_right.mp cut.aw hx, out, ne]
  have two (x) (hx : x ∈ M) : k x = 2 := by
    have out : x ∉ A := by
      rcases mem_insert.mp (mr hx) with rfl | xb
      · exact cut.qa
      exact disjoint_right.mp cut.ab xb
    simp [k, out, hx]
  have last (x) (h : 2 ≤ k x) : x ∈ insert q M := by
    by_contra out
    obtain ⟨ne, xm⟩ := not_or.mp (mt mem_insert.mpr out)
    simp only [k, ite_eq_right xm, ite_eq_right ne] at h
    split at h <;> omega
  have high : 2 ≤ k q := by
    simp only [k, ite_eq_right cut.qa, ite_true]
    split <;> omega
  have path (x) (hx : x ∈ A) (y) (hy : y ∈ A) : D x y ↔ G x y := by
    rw [tie x y (((zero x).mpr hx).trans ((zero y).mpr hy).symm), (zero x).mpr hx]
    rfl
  have sel (x) (hx : x ∈ M) (y) (hy : y ∈ M) : D x y ↔ P x y := by
    rw [tie x y ((two x hx).trans (two y hy).symm), two x hx]
    rfl
  refine ⟨D, ⟨od, ⟨rank.lt, rank.onto, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun x hx y hy e => (path x hx y hy).mpr (rank.next x hx y hy e)
  · intro x y hy d
    have h := mono x y d
    rw [(zero y).mpr hy] at h
    have hx := (zero x).mp (Nat.eq_zero_of_le_zero h)
    exact rank.step x y hy ((path x hx y hy).mp d)
  · intro x hx y hy
    rw [tie x y ((one x hx).trans (one y hy).symm), one x hx]
    rfl
  · intro x hx y hy
    exact fwd x y (by rw [(zero x).mpr hx]; exact Nat.pos_of_ne_zero (mt (zero y).mp hy))
  · exact fun x hx => fwd x q (by rw [one x hx]; omega)
  · intro x hx y hy z hz xy yz
    exact (sel x hx z hz).mpr (tr x hx y hy z hz ((sel x hx y hy).mp xy) ((sel y hy z hz).mp yz))
  · exact fun x hx y d => last y ((two x hx).symm.le.trans (mono x y d))
  intro y d
  have le := mono q y d
  rcases mem_insert.mp (last y (high.trans le)) with rfl | hy
  · exact cut.loopless _ ((od _ _).1 d)
  by_cases hq : q ∈ M
  · exact sink hq y hy ((sel q hq y hy).mp d)
  simp [two y hy, show k q = 3 by simp [k, cut.qa, hq]] at le

variable {x y : V} {n : ℕ}

omit [DecidableEq V] in
private theorem stuck (stop : ∀ z, ¬ D q z) (w : Walk D n q y) : y = q := by
  cases n with
  | zero => exact (show q = y from w).symm
  | succ n =>
    obtain ⟨z, e, _⟩ := w
    exact (stop z e).elim

/-- The only possible exit from M is to the sink. Inside M every
nontrivial walk with distinct endpoints has a one-step shortcut. -/
private theorem terminal_walk (tr : TransitiveOn D M)
    (stay : ∀ a ∈ M, ∀ b, D a b → b ∈ insert q M) (stop : ∀ z, ¬ D q z)
    (hx : x ∈ M) (w : Walk D n x y) :
    y ∈ insert q M ∧ (y ∈ M → x = y ∨ D x y) := by
  induction n generalizing x with
  | zero =>
    obtain rfl := (show x = y from w)
    exact ⟨mem_insert_of_mem hx, fun _ => .inl rfl⟩
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    rcases mem_insert.mp (stay x hx z e) with rfl | hz
    · obtain rfl := stuck stop tail
      exact ⟨mem_insert_self _ _, fun _ => .inr e⟩
    obtain ⟨out, short⟩ := ih hz tail
    refine ⟨out, fun hy => .inr ?_⟩
    rcases short hy with rfl | d
    · exact e
    exact tr x hx z hz y hy e d

private theorem fixed_walk (cut : Cut U A B W p q r) (st : State U F A B W p q r D)
    (stop : ∀ z, ¬ D q z) (hx : x ∈ W) (w : Walk D n x y) : y ∈ insert q W := by
  induction n generalizing x with
  | zero => exact mem_insert_of_mem ((show x = y from w) ▸ hx)
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    rcases cut.cover z with ha | hb | hw | rfl
    · exact (disjoint_left.mp cut.aw (st.rank.step x z ha e).1 hx).elim
    · exact (cut.sep z hb x hx ((cut.sym _ _).mp ((st.o _ _).1 e))).elim
    · exact ih hw tail
    exact mem_insert.mpr (.inl (stuck stop tail))

omit [DecidableEq V] in
private theorem walk_positive {E : Arcs V} (xy : x ≠ y) (w : Walk E n x y) : 0 < n := by
  cases n with
  | zero => exact (xy w).elim
  | succ n => exact Nat.succ_pos _

variable {a b c : V}

/-- Two selected vertices on the fixed side cannot be the start
and middle of a shortest walk ending at a third there or at q. -/
private theorem fixed_safe (cut : Cut U A B W p q r) (st : State U F A B W p q r D)
    (sw : S ⊆ W) (g : General (restricted F W) S)
    (sink : q ∈ M → General (sideWithSink U F W q) (insert q S))
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S ∨ c = q ∧ q ∈ M)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : ¬ Between D a b c := by
  rintro ⟨m, n, left, right, short⟩
  have first := (walk_W cut st (sw ha) (sw hb)).mp left
  rcases hc with hc | ⟨rfl, hq⟩
  · exact g a ha b hb c hc ab bc ac ⟨m, n, first, (walk_W cut st (sw hb) (sw hc)).mp right,
      fun k hk w => short k hk ((walk_W cut st (sw ha) (sw hc)).mpr w)⟩
  obtain ⟨l, hl, last⟩ := walk_q cut st (sw hb) right
  exact sink hq a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) _ (mem_insert_self _ _)
    ab bc ac ⟨m, l, lift_walk (fun _ _ h => .inl h) first, last,
      fun k hk w => short k (by omega) (walk_sink cut st w)⟩

/-- With a selected initial vertex, a shortest walk via W ending in W
would violate compatibility at p. To q there is a shorter route using
the first part of A and an edge to q. -/
private theorem initial_safe (cut : Cut U A B W p q r) (st : State U F A B W p q r D)
    (sw : S ⊆ W) (source : General (sideWithSource U F W p) (insert p S))
    (edge : q ∈ M → ∃ x ∈ A, U x q)
    (ha : a ∈ A) (first : r a = 0) (hb : b ∈ S) (hc : c ∈ S ∨ c = q ∧ q ∈ M)
    (bc : b ≠ c) : ¬ Between D a b c := by
  rintro ⟨m, n, left, right, short⟩
  obtain ⟨l, hl, start⟩ := walk_into_W cut st ha (sw hb) left
  have out (x) (hx : x ∈ S) : p ≠ x := fun e => disjoint_left.mp cut.aw cut.hp (e.symm ▸ sw hx)
  rcases hc with hc | ⟨e, hq⟩
  · have tail := (walk_W cut st (sw hb) (sw hc)).mp right
    exact source p (mem_insert_self _ _) b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)
      (out b hb) bc (out c hc) ⟨l, n, start, lift_walk (fun _ _ h => .inl h) tail,
        fun k hk w => short _ (by omega) (walk_from_A cut st ha w)⟩
  subst c
  obtain ⟨x, hx, xq⟩ := edge hq
  have line := walk_A cut st ha hx (by omega)
  have finish : Walk D 1 x q := ⟨q, st.out x hx q cut.qa xq, rfl⟩
  have h₁ := walk_positive (out b hb) start
  have h₂ := walk_positive bc right
  have h₃ := cut.path.lt x hx
  have h₄ := cut.last
  exact short _ (by omega) (Two.append line finish)

/-- Realise the combined selections on the two sides. At a changed
cut one may additionally select the first vertex of A, provided it
sees B, the source extension on W is safe, and the stated conditions
hold whenever q is selected. -/
theorem realize [Fintype V] (cut : Cut U A B W p q r) (o : Orients U F)
    (sw : S ⊆ W) (g : General (restricted F W) S)
    (mr : M ⊆ insert q B) (comp : Anchored U q M)
    (sink : q ∈ M → General (sideWithSink U F W q) (insert q S))
    (J : Finset V) (extra : J = ∅ ∨ ∃ y ∈ A, J = {y} ∧ r y = 0 ∧ (∀ x ∈ B, U y x) ∧
      (q ∈ M → (∀ x ∈ B, ¬ U x q) ∨ U y q) ∧ (q ∈ M → ∃ x ∈ A, U x q) ∧
        General (sideWithSource U F W p) (insert p S)) :
    ∃ D, State U F A B W p q r D ∧ J.card + S.card + M.card ≤ score D := by
  obtain ⟨D, st, tr, stay, stop⟩ := terminal_state cut o mr comp
  have data (x) (hx : x ∈ J) :
      x ∈ A ∧ r x = 0 ∧ (∀ z ∈ B, U x z) ∧ (q ∈ M → (∀ z ∈ B, ¬ U z q) ∨ U x q) ∧
        (q ∈ M → ∃ z ∈ A, U z q) ∧ General (sideWithSource U F W p) (insert p S) := by
    rcases extra with e | ⟨y, hy, e, other⟩
    · exact (notMem_empty _ (e ▸ hx)).elim
    obtain rfl := mem_singleton.mp (show x ∈ {y} from e ▸ hx)
    exact ⟨hy, other⟩
  have ja : J ⊆ A := fun x hx => (data x hx).1
  have am : Disjoint A M := by
    refine disjoint_left.mpr fun x hx h => ?_
    rcases mem_insert.mp (mr h) with rfl | xb
    · exact cut.qa hx
    exact disjoint_left.mp cut.ab hx xb
  have wm : Disjoint W M := by
    refine disjoint_left.mpr fun x hx h => ?_
    rcases mem_insert.mp (mr h) with rfl | xb
    · exact cut.qw hx
    exact disjoint_left.mp cut.bw xb hx
  let T := (J ∪ S) ∪ M
  have size : T.card = J.card + S.card + M.card := by
    unfold T
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨am.mono_left ja, wm.mono_left sw⟩),
      card_union_of_disjoint (cut.aw.mono ja sw)]
  have aq : q ∈ T → q ∈ M := by
    intro h
    exact (mem_union.mp h).resolve_left fun l =>
      (mem_union.mp l).elim (fun j => cut.qa (ja j)) (fun s => cut.qw (sw s))
  have ends (x) (hx : x ∈ T) (out : x ∈ insert q M) : x ∈ M := by
    rcases mem_insert.mp out with rfl | h
    · exact aq hx
    exact h
  have side (x) (hx : x ∈ T) (out : x ∈ insert q W) : x ∈ S ∨ x = q ∧ q ∈ M := by
    rcases mem_insert.mp out with rfl | h
    · exact .inr ⟨rfl, aq hx⟩
    have js := (mem_union.mp hx).resolve_right (disjoint_left.mp wm h)
    exact .inl ((mem_union.mp js).resolve_left fun j => disjoint_right.mp cut.aw h (ja j))
  refine ⟨D, st, size ▸ score_bound D T ?_⟩
  rintro a ha b hb c hc ab bc ac ⟨m, n, left, right, short⟩
  have bet : Between D a b c := ⟨m, n, left, right, short⟩
  have bq : b ≠ q := by
    rintro rfl
    exact bc (stuck stop right).symm
  have no_arc (d : D a c) : False := by
    have hm := walk_positive ab left
    have hn := walk_positive bc right
    exact short 1 (by omega) ⟨c, d, rfl⟩
  rcases mem_union.mp ha with js | ma
  · rcases mem_union.mp js with j | sa
    · obtain ⟨aa, first, neighbours, uniform, touch, src⟩ := data a j
      rcases mem_union.mp hb with js' | mb
      · rcases mem_union.mp js' with j' | sb
        · exact ab (cut.path.inj a aa b (ja j') (first.trans (data b j').2.1.symm))
        exact initial_safe cut st sw src touch aa first sb
          (side _ hc (fixed_walk cut st stop (sw sb) right)) bc bet
      obtain ⟨out, shortcut⟩ := terminal_walk tr stay stop mb right
      have mc := ends _ hc out
      apply no_arc
      refine st.out _ aa _ (disjoint_right.mp am mc) ?_
      rcases mem_insert.mp (mr mc) with e | cb
      · subst c
        have bb := (mem_insert.mp (mr mb)).resolve_left bq
        exact (uniform mc).resolve_left fun miss =>
          miss b bb ((st.o _ _).1 ((shortcut mc).resolve_left bc))
      exact neighbours _ cb
    have sb := (side _ hb (fixed_walk cut st stop (sw sa) left)).resolve_right (fun h => bq h.1)
    exact fixed_safe cut st sw g sink sa sb
      (side _ hc (fixed_walk cut st stop (sw sb) right)) ab bc ac bet
  obtain ⟨out, shortcut⟩ := terminal_walk tr stay stop ma (Two.append left right)
  exact no_arc ((shortcut (ends _ hc out)).resolve_left ac)

end GPInterval.Rank.Pair

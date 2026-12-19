import Conjectures.ZhuColoringGame.Alice22

/-!
# Section 2.3: reaching one of the two defenses
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

/-- Iterated moves. -/
def plays {V : Type*} [DecidableEq V] (p : Pos V n) : List (V × Fin n) → Pos V n
  | [] => p
  | (v, col) :: l => plays (play p v col) l

lemma plays_some {V : Type*} [DecidableEq V] :
    ∀ (l : List (V × Fin n)) (p : Pos V n) (w : V) (col : Fin n),
      plays p l w = some col → (w, col) ∈ l ∨ p w = some col
  | [], p, w, col, h' => Or.inr h'
  | (v, c') :: l, p, w, col, h' => by
    rcases plays_some l (play p v c') w col h' with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rcases play_eq_some.mp h1 with ⟨rfl, rfl⟩ | ⟨-, h2⟩
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h2

lemma fresh_of_card {s : Finset (Fin n)} (h : s.card < n) : ∃ a, a ∉ s :=
  exists_not_mem_of_card_lt h

lemma fresh1 (hn : 2 ≤ n) (x : Fin n) : ∃ a, a ≠ x := by
  obtain ⟨a, ha⟩ := fresh_of_card (s := {x}) (by simp; omega)
  exact ⟨a, by simpa using ha⟩

lemma fresh2 (hn : 3 ≤ n) (x y : Fin n) : ∃ a, a ≠ x ∧ a ≠ y := by
  obtain ⟨a, ha⟩ := fresh_of_card (s := {x, y}) (lt_of_le_of_lt (card_insert_le _ _)
    (by simp; omega))
  exact ⟨a, by simpa using ha⟩

lemma fresh3 (hn : 4 ≤ n) (x y z : Fin n) : ∃ a, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
  have : ({x, y, z} : Finset (Fin n)).card < n :=
    lt_of_le_of_lt (card_insert_le _ _) (lt_of_le_of_lt (Nat.succ_le_succ (card_insert_le _ _))
      (by simp; omega))
  obtain ⟨a, ha⟩ := fresh_of_card this
  exact ⟨a, by simpa using ha⟩

lemma fresh4 (hn : 5 ≤ n) (x y z w : Fin n) : ∃ a, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w := by
  have h1 : ({x, y, z, w} : Finset (Fin n)).card ≤ 4 := by
    refine (card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    simp
  obtain ⟨a, ha⟩ := fresh_of_card (s := {x, y, z, w}) (by omega)
  exact ⟨a, by simpa using ha⟩

lemma card_le_four (x y z w : Fin n) : ({x, y, z, w} : Finset (Fin n)).card ≤ 4 := by
  refine (card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  simp

lemma card_le_five (x y z w t : Fin n) : ({x, y, z, w, t} : Finset (Fin n)).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_four _ _ _ _))

/-- Colors present on `F ∪ {z}`. -/
def ColorsIn (c : Fin 3) (p : Pos (Vx k h) n) (T : Finset (Fin n)) : Prop :=
  ∀ w, (w ∈ Fset k h c ∨ w = z) → ∀ x, p w = some x → x ∈ T

lemma ColorsIn.play {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)} (hT : ColorsIn c p T)
    (v : Vx k h) (a : Fin n) : ColorsIn c (play p v a) (insert a T) := by
  intro w hw x hx
  rcases play_eq_some.mp hx with ⟨-, rfl⟩ | ⟨-, hx'⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (hT w hw x hx')

lemma ColorsIn.legal {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)} (hT : ColorsIn c p T)
    (hcard : T.card < n) {v : Vx k h} (hv : v ∈ Fset k h c) (hn : p v = none) :
    ∃ a, Legal (Gr k h) p v a := by
  refine exists_legal_of_forb_card hn (lt_of_le_of_lt (card_le_card ?_) hcard)
  intro x hx
  obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
  exact hT w (nbr_of_inF hv hw) x hwx

lemma ColorsIn.not_blocked {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)}
    (hT : ColorsIn c p T) (hcard : T.card < n) : ¬ BlockedIn (Gr k h) (Fset k h c) p := by
  rintro ⟨v, hv, hvn, hall⟩
  obtain ⟨a, hl⟩ := hT.legal hcard hv hvn
  obtain ⟨w, hw, hwa⟩ := hall a
  exact hl.2 w hw hwa

lemma ColorsIn.mono {c : Fin 3} {p : Pos (Vx k h) n} {T T' : Finset (Fin n)}
    (hT : ColorsIn c p T) (h' : T ⊆ T') : ColorsIn c p T' :=
  fun w hw x hx => h' (hT w hw x hx)

lemma not_adj_b_of_isW {c : Fin 3} {w : Vx k h} (hw : IsW c w) : ¬ (Gr k h).Adj (b c) w := by
  intro h'
  rcases adj_b.mp h' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨t, w', hw', q, hq, rfl⟩
  · exact hw
  · exact hw
  · exact hw
  · exact not_sat_of_core hq hw.2

lemma forb_subset_of {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)}
    (h' : ∀ w, (Gr k h).Adj (b c) w → ∀ x, p w = some x → x ∈ T) :
    forb (Gr k h) p (b c) ⊆ T := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
  exact h' w hw x hwx

lemma fin3_cases (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by
  fin_cases i <;> decide

lemma fin3_all (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Starting position of a copy: everything in it blank, the hub colored `c0`. -/
structure Start (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  blank : ∀ v ∈ Fset k h c, p v = none

lemma Start.colorsIn {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n} (H : Start c c0 p) :
    ColorsIn c p {c0} := by
  rintro w (hw | rfl) x hx
  · rw [H.blank w hw] at hx; cases hx
  · rw [H.hz] at hx; cases hx; simp

lemma Start.par {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n} (H : Start c c0 p) :
    Even (blanks (Fset k h c) p) := by
  rw [blanks_of_all_blank H.blank]; exact even_Fset c


lemma ColorsIn.legal_fresh {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)}
    (hT : ColorsIn c p T) {v : Vx k h} (hv : v ∈ Fset k h c) (hn : p v = none) {x : Fin n}
    (hx : x ∉ T) : Legal (Gr k h) p v x := by
  refine ⟨hn, fun w hw hwx => hx ?_⟩
  exact hT w (nbr_of_inF hv hw) x hwx

lemma Start.forb_b {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n} (H : Start c c0 p) :
    forb (Gr k h) p (b c) ⊆ {c0} := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
  rcases nbr_of_inF (c := c) (by simp) hw with hF | rfl
  · rw [H.blank w hF] at hwx; cases hwx
  · rw [H.hz] at hwx; cases hwx; simp

lemma forb_sub_play {p : Pos (Vx k h) n} {x : Vx k h} {S : Finset (Fin n)}
    (hS : forb (Gr k h) p x ⊆ S) (v : Vx k h) (y : Fin n) :
    forb (Gr k h) (play p v y) x ⊆ insert y S :=
  fun _ hc => (Finset.insert_subset_insert _ hS) (forb_play_subset hc)

lemma forb_sub_play_na {p : Pos (Vx k h) n} {x : Vx k h} {S : Finset (Fin n)}
    (hS : forb (Gr k h) p x ⊆ S) {v : Vx k h} (hv : ¬ (Gr k h).Adj x v) (y : Fin n) :
    forb (Gr k h) (play p v y) x ⊆ S :=
  (forb_play_of_not_adj hv).trans hS

lemma play_some_cases {p : Pos (Vx k h) n} {v w : Vx k h} {x y : Fin n}
    (hw : play p v x w = some y) : (w = v ∧ y = x) ∨ p w = some y := by
  rcases play_eq_some.mp hw with ⟨h1, h2⟩ | ⟨-, h2⟩
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr h2

lemma play_none_of {p : Pos (Vx k h) n} {v w : Vx k h} {x : Fin n} (hw : p w = none)
    (hne : w ≠ v) : play p v x w = none := by
  rw [play_ne _ hne]; exact hw

lemma even2 {c : Fin 3} {p : Pos (Vx k h) n} (he : Even (blanks (Fset k h c) p)) {v w : Vx k h}
    {x y : Fin n} (hv : v ∈ Fset k h c) (hvn : p v = none) (hw : w ∈ Fset k h c)
    (hwn : play p v x w = none) : Even (blanks (Fset k h c) (play (play p v x) w y)) :=
  Odd.blanks_play hw hwn (Even.blanks_play hv hvn he)

lemma leaf_ne_u {L : Leaf k h} {c c' : Fin 3} {q : LPos} {i : Fin 3} : L.v c q ≠ u c' i := by
  simp [Leaf.v]

lemma leaf_ne_b {L : Leaf k h} {c c' : Fin 3} {q : LPos} : L.v c q ≠ b c' := by
  simp [Leaf.v]

lemma leaf_mem {L : Leaf k h} {c : Fin 3} {q : LPos} : L.v c q ∈ Fset k h c := by
  simp [Leaf.v]

lemma u_ne_u {c : Fin 3} {i j : Fin 3} (h' : i ≠ j) : (u c i : Vx k h) ≠ u c j := by
  simp [h']

variable {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n}

/-- Case B of the opening: Bob first plays a nonzero color on `U`. -/
lemma open_caseB (hn6 : 6 ≤ n) (H : Start c c0 p) {i : Fin 3} {a0 : Fin n}
    (hl : Legal (Gr k h) p (u c i) a0) (ha : a0 ≠ c0) :
    AliceWinsIn (Gr k h) (Fset k h c) true (play p (u c i) a0) := by
  obtain ⟨hj1, -, -⟩ := fin3_cases i
  obtain ⟨q, hq0, hqa⟩ := fresh2 (by omega) c0 a0
  set p1 := play p (u c i) a0 with hp1
  have hT1 : ColorsIn c p1 {a0, c0} := H.colorsIn.play _ _
  have hn1 : p1 (u c (i + 1)) = none := play_none_of (H.blank _ (by simp)) (u_ne_u (Ne.symm hj1))
  have hl2 : Legal (Gr k h) p1 (u c (i + 1)) q := hT1.legal_fresh (by simp) hn1 (by simp [hq0, hqa])
  refine AliceWinsIn.alice _ _ (hT1.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    (by simp) hl2 ?_
  refine Inv21.win (C := ⟨c0, a0, q⟩) hn6 ⟨⟨(H.proper.play hl).play hl2, ?_, ⟨i, ?_⟩, ⟨i + 1, ?_⟩,
    Ne.symm ha, Ne.symm hq0, Ne.symm hqa⟩, ?_, ?_, ?_⟩
  · exact play_of_some hl2 (play_of_some hl H.hz)
  · exact play_of_some hl2 (play_self _ _ _)
  · exact play_self _ _ _
  · intro L; right
    intro q1 q2 a1 a2 hq1 hq2 h1 h2 _ _
    rw [play_ne _ leaf_ne_u, hp1, play_ne _ leaf_ne_u, H.blank _ leaf_mem] at h1
    cases h1
  · right
    exact (Finset.card_le_card (forb_sub_play (forb_sub_play H.forb_b _ _) _ _)).trans
      (Finset.card_le_three.trans (by omega))
  · exact even2 H.par (by simp) hl.1 (by simp) hn1


lemma Start.leaf_none (H : Start c c0 p) (L : Leaf k h) (q : LPos) : p (L.v c q) = none :=
  H.blank _ leaf_mem

lemma unas_card_le (C : Cfg22 n) (h01 : C.c0 ≠ C.pp) (h0f : C.c0 ≠ C.f) (hpf : C.pp ≠ C.f) :
    (unas c C p).card ≤ n - 3 := by
  classical
  unfold unas
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun e => C.Cs e ∧ ¬ Assigned c p e)
  have h2 : ({C.c0, C.pp, C.f} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun e => ¬ (C.Cs e ∧ ¬ Assigned c p e)) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cfg22.Cs]
    rcases he with rfl | rfl | rfl <;> simp
  have h3 : ({C.c0, C.pp, C.f} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0f]), Finset.card_pair hpf]
  have := Finset.card_le_card h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have key : (Finset.univ.filter (fun e => C.Cs e ∧ ¬ Assigned c p e)).card ≤ n - 3 := by omega
  convert key

lemma blA_full (hA : ∀ i, p (Vx.a c i) = none) : blA c p = k - 3 := by
  classical
  unfold blA
  rw [Finset.filter_true_of_mem (fun i _ => hA i)]
  simp

lemma blB_full (hB : ∀ i, p (bb c i) = none) : blB c p = k - 3 := by
  classical
  unfold blB
  rw [Finset.filter_true_of_mem (fun i _ => hB i)]
  simp


lemma ins_self (x : Fin n) : (insert x {x} : Finset (Fin n)) = {x} :=
  Finset.insert_eq_of_mem (Finset.mem_singleton_self _)

/-- Case A of the opening: Bob first plays the hub color on `U`. -/
lemma open_caseA (hn6 : 6 ≤ n) (hnk : n ≤ k) (H : Start c c0 p) {i : Fin 3}
    (hl : Legal (Gr k h) p (u c i) c0) :
    AliceWinsIn (Gr k h) (Fset k h c) true (play p (u c i) c0) := by
  obtain ⟨hj1, hj2, h12⟩ := fin3_cases i
  obtain ⟨pc, hpc⟩ := fresh1 (by omega) c0
  set p1 := play p (u c i) c0 with hp1
  have hT1 : ColorsIn c p1 {c0} := by
    have := H.colorsIn.play (u c i) c0; rwa [ins_self] at this
  have hforb1 : forb (Gr k h) p1 (b c) ⊆ {c0} := by
    have := forb_sub_play H.forb_b (u c i) c0; rwa [ins_self] at this
  have hn1 : p1 (u c (i + 1)) = none := play_none_of (H.blank _ (by simp)) (u_ne_u (Ne.symm hj1))
  have hl2 : Legal (Gr k h) p1 (u c (i + 1)) pc := hT1.legal_fresh (by simp) hn1 (by simp [hpc])
  refine AliceWinsIn.alice _ _ (hT1.not_blocked (by simp; omega)) (by simp) hl2 ?_
  set p2 := play p1 (u c (i + 1)) pc with hp2
  have hT2 : ColorsIn c p2 {pc, c0} := hT1.play _ _
  have hpr2 : Proper (Gr k h) p2 := (H.proper.play hl).play hl2
  have hz2 : p2 z = some c0 := play_of_some hl2 (play_of_some hl H.hz)
  have hu0 : p2 (u c i) = some c0 := play_of_some hl2 (play_self _ _ _)
  have hu1 : p2 (u c (i + 1)) = some pc := play_self _ _ _
  have hleaf2 : ∀ (L : Leaf k h) q, p2 (L.v c q) = none := by
    intro L q; rw [hp2, play_ne _ leaf_ne_u, hp1, play_ne _ leaf_ne_u]; exact H.leaf_none L q
  have hev2 : Even (blanks (Fset k h c) p2) := even2 H.par (by simp) hl.1 (by simp) hn1
  have hforb2 : forb (Gr k h) p2 (b c) ⊆ {pc, c0} := forb_sub_play hforb1 _ _
  have hblank2 : ∀ w ∈ Fset k h c, w ≠ u c i → w ≠ u c (i + 1) → p2 w = none := by
    intro w hw h1 h2; rw [hp2, play_ne _ h2, hp1, play_ne _ h1]; exact H.blank w hw
  refine AliceWinsIn.bob (hT2.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega))) ?_
  intro v hv e hl3
  set p3 := play p2 v e with hp3
  have hT3 : ColorsIn c p3 {e, pc, c0} := hT2.play _ _
  have hpr3 := hpr2.play hl3
  have hodd3 : ¬ Even (blanks (Fset k h c) p3) := Even.blanks_play hv hl3.1 hev2
  by_cases hvl : v = u c (i + 2)
  · subst hvl
    obtain ⟨f, hfe, hfp, hf0⟩ := fresh3 (by omega) e pc c0
    have hnb3 : p3 (b c) = none := play_none_of (hblank2 _ (by simp) (by simp) (by simp)) (by simp)
    have hl4 : Legal (Gr k h) p3 (b c) f := hT3.legal_fresh (by simp) hnb3 (by simp [hfe, hfp, hf0])
    refine AliceWinsIn.alice _ _ (hT3.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega)))
      (by simp) hl4 ?_
    have hpr4 := hpr3.play hl4
    have hz4 : play p3 (b c) f z = some c0 := play_of_some hl4 (play_of_some hl3 hz2)
    have hev4 := Odd.blanks_play (a := f) (by simp) hnb3 hodd3
    have hleaf4 : ∀ (L : Leaf k h) q, play p3 (b c) f (L.v c q) = none := by
      intro L q; rw [play_ne _ leaf_ne_b, hp3, play_ne _ leaf_ne_u]; exact hleaf2 L q
    have hu2' : play p3 (b c) f (u c (i + 2)) = some e := play_of_some hl4 (play_self _ _ _)
    have hu0' := play_of_some hl4 (play_of_some hl3 hu0)
    have hu1' := play_of_some hl4 (play_of_some hl3 hu1)
    by_cases he : e = c0 ∨ e = pc
    · have hA : ∀ j, play p3 (b c) f (Vx.a c j) = none := by
        intro j; rw [play_ne _ (by simp), hp3, play_ne _ (by simp)]
        exact hblank2 _ (by simp) (by simp) (by simp)
      have hB : ∀ j, play p3 (b c) f (bb c j) = none := by
        intro j; rw [play_ne _ (by simp), hp3, play_ne _ (by simp)]
        exact hblank2 _ (by simp) (by simp) (by simp)
      refine Inv22.win (C := ⟨c0, pc, f⟩) ⟨⟨hpr4, hz4, ?_, ⟨i + 1, hu1'⟩, hpc, play_self _ _ _,
        ?_, ?_, ?_, ?_⟩, ?_, hev4⟩
      · intro j
        rcases fin3_all i j with rfl | rfl | rfl
        · exact Or.inl hu0'
        · exact Or.inr hu1'
        · rcases he with rfl | rfl
          · exact Or.inl hu2'
          · exact Or.inr hu2'
      · refine (unas_card_le _ (Ne.symm hpc) (Ne.symm hf0) (Ne.symm hfp)).trans ?_
        rw [blA_full hA]; omega
      · refine (unas_card_le _ (Ne.symm hpc) (Ne.symm hf0) (Ne.symm hfp)).trans ?_
        rw [blB_full hB]; omega
      · intro e' _ _ L q; rw [hleaf4]; simp
      · intro L q e' _ h'; rw [hleaf4] at h'; cases h'
      · exact ⟨fun L _ i' => by simp [hleaf4], fun L _ j => by simp [hleaf4]⟩
    · push Not at he
      refine Inv21.win (C := ⟨c0, pc, e⟩) hn6 ⟨⟨hpr4, hz4, ⟨i + 1, hu1'⟩, ⟨i + 2, hu2'⟩,
        Ne.symm hpc, Ne.symm he.1, Ne.symm he.2⟩, ?_, Or.inl (by simp [play_self]), hev4⟩
      intro L; right; intro q1 q2 a1 a2 _ _ h1; rw [hleaf4] at h1; cases h1
  · obtain ⟨q, hqe, hqp, hq0⟩ := fresh3 (by omega) e pc c0
    have hn3 : p3 (u c (i + 2)) = none :=
      play_none_of (hblank2 _ (by simp) (u_ne_u (Ne.symm hj2)) (u_ne_u (Ne.symm h12)))
        (fun h' => hvl h'.symm)
    have hl4 : Legal (Gr k h) p3 (u c (i + 2)) q :=
      hT3.legal_fresh (by simp) hn3 (by simp [hqe, hqp, hq0])
    refine AliceWinsIn.alice _ _ (hT3.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega)))
      (by simp) hl4 ?_
    refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨hpr3.play hl4,
      play_of_some hl4 (play_of_some hl3 hz2), ⟨i + 1, play_of_some hl4 (play_of_some hl3 hu1)⟩,
      ⟨i + 2, play_self _ _ _⟩, Ne.symm hpc, Ne.symm hq0, Ne.symm hqp⟩, ?_, ?_,
      Odd.blanks_play (by simp) hn3 hodd3⟩
    · intro L; right
      have key : ∀ q' a', play p3 (u c (i + 2)) q (L.v c q') = some a' → a' = e := by
        intro q' a' h'
        rw [play_ne _ leaf_ne_u, hp3] at h'
        rcases play_some_cases h' with ⟨-, rfl⟩ | h'
        · rfl
        · rw [hleaf2] at h'; cases h'
      intro q1 q2 a1 a2 _ _ h1 h2 _ _
      rw [key _ _ h1, key _ _ h2]
    · by_cases hb4 : play p3 (u c (i + 2)) q (b c) = none
      · right
        exact (Finset.card_le_card (forb_sub_play (forb_sub_play hforb2 _ _) _ _)).trans
          Finset.card_le_four
      · left; exact hb4


/-! ### Case C: Bob starts outside `U` -/

lemma col_play {Q : Vx k h → Fin n → Prop} {p : Pos (Vx k h) n}
    (hcol : ∀ w ∈ Fset k h c, ∀ x, p w = some x → Q w x) (v : Vx k h) (y : Fin n) :
    ∀ w ∈ Fset k h c, ∀ x, play p v y w = some x → (w = v ∧ x = y) ∨ Q w x := by
  intro w hw x hx
  rcases play_some_cases hx with h' | h'
  · exact Or.inl h'
  · exact Or.inr (hcol w hw x h')

lemma blank_of_col {Q : Vx k h → Fin n → Prop} {p : Pos (Vx k h) n}
    (hcol : ∀ w ∈ Fset k h c, ∀ x, p w = some x → Q w x) {w : Vx k h} (hw : w ∈ Fset k h c)
    (hQ : ∀ x, ¬ Q w x) : p w = none := by
  rcases hp : p w with _ | x
  · rfl
  · exact absurd (hcol w hw x hp) (hQ x)

/-- The exceptional configuration: Bob's two moves put `c0` and `pc` in one part of a core. -/
def ExcC (c : Fin 3) (c0 pc : Fin n) (v v' : Vx k h) (a0 e : Fin n) : Prop :=
  ∃ (L : Leaf k h) (q1 q2 : LPos), q1.IsCore ∧ q2.IsCore ∧ ¬ LAdj q1 q2 ∧ v = L.v c q1 ∧
    v' = L.v c q2 ∧ a0 ≠ e ∧ (a0 = c0 ∨ a0 = pc) ∧ (e = c0 ∨ e = pc)

lemma exists_l {v' : Vx k h} : ∃ l : Fin 3, l ≠ 0 ∧ u c l ≠ v' := by
  by_cases h1 : u c 1 = v'
  · exact ⟨2, by decide, fun h2 => by rw [← h1] at h2; simp at h2⟩
  · exact ⟨1, by decide, h1⟩

section CaseC
variable {pc a0 e : Fin n} {v v' : Vx k h}

/-- Hypotheses on the position after Bob's second move in case C. -/
structure MidC (c : Fin 3) (c0 pc : Fin n) (v v' : Vx k h) (a0 e : Fin n) (p : Pos (Vx k h) n) :
    Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  hu0 : p (u c 0) = some pc
  hpc : pc ≠ c0
  hT : ColorsIn c p {e, pc, a0, c0}
  hforb : forb (Gr k h) p (b c) ⊆ {e, pc, c0}
  hcol : ∀ w ∈ Fset k h c, ∀ x, p w = some x →
    (w = v ∧ x = a0) ∨ (w = v' ∧ x = e) ∨ (w = u c 0 ∧ x = pc)
  hodd : ¬ Even (blanks (Fset k h c) p)
  hvU : ∀ j, v ≠ u c j
  hv : p v = some a0
  hv' : p v' = some e

lemma MidC.leaf {M : MidC c c0 pc v v' a0 e p} {L : Leaf k h} {q : LPos} {x : Fin n}
    (hx : p (L.v c q) = some x) : (L.v c q = v ∧ x = a0) ∨ (L.v c q = v' ∧ x = e) := by
  rcases M.hcol _ leaf_mem x hx with h' | h' | ⟨h', -⟩
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' leaf_ne_u

lemma open_C_ord (hn6 : 6 ≤ n) (M : MidC c c0 pc v v' a0 e p)
    (hnexc : ¬ ExcC c c0 pc v v' a0 e) : AliceWinsIn (Gr k h) (Fset k h c) true p := by
  obtain ⟨l, hl0, hlv⟩ := exists_l (c := c) (v' := v')
  have hn3 : p (u c l) = none := by
    refine blank_of_col M.hcol (by simp) (fun x => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · exact M.hvU l h'.symm
    · exact hlv h'
    · simp at h'; exact hl0 h'
  obtain ⟨q, hqe, hqp, hqa, hq0⟩ := fresh4 (by omega) e pc a0 c0
  have hl4 : Legal (Gr k h) p (u c l) q := M.hT.legal_fresh (by simp) hn3 (by simp [hqe, hqp, hqa, hq0])
  refine AliceWinsIn.alice _ _ (M.hT.not_blocked (lt_of_le_of_lt Finset.card_le_four (by omega)))
    (by simp) hl4 ?_
  have key : ∀ (L : Leaf k h) q' x, play p (u c l) q (L.v c q') = some x →
      (L.v c q' = v ∧ x = a0) ∨ (L.v c q' = v' ∧ x = e) := by
    intro L q' x hx
    rw [play_ne _ leaf_ne_u] at hx
    exact M.leaf hx
  refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨M.proper.play hl4, play_of_some hl4 M.hz,
    ⟨0, play_of_some hl4 M.hu0⟩, ⟨l, play_self _ _ _⟩, Ne.symm M.hpc, Ne.symm hq0, Ne.symm hqp⟩,
    ?_, ?_, Odd.blanks_play (by simp) hn3 M.hodd⟩
  · intro L
    by_cases hS : Safe c ⟨c0, pc, q⟩ (play p (u c l) q) L
    · exact Or.inl hS
    right
    intro q1 q2 a1 a2 hq1 hq2 h1 h2 hP1 hP2
    have mixed : ∀ q1 q2 : LPos, q1.IsCore → q2.IsCore → L.v c q1 = v → L.v c q2 = v' →
        Cfg21.P ⟨c0, pc, q⟩ a0 → Cfg21.P ⟨c0, pc, q⟩ e → a0 = e := by
      intro q1 q2 hq1 hq2 e1 e2 hP1 hP2
      by_contra hne
      have hP1' : a0 = c0 ∨ a0 = pc := by
        rcases hP1 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h'.symm hqa
      have hP2' : e = c0 ∨ e = pc := by
        rcases hP2 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h'.symm hqe
      by_cases hadj : LAdj q1 q2
      · refine hS (safe_of_opp hq1 hq2 hadj (a := a0) (a' := e) ?_ ?_ hP1 hP2)
        · rw [e1]; exact play_of_some hl4 M.hv
        · rw [e2]; exact play_of_some hl4 M.hv'
      · exact hnexc ⟨L, q1, q2, hq1, hq2, hadj, e1.symm, e2.symm, hne, hP1', hP2'⟩
    rcases key L q1 a1 h1 with ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;>
      rcases key L q2 a2 h2 with ⟨e2, rfl⟩ | ⟨e2, rfl⟩
    · rfl
    · exact mixed q1 q2 hq1 hq2 e1 e2 hP1 hP2
    · exact (mixed q2 q1 hq2 hq1 e2 e1 hP2 hP1).symm
    · rfl
  · by_cases hb4 : play p (u c l) q (b c) = none
    · right
      exact (Finset.card_le_card (forb_sub_play M.hforb _ _)).trans Finset.card_le_four
    · left; exact hb4


lemma fin3_third : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
    ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ ∀ i, i = i1 ∨ i = i2 ∨ i = i3 := by decide

lemma isW_leaf_core {L : Leaf k h} {q : LPos} (hq : q.IsCore) : ¬ IsW c (L.v c q) := by
  simp only [Leaf.v, isW_lf, true_and]; exact not_sat_of_core hq

/-- The key fact after the exceptional core: other leaves carry only Bob's latest move. -/
lemma MidC.other_leaf (M : MidC c c0 pc v v' a0 e p) {L L' : Leaf k h} (hL : L' ≠ L)
    (hv : ∃ q, v = L.v c q) (hv' : ∃ q, v' = L.v c q) {w : Vx k h} {d : Fin n} (hw : ∃ q, w = L.v c q)
    {v'' : Vx k h} {e'' : Fin n} {l : Fin 3} {qq : Fin n} {q' : LPos} {y : Fin n}
    (hy : play (play (play p w d) v'' e'') (u c l) qq (L'.v c q') = some y) :
    L'.v c q' = v'' ∧ y = e'' := by
  rw [play_ne _ leaf_ne_u] at hy
  rcases play_some_cases hy with h' | hy
  · exact h'
  rcases play_some_cases hy with ⟨h', -⟩ | hy
  · obtain ⟨q, rfl⟩ := hw; exact absurd (Leaf.v_eq_v.mp h').1 hL
  rcases M.leaf hy with ⟨h', -⟩ | ⟨h', -⟩
  · obtain ⟨q, rfl⟩ := hv; exact absurd (Leaf.v_eq_v.mp h').1 hL
  · obtain ⟨q, rfl⟩ := hv'; exact absurd (Leaf.v_eq_v.mp h').1 hL

lemma open_C_excX (hn6 : 6 ≤ n) (M : MidC c c0 pc v v' a0 e p) {L : Leaf k h} {i1 i2 : Fin 3}
    (hv : v = L.v c (.x i1)) (hv' : v' = L.v c (.x i2)) (hne : a0 ≠ e) (ha : a0 = c0 ∨ a0 = pc)
    (he : e = c0 ∨ e = pc) : AliceWinsIn (Gr k h) (Fset k h c) true p := by
  have hi12 : i1 ≠ i2 := by
    rintro rfl; have := M.hv; rw [hv, ← hv', M.hv'] at this; exact hne (Option.some_inj.mp this).symm
  obtain ⟨i3, h31, h32, hall⟩ := fin3_third i1 i2 hi12
  have hc0 : ∃ i0, p (L.v c (.x i0)) = some c0 := by
    rcases ha with ha | ha
    · exact ⟨i1, hv ▸ ha ▸ M.hv⟩
    · rcases he with he | he
      · exact ⟨i2, hv' ▸ he ▸ M.hv'⟩
      · exact absurd (ha.trans he.symm) hne
  obtain ⟨i0, hi0⟩ := hc0
  have hn3 : p (L.v c (.x i3)) = none := by
    refine blank_of_col M.hcol leaf_mem (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · rw [hv, Leaf.v_inj] at h'; simp at h'; exact h31 h'
    · rw [hv', Leaf.v_inj] at h'; simp at h'; exact h32 h'
    · exact leaf_ne_u h'
  have hl4 : Legal (Gr k h) p (L.v c (.x i3)) c0 := legal_x_of_x M.proper hi0 hn3
  have hT' : ColorsIn c p {pc, c0} := M.hT.mono (by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> tauto)
  refine AliceWinsIn.alice _ _ (hT'.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    leaf_mem hl4 ?_
  set p4 := play p (L.v c (.x i3)) c0 with hp4
  have hT4 : ColorsIn c p4 {c0, pc, c0} := hT'.play _ _
  refine AliceWinsIn.bob (hT4.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_
  intro v'' hv'' e'' hl5
  set p5 := play p4 v'' e'' with hp5
  have hT5 : ColorsIn c p5 {e'', c0, pc, c0} := hT4.play _ _
  obtain ⟨l, hl0, hlv⟩ := exists_l (c := c) (v' := v'')
  have hn5 : p5 (u c l) = none := by
    refine play_none_of ?_ hlv
    rw [hp4, play_ne _ (Ne.symm leaf_ne_u)]
    refine blank_of_col M.hcol (by simp) (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · exact M.hvU l h'.symm
    · rw [hv'] at h'; exact leaf_ne_u h'.symm
    · simp at h'; exact hl0 h'
  obtain ⟨q, hqe, hq0, hqp⟩ := fresh3 (by omega) e'' c0 pc
  have hl6 : Legal (Gr k h) p5 (u c l) q := hT5.legal_fresh (by simp) hn5 (by simp [hqe, hq0, hqp])
  refine AliceWinsIn.alice _ _ (hT5.not_blocked (lt_of_le_of_lt Finset.card_le_four (by omega)))
    (by simp) hl6 ?_
  have lift : ∀ w y, p w = some y → play p5 (u c l) q w = some y := fun w y hw =>
    play_of_some hl6 (play_of_some hl5 (play_of_some hl4 hw))
  refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨(((M.proper.play hl4).play hl5).play hl6), lift _ _ M.hz,
    ⟨0, lift _ _ M.hu0⟩, ⟨l, play_self _ _ _⟩, Ne.symm M.hpc, Ne.symm hq0, Ne.symm hqp⟩, ?_, ?_, ?_⟩
  · intro L'
    by_cases hL : L' = L
    · subst hL; left
      have hx6 : ∀ i, ∃ y, (y = c0 ∨ y = pc) ∧ play p5 (u c l) q (L'.v c (.x i)) = some y := by
        intro i
        rcases hall i with rfl | rfl | rfl
        · exact ⟨a0, ha, lift _ _ (hv ▸ M.hv)⟩
        · exact ⟨e, he, lift _ _ (hv' ▸ M.hv')⟩
        · exact ⟨c0, Or.inl rfl, play_of_some hl6 (play_of_some hl5 (play_self _ _ _))⟩
      have hx6' : ∀ i, play p5 (u c l) q (L'.v c (.x i)) ≠ none := by
        intro i; obtain ⟨y, -, hy⟩ := hx6 i; rw [hy]; simp
      refine ⟨⟨i1, hx6' i1⟩, Or.inr (Or.inr ⟨hx6', q, Or.inr (Or.inr rfl), fun i hi => ?_⟩)⟩
      obtain ⟨y, hy, hy'⟩ := hx6 i
      rw [hy'] at hi; cases hi
      rcases hy with hy | hy
      · exact hq0 hy
      · exact hqp hy
    · right
      intro q1 q2 a1 a2 _ _ h1 h2 _ _
      rw [(M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h1).2, (M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h2).2]
  · by_cases hb6 : play p5 (u c l) q (b c) = none
    · right
      have hsub : forb (Gr k h) (play p5 (u c l) q) (b c) ⊆ {q, e'', pc, c0} := by
        intro y hy
        have := forb_sub_play (forb_sub_play (forb_sub_play M.hforb _ _) _ _) _ _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases he with rfl | rfl <;> tauto
      exact (Finset.card_le_card hsub).trans Finset.card_le_four
    · left; exact hb6
  · exact Odd.blanks_play (by simp) hn5 (Even.blanks_play hv'' hl5.1
      (Odd.blanks_play leaf_mem hn3 M.hodd))

lemma open_C_excY (hn6 : 6 ≤ n) (M : MidC c c0 pc v v' a0 e p) {L : Leaf k h} {j1 j2 : Fin 7}
    (hv : v = L.v c (.y j1)) (hv' : v' = L.v c (.y j2)) (hne : a0 ≠ e) (ha : a0 = c0 ∨ a0 = pc)
    (he : e = c0 ∨ e = pc) : AliceWinsIn (Gr k h) (Fset k h c) true p := by
  have hn3 : p (L.v c (.x 0)) = none := by
    refine blank_of_col M.hcol leaf_mem (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · rw [hv, Leaf.v_inj] at h'; cases h'
    · rw [hv', Leaf.v_inj] at h'; cases h'
    · exact leaf_ne_u h'
  have hT' : ColorsIn c p {pc, c0} := M.hT.mono (by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> tauto)
  obtain ⟨d, hdp, hd0⟩ := fresh2 (by omega) pc c0
  have hl4 : Legal (Gr k h) p (L.v c (.x 0)) d := hT'.legal_fresh leaf_mem hn3 (by simp [hdp, hd0])
  refine AliceWinsIn.alice _ _ (hT'.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    leaf_mem hl4 ?_
  set p4 := play p (L.v c (.x 0)) d with hp4
  have hT4 : ColorsIn c p4 {d, pc, c0} := hT'.play _ _
  refine AliceWinsIn.bob (hT4.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_
  intro v'' hv'' e'' hl5
  set p5 := play p4 v'' e'' with hp5
  have hT5 : ColorsIn c p5 {e'', d, pc, c0} := hT4.play _ _
  obtain ⟨l, hl0, hlv⟩ := exists_l (c := c) (v' := v'')
  have hn5 : p5 (u c l) = none := by
    refine play_none_of ?_ hlv
    rw [hp4, play_ne _ (Ne.symm leaf_ne_u)]
    refine blank_of_col M.hcol (by simp) (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · exact M.hvU l h'.symm
    · rw [hv'] at h'; exact leaf_ne_u h'.symm
    · simp at h'; exact hl0 h'
  obtain ⟨q, hq0, hqp, hl6, hqd⟩ : ∃ q, q ≠ c0 ∧ q ≠ pc ∧ Legal (Gr k h) p5 (u c l) q ∧
      (q = d ∨ e'' = d) := by
    by_cases hW : IsW c v'' ∧ e'' = d
    · obtain ⟨q, hqd, hqp, hq0⟩ := fresh3 (by omega) d pc c0
      refine ⟨q, hq0, hqp, hT5.legal_fresh (by simp) hn5 ?_, Or.inr hW.2⟩
      rw [hW.2]; simp [hqd, hqp, hq0]
    · refine ⟨d, hd0, hdp, ⟨hn5, fun w hw hwd => ?_⟩, Or.inl rfl⟩
      have hwW := adj_u.mp hw
      rcases play_some_cases hwd with ⟨rfl, rfl⟩ | hwd
      · exact hW ⟨hwW, rfl⟩
      rcases play_some_cases hwd with ⟨rfl, -⟩ | hwd
      · exact isW_leaf_core (isCore_x 0) hwW
      rcases M.hcol w (isW_inF hwW) d hwd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hv] at hwW; exact isW_leaf_core (isCore_y _) hwW
      · rw [hv'] at hwW; exact isW_leaf_core (isCore_y _) hwW
      · exact not_isW_u hwW
  refine AliceWinsIn.alice _ _ (hT5.not_blocked (lt_of_le_of_lt Finset.card_le_four (by omega)))
    (by simp) hl6 ?_
  have lift : ∀ w y, p w = some y → play p5 (u c l) q w = some y := fun w y hw =>
    play_of_some hl6 (play_of_some hl5 (play_of_some hl4 hw))
  refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨(((M.proper.play hl4).play hl5).play hl6), lift _ _ M.hz,
    ⟨0, lift _ _ M.hu0⟩, ⟨l, play_self _ _ _⟩, Ne.symm M.hpc, Ne.symm hq0, Ne.symm hqp⟩, ?_, ?_, ?_⟩
  · intro L'
    by_cases hL : L' = L
    · subst hL; left
      have hx0 : play p5 (u c l) q (L'.v c (.x 0)) = some d :=
        play_of_some hl6 (play_of_some hl5 (play_self _ _ _))
      refine ⟨⟨0, by rw [hx0]; simp⟩, Or.inr (Or.inl ?_)⟩
      rcases ha with ha | ha
      · exact ⟨j1, c0, lift _ _ (hv ▸ ha ▸ M.hv), Or.inl rfl⟩
      · rcases he with he | he
        · exact ⟨j2, c0, lift _ _ (hv' ▸ he ▸ M.hv'), Or.inl rfl⟩
        · exact absurd (ha.trans he.symm) hne
    · right
      intro q1 q2 a1 a2 _ _ h1 h2 _ _
      rw [(M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h1).2, (M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h2).2]
  · by_cases hb6 : play p5 (u c l) q (b c) = none
    · right
      have hsub := forb_sub_play (forb_sub_play (forb_sub_play M.hforb (L.v c (.x 0)) d) v'' e'')
        (u c l) q
      rcases hqd with rfl | rfl
      · have h4 : forb (Gr k h) (play p5 (u c l) q) (b c) ⊆ {e'', q, pc, c0} := by
          intro y hy; have := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases he with rfl | rfl <;> tauto
        exact (Finset.card_le_card h4).trans Finset.card_le_four
      · have h4 : forb (Gr k h) (play p5 (u c l) q) (b c) ⊆ {q, e'', pc, c0} := by
          intro y hy; have := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases he with rfl | rfl <;> tauto
        exact (Finset.card_le_card h4).trans Finset.card_le_four
    · left; exact hb6
  · exact Odd.blanks_play (by simp) hn5 (Even.blanks_play hv'' hl5.1
      (Odd.blanks_play leaf_mem hn3 M.hodd))


end CaseC

/-- Case C of the opening: Bob starts outside `U`. -/
lemma open_caseC (hn6 : 6 ≤ n) (H : Start c c0 p) {v : Vx k h} (hv : v ∈ Fset k h c)
    (hvU : ∀ j, v ≠ u c j) {a0 : Fin n} (hl : Legal (Gr k h) p v a0) :
    AliceWinsIn (Gr k h) (Fset k h c) true (play p v a0) := by
  set p1 := play p v a0 with hp1
  have hT1 : ColorsIn c p1 {a0, c0} := H.colorsIn.play _ _
  have hn1 : p1 (u c 0) = none := play_none_of (H.blank _ (by simp)) (fun h' => hvU 0 h'.symm)
  obtain ⟨pc, hpc, hl2, hbadj⟩ : ∃ pc, pc ≠ c0 ∧ Legal (Gr k h) p1 (u c 0) pc ∧
      ((Gr k h).Adj (b c) v → a0 = c0 ∨ a0 = pc) := by
    by_cases hc : a0 ≠ c0 ∧ ¬ IsW c v
    · refine ⟨a0, hc.1, ⟨hn1, fun w hw hwa => ?_⟩, fun _ => Or.inr rfl⟩
      have hwW := adj_u.mp hw
      rcases play_some_cases hwa with ⟨rfl, -⟩ | hwa
      · exact hc.2 hwW
      · rw [H.blank w (isW_inF hwW)] at hwa; cases hwa
    · obtain ⟨pc, hpa, hp0⟩ := fresh2 (by omega) a0 c0
      refine ⟨pc, hp0, hT1.legal_fresh (by simp) hn1 (by simp [hpa, hp0]), fun hadj => ?_⟩
      by_cases ha0 : a0 = c0
      · exact Or.inl ha0
      · exact absurd hadj (not_adj_b_of_isW (by by_contra hW; exact hc ⟨ha0, hW⟩))
  refine AliceWinsIn.alice _ _ (hT1.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    (by simp) hl2 ?_
  set p2 := play p1 (u c 0) pc with hp2
  have hT2 : ColorsIn c p2 {pc, a0, c0} := hT1.play _ _
  have hforb2 : forb (Gr k h) p2 (b c) ⊆ {pc, c0} := by
    by_cases hadj : (Gr k h).Adj (b c) v
    · intro y hy
      have := forb_sub_play (forb_sub_play H.forb_b v a0) (u c 0) pc hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases hbadj hadj with rfl | rfl <;> tauto
    · have := forb_sub_play (forb_sub_play_na H.forb_b hadj a0) (u c 0) pc
      exact this
  refine AliceWinsIn.bob (hT2.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_
  intro v' hv' e hl3
  have hcol0 : ∀ w ∈ Fset k h c, ∀ x, p w = some x → False := by
    intro w hw x hx; rw [H.blank w hw] at hx; cases hx
  have hcol3 := col_play (col_play (col_play hcol0 v a0) (u c 0) pc) v' e
  have M : MidC c c0 pc v v' a0 e (play p2 v' e) := by
    refine ⟨((H.proper.play hl).play hl2).play hl3,
      play_of_some hl3 (play_of_some hl2 (play_of_some hl H.hz)),
      play_of_some hl3 (play_self _ _ _), hpc, hT2.play _ _, ?_, ?_,
      Even.blanks_play hv' hl3.1 (even2 H.par hv hl.1 (by simp) hl2.1), hvU,
      play_of_some hl3 (play_of_some hl2 (play_self _ _ _)), play_self _ _ _⟩
    · exact forb_sub_play hforb2 _ _
    · intro w hw x hx
      rcases hcol3 w hw x hx with h' | h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact h'.elim
  by_cases hexc : ExcC c c0 pc v v' a0 e
  · obtain ⟨L, q1, q2, hq1, hq2, hadj, rfl, rfl, hne, ha, he⟩ := hexc
    cases q1 with
    | x i1 =>
      cases q2 with
      | x i2 => exact open_C_excX hn6 M rfl rfl hne ha he
      | y j2 => exact absurd (Or.inl trivial) hadj
      | _ => simp at hq2
    | y j1 =>
      cases q2 with
      | x i2 => exact absurd (Or.inr trivial) hadj
      | y j2 => exact open_C_excY hn6 M rfl rfl hne ha he
      | _ => simp at hq2
    | _ => simp at hq1
  · exact open_C_ord hn6 M hexc

/-- **Section 2.3.** From a blank copy with the hub colored `c0`, Alice (with `6 ≤ n ≤ k`
colors) wins the game restricted to the copy, Bob to move. -/
theorem Start.win (hn6 : 6 ≤ n) (hnk : n ≤ k) (H : Start c c0 p) :
    AliceWinsIn (Gr k h) (Fset k h c) false p := by
  refine AliceWinsIn.bob (H.colorsIn.not_blocked (by simp; omega)) ?_
  intro v hv a0 hl
  by_cases hU : ∃ j, v = u c j
  · obtain ⟨j, rfl⟩ := hU
    by_cases ha : a0 = c0
    · subst ha; exact open_caseA hn6 hnk H hl
    · exact open_caseB hn6 H hl ha
  · push Not at hU
    exact open_caseC hn6 H hv hU hl

end ZhuColoringGame

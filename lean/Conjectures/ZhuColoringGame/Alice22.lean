import Conjectures.ZhuColoringGame.Alice21

/-!
# Section 2.2: Alice's defense with two protected colors and `m` remaining colors
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

/-- The colors of Section 2.2: `c0` (hub), `pp` (the nonzero color on `U`), `f` (color of `b`). -/
structure Cfg22 (n : ℕ) where
  c0 : Fin n
  pp : Fin n
  f : Fin n

/-- The remaining colors `C`. -/
def Cfg22.Cs (C : Cfg22 n) (e : Fin n) : Prop := e ≠ C.c0 ∧ e ≠ C.pp ∧ e ≠ C.f

section
variable (c : Fin 3) (C : Cfg22 n) (p : Pos (Vx k h) n)

/-- A color is assigned when it has been used on `A` or `B`. -/
def Assigned (e : Fin n) : Prop := ∃ i, p (Vx.a c i) = some e ∨ p (bb c i) = some e

open Classical in
/-- Unassigned colors of `C`. -/
noncomputable def unas : Finset (Fin n) := univ.filter (fun e => C.Cs e ∧ ¬ Assigned c p e)

open Classical in
/-- Number of blank vertices of `A`. -/
noncomputable def blA : ℕ := (univ.filter (fun i : Fin (k - 3) => p (Vx.a c i) = none)).card

open Classical in
/-- Number of blank vertices of `B`. -/
noncomputable def blB : ℕ := (univ.filter (fun i : Fin (k - 3) => p (bb c i) = none)).card

/-- The invariant of Section 2.2, apart from the side and parity conditions. -/
structure Pre22 : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some C.c0
  hU : ∀ i, p (u c i) = some C.c0 ∨ p (u c i) = some C.pp
  hUp : ∃ i, p (u c i) = some C.pp
  hpc : C.pp ≠ C.c0
  hb : p (b c) = some C.f
  cntA : (unas c C p).card ≤ blA c p
  cntB : (unas c C p).card ≤ blB c p
  hun : ∀ e, C.Cs e → ¬ Assigned c p e → ∀ (L : Leaf k h) q, p (L.v c q) ≠ some e
  hcoreA : ∀ (L : Leaf k h) q e, q.IsCore → p (L.v c q) = some e → C.Cs e →
    ∃ i, p (Vx.a c i) = some e

/-- In a started core with only one represented part, that part avoids `c0` and `pp`. -/
def Sides22 : Prop :=
  (∀ L : Leaf k h, (∀ j, p (L.v c (.y j)) = none) →
    ∀ i, p (L.v c (.x i)) ≠ some C.c0 ∧ p (L.v c (.x i)) ≠ some C.pp) ∧
  (∀ L : Leaf k h, (∀ i, p (L.v c (.x i)) = none) →
    ∀ j, p (L.v c (.y j)) ≠ some C.c0 ∧ p (L.v c (.y j)) ≠ some C.pp)

/-- The invariant of Section 2.2 before Bob's turns. -/
structure Inv22 : Prop where
  pre : Pre22 c C p
  sides : Sides22 c C p
  par : Even (blanks (Fset k h c) p)

end

variable {c : Fin 3} {C : Cfg22 n} {p : Pos (Vx k h) n}

/-! ### Counting lemmas -/

lemma Assigned.play {e : Fin n} (hA : Assigned c p e) {v : Vx k h} {a' : Fin n} (hv : p v = none) :
    Assigned c (play p v a') e := by
  obtain ⟨i, hi | hi⟩ := hA
  · exact ⟨i, Or.inl (play_keep hv hi)⟩
  · exact ⟨i, Or.inr (play_keep hv hi)⟩

lemma unas_play_subset {v : Vx k h} {a' : Fin n} (hv : p v = none) :
    unas c C (play p v a') ⊆ unas c C p := by
  classical
  intro e he
  simp only [unas, mem_filter, mem_univ, true_and] at he ⊢
  exact ⟨he.1, fun h' => he.2 (h'.play hv)⟩

lemma assigned_play_off {v : Vx k h} {a' e : Fin n} (hvA : ∀ i, v ≠ Vx.a c i)
    (hvB : ∀ i, v ≠ bb c i) : Assigned c (play p v a') e ↔ Assigned c p e := by
  unfold Assigned
  simp only [play_ne _ (fun h => hvA _ h.symm), play_ne _ (fun h => hvB _ h.symm)]

lemma unas_play_off {v : Vx k h} {a' : Fin n} (hvA : ∀ i, v ≠ Vx.a c i)
    (hvB : ∀ i, v ≠ bb c i) : unas c C (play p v a') = unas c C p := by
  classical
  ext e; simp only [unas, mem_filter, mem_univ, true_and, assigned_play_off hvA hvB]

lemma assigned_play_AB {v : Vx k h} {a' e : Fin n} (hv : p v = none)
    (hvAB : (∃ i, v = Vx.a c i) ∨ ∃ i, v = bb c i) :
    Assigned c (play p v a') e ↔ Assigned c p e ∨ e = a' := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · rcases play_eq_some.mp hi with ⟨-, rfl⟩ | ⟨-, hi⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Or.inl hi⟩
    · rcases play_eq_some.mp hi with ⟨-, rfl⟩ | ⟨-, hi⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Or.inr hi⟩
  · rintro (h' | rfl)
    · exact h'.play hv
    · rcases hvAB with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨i, Or.inl (play_self _ _ _)⟩
      · exact ⟨i, Or.inr (play_self _ _ _)⟩

lemma unas_play_AB {v : Vx k h} {a' : Fin n} (hv : p v = none)
    (hvAB : (∃ i, v = Vx.a c i) ∨ ∃ i, v = bb c i) :
    unas c C (play p v a') = (unas c C p).erase a' := by
  classical
  ext e
  simp only [unas, mem_filter, mem_univ, true_and, mem_erase, assigned_play_AB hv hvAB]
  tauto

lemma blA_play_A {i : Fin (k - 3)} {a' : Fin n} (hn : p (Vx.a c i) = none) :
    blA c (play p (Vx.a c i) a') + 1 = blA c p := by
  classical
  unfold blA
  have : univ.filter (fun j : Fin (k - 3) => play p (Vx.a c i) a' (Vx.a c j) = none) =
      (univ.filter (fun j : Fin (k - 3) => p (Vx.a c j) = none)).erase i := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, play_eq_none, ne_eq,
      Vx.a.injEq, true_and]
  rw [this, card_erase_add_one (by simpa using hn)]

lemma blA_play_off {v : Vx k h} {a' : Fin n} (hv : ∀ i, v ≠ Vx.a c i) :
    blA c (play p v a') = blA c p := by
  classical
  unfold blA; congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, play_ne _ (fun h => hv _ h.symm)]

lemma blB_play_B {i : Fin (k - 3)} {a' : Fin n} (hn : p (bb c i) = none) :
    blB c (play p (bb c i) a') + 1 = blB c p := by
  classical
  unfold blB
  have : univ.filter (fun j : Fin (k - 3) => play p (bb c i) a' (bb c j) = none) =
      (univ.filter (fun j : Fin (k - 3) => p (bb c j) = none)).erase i := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, play_eq_none, ne_eq,
      Vx.bb.injEq, true_and]
  rw [this, card_erase_add_one (by simpa using hn)]

lemma blB_play_off {v : Vx k h} {a' : Fin n} (hv : ∀ i, v ≠ bb c i) :
    blB c (play p v a') = blB c p := by
  classical
  unfold blB; congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, play_ne _ (fun h => hv _ h.symm)]

lemma exists_blank_A (h0 : 0 < blA c p) : ∃ i, p (Vx.a c i) = none := by
  classical
  obtain ⟨i, hi⟩ := card_pos.mp h0
  exact ⟨i, by simpa using hi⟩

lemma exists_blank_B (h0 : 0 < blB c p) : ∃ i, p (bb c i) = none := by
  classical
  obtain ⟨i, hi⟩ := card_pos.mp h0
  exact ⟨i, by simpa using hi⟩

lemma mem_unas {e : Fin n} : e ∈ unas c C p ↔ C.Cs e ∧ ¬ Assigned c p e := by
  classical
  simp [unas]

/-! ### Basic consequences of the invariant -/

lemma Pre22.f_ne_c0 (hP : Pre22 c C p) : C.f ≠ C.c0 := fun h =>
  hP.proper _ _ _ (adj_b.mpr (Or.inl rfl)) hP.hb (by rw [h]; exact hP.hz)

lemma Pre22.f_ne_pp (hP : Pre22 c C p) : C.f ≠ C.pp := fun h => by
  obtain ⟨i, hi⟩ := hP.hUp
  exact hP.proper _ _ _ (adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hP.hb (by rw [h]; exact hi)

lemma Pre22.W_ne_c0 (hP : Pre22 c C p) {y : Vx k h} (hy : IsW c y) : p y ≠ some C.c0 :=
  isW_ne_hub hP.proper hP.hz hy

lemma Pre22.W_ne_pp (hP : Pre22 c C p) {y : Vx k h} (hy : IsW c y) : p y ≠ some C.pp := by
  obtain ⟨i, hi⟩ := hP.hUp; exact isW_ne_U hP.proper hi hy

lemma Pre22.core_cases (hP : Pre22 c C p) {L : Leaf k h} {q : LPos} (hq : q.IsCore) {e : Fin n}
    (he : p (L.v c q) = some e) : e = C.c0 ∨ e = C.pp ∨ C.Cs e := by
  by_cases h0 : e = C.c0
  · exact Or.inl h0
  by_cases h1 : e = C.pp
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ⟨h0, h1, fun hf => ?_⟩)
  have hadj : (Gr k h).Adj (L.v c q) (b c) := (adj_core hq).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact hP.proper _ _ _ hadj he (hf ▸ hP.hb)

lemma Pre22.sat_ne (hP : Pre22 c C p) {L : Leaf k h} {q s : LPos} (hq : q.IsCore) {e : Fin n}
    (he : p (L.v c q) = some e) (hs : s.IsSat) : p (L.v c s) ≠ some e := by
  have hW : IsW c (L.v c s) := ⟨rfl, hs⟩
  rcases hP.core_cases hq he with rfl | rfl | hCs
  · exact hP.W_ne_c0 hW
  · exact hP.W_ne_pp hW
  · obtain ⟨i, hi⟩ := hP.hcoreA L q e hq he hCs
    exact hP.proper _ _ _ (adj_a.mpr (Or.inr ⟨L.t, L.w, L.hw, s, hs, rfl⟩)) hi

lemma Pre22.legal_part (hP : Pre22 c C p) {L : Leaf k h} {q q' : LPos} (hq : q.IsCore)
    (hq' : q'.IsCore) (hpart : ¬ LAdj q q') {e : Fin n} (he : p (L.v c q') = some e)
    (hn : p (L.v c q) = none) : Legal (Gr k h) p (L.v c q) e :=
  legal_same_part hP.proper hq hq' hpart he hn (fun s hs _ => hP.sat_ne hq' he hs)

lemma Pre22.legal_core_c0 (hP : Pre22 c C p) {L : Leaf k h} {q : LPos} (hq : q.IsCore)
    (hn : p (L.v c q) = none) (hopp : ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') ≠ some C.c0) :
    Legal (Gr k h) p (L.v c q) C.c0 := by
  refine ⟨hn, fun y hy => ?_⟩
  rcases core_nbr hq hy with ⟨q', hq', hqq', rfl⟩ | hW
  · exact hopp q' hq' hqq'
  · exact hP.W_ne_c0 hW

lemma Pre22.legal_A_c0 (hP : Pre22 c C p) {i : Fin (k - 3)} (hn : p (Vx.a c i) = none) :
    Legal (Gr k h) p (Vx.a c i) C.c0 := by
  refine ⟨hn, fun y hy => hP.W_ne_c0 ?_⟩
  rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, hq, rfl⟩
  · exact rfl
  · exact ⟨rfl, hq⟩

/-- Opposite parts: own part blank means the other part avoids `c0`. -/
lemma Sides22.opp_ne (hS : Sides22 c C p) {L : Leaf k h} {q : LPos} (hq : q.IsCore)
    (hown : ∀ q', q'.IsCore → ¬ LAdj q q' → p (L.v c q') = none) :
    ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') ≠ some C.c0 ∧ p (L.v c q') ≠ some C.pp := by
  intro q' hq' hqq'
  cases q with
  | x i =>
    obtain ⟨j, rfl⟩ : ∃ j, q' = .y j := by
      rcases ladj_x.mp hqq' with h' | rfl
      · exact h'
      · exact absurd hq' (by simp)
    exact hS.2 L (fun i' => hown (.x i') (by simp) (by simp [LAdj, Adj0])) j
  | y j =>
    obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
      rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
      · exact h'
      · exact absurd hq' (by simp)
    exact hS.1 L (fun j' => hown (.y j') (by simp) (by simp [LAdj, Adj0])) i
  | sx => exact absurd hq (by simp)
  | sp _ => exact absurd hq (by simp)

theorem Inv22.not_blocked (hI : Inv22 c C p) : ¬ BlockedIn (Gr k h) (Fset k h c) p := by
  rintro ⟨v, hv, hvn, hall⟩
  suffices ∃ e, Legal (Gr k h) p v e by
    obtain ⟨e, hl⟩ := this
    obtain ⟨w, hw, hwe⟩ := hall e
    exact hl.2 w hw hwe
  have hP := hI.pre
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L, q, hq, rfl⟩
  · rcases hP.hU i with h' | h' <;> rw [h'] at hvn <;> cases hvn
  · exact ⟨_, hP.legal_A_c0 hvn⟩
  · have hvb : v ≠ b c := fun h' => by rw [h', hP.hb] at hvn; cases hvn
    exact ⟨_, legal_color_b hP.proper hP.hb hW hvb hvn⟩
  · by_cases hrep : ∃ q', q'.IsCore ∧ ¬ LAdj q q' ∧ p (L.v c q') ≠ none
    · obtain ⟨q', hq', hpart, hne⟩ := hrep
      obtain ⟨e, he⟩ := opt_ne_none hne
      exact ⟨e, hP.legal_part hq hq' hpart he hvn⟩
    · push Not at hrep
      exact ⟨_, hP.legal_core_c0 hq hvn (fun q' hq' hqq' =>
        (hI.sides.opp_ne hq hrep q' hq' hqq').1)⟩

/-! ### Preservation -/

lemma Pre22.after (hP : Pre22 c C p) {v : Vx k h} {e : Fin n} (hl : Legal (Gr k h) p v e)
    (hcnt : (unas c C (play p v e)).card ≤ blA c (play p v e) ∧
      (unas c C (play p v e)).card ≤ blB c (play p v e))
    (hcs : C.Cs e → ¬ Assigned c p e → ∀ (L : Leaf k h) q, v ≠ L.v c q)
    (hcA : ∀ (L : Leaf k h) q, q.IsCore → v = L.v c q → C.Cs e → ∃ i, p (Vx.a c i) = some e) :
    Pre22 c C (play p v e) := by
  refine ⟨hP.proper.play hl, play_of_some hl hP.hz, fun i => ?_, ?_, hP.hpc,
    play_of_some hl hP.hb, hcnt.1, hcnt.2, ?_, ?_⟩
  · rcases hP.hU i with h' | h'
    · exact Or.inl (play_of_some hl h')
    · exact Or.inr (play_of_some hl h')
  · obtain ⟨i, hi⟩ := hP.hUp; exact ⟨i, play_of_some hl hi⟩
  · intro e' hCs hna L q h'
    rcases play_eq_some.mp h' with ⟨hvq, rfl⟩ | ⟨-, h''⟩
    · exact hcs hCs (fun ha => hna (ha.play hl.1)) L q hvq.symm
    · exact hP.hun e' hCs (fun ha => hna (ha.play hl.1)) L q h''
  · intro L q e' hq h' hCs
    rcases play_eq_some.mp h' with ⟨hvq, rfl⟩ | ⟨-, h''⟩
    · obtain ⟨i, hi⟩ := hcA L q hq hvq.symm hCs
      exact ⟨i, play_keep hl.1 hi⟩
    · obtain ⟨i, hi⟩ := hP.hcoreA L q e' hq h'' hCs
      exact ⟨i, play_keep hl.1 hi⟩

lemma Sides22.after (hS : Sides22 c C p) {v : Vx k h} {e : Fin n} (hv : p v = none)
    (hsX : ∀ (L : Leaf k h) i, v = L.v c (.x i) → (∀ j, p (L.v c (.y j)) = none) →
      e ≠ C.c0 ∧ e ≠ C.pp)
    (hsY : ∀ (L : Leaf k h) j, v = L.v c (.y j) → (∀ i, p (L.v c (.x i)) = none) →
      e ≠ C.c0 ∧ e ≠ C.pp) :
    Sides22 c C (play p v e) := by
  constructor
  · intro L hY i
    have hY' : ∀ j, p (L.v c (.y j)) = none := fun j => (play_eq_none.mp (hY j)).2
    by_cases hvx : L.v c (.x i) = v
    · rw [hvx, play_self]
      obtain ⟨h1, h2⟩ := hsX L i hvx.symm hY'
      exact ⟨fun h' => h1 (Option.some.inj h'), fun h' => h2 (Option.some.inj h')⟩
    · rw [play_ne _ hvx]; exact hS.1 L hY' i
  · intro L hX j
    have hX' : ∀ i, p (L.v c (.x i)) = none := fun i => (play_eq_none.mp (hX i)).2
    by_cases hvy : L.v c (.y j) = v
    · rw [hvy, play_self]
      obtain ⟨h1, h2⟩ := hsY L j hvy.symm hX'
      exact ⟨fun h' => h1 (Option.some.inj h'), fun h' => h2 (Option.some.inj h')⟩
    · rw [play_ne _ hvy]; exact hS.2 L hX' j

lemma Sides22.off (hS : Sides22 c C p) {v : Vx k h} {e : Fin n} (hv : p v = none)
    (hoff : ∀ (L : Leaf k h) q, q.IsCore → v ≠ L.v c q) : Sides22 c C (play p v e) :=
  hS.after hv (fun L i h' _ => absurd h' (hoff L _ (by simp)))
    (fun L j h' _ => absurd h' (hoff L _ (by simp)))

lemma lf_ne_A {L : Leaf k h} {q : LPos} {i : Fin (k - 3)} : L.v c q ≠ Vx.a c i := by simp [Leaf.v]
lemma lf_ne_B {L : Leaf k h} {q : LPos} {i : Fin (k - 3)} : L.v c q ≠ bb c i := by simp [Leaf.v]

/-- Assigning an unassigned color on a blank vertex of `A`. -/
lemma Pre22.assign_A (hP : Pre22 c C p) {e : Fin n} (he : e ∈ unas c C p) {i : Fin (k - 3)}
    (hi : p (Vx.a c i) = none) :
    Legal (Gr k h) p (Vx.a c i) e ∧ Pre22 c C (play p (Vx.a c i) e) := by
  obtain ⟨hCs, hna⟩ := mem_unas.mp he
  have hl : Legal (Gr k h) p (Vx.a c i) e := by
    refine ⟨hi, fun y hy => ?_⟩
    rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, hq, rfl⟩
    · rw [hP.hb]; exact fun h' => hCs.2.2 (Option.some.inj h').symm
    · exact hP.hun e hCs hna ⟨t, w, hw⟩ q
  refine ⟨hl, hP.after hl ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_A h'.symm)
    (fun L q _ h' _ => absurd h'.symm lf_ne_A)⟩
  · rw [unas_play_AB hi (Or.inl ⟨i, rfl⟩), card_erase_of_mem he]
    have := blA_play_A (a' := e) hi; have := hP.cntA; omega
  · rw [unas_play_AB hi (Or.inl ⟨i, rfl⟩), card_erase_of_mem he,
      blB_play_off (fun j => by simp)]
    have := hP.cntB; omega

/-- Assigning an unassigned color on a blank vertex of `B`. -/
lemma Pre22.assign_B (hP : Pre22 c C p) {e : Fin n} (he : e ∈ unas c C p) {i : Fin (k - 3)}
    (hi : p (bb c i) = none) :
    Legal (Gr k h) p (bb c i) e ∧ Pre22 c C (play p (bb c i) e) := by
  obtain ⟨hCs, hna⟩ := mem_unas.mp he
  have hl : Legal (Gr k h) p (bb c i) e := by
    refine ⟨hi, fun y hy => ?_⟩
    rcases adj_bb.mp hy with rfl | ⟨j, rfl⟩ | ⟨t, w, hw, q, hq, rfl⟩
    · rw [hP.hz]; exact fun h' => hCs.1 (Option.some.inj h').symm
    · rcases hP.hU j with h' | h' <;> rw [h']
      · exact fun h'' => hCs.1 (Option.some.inj h'').symm
      · exact fun h'' => hCs.2.1 (Option.some.inj h'').symm
    · exact hP.hun e hCs hna ⟨t, w, hw⟩ q
  refine ⟨hl, hP.after hl ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_B h'.symm)
    (fun L q _ h' _ => absurd h'.symm lf_ne_B)⟩
  · rw [unas_play_AB hi (Or.inr ⟨i, rfl⟩), card_erase_of_mem he,
      blA_play_off (fun j => by simp)]
    have := hP.cntA; omega
  · rw [unas_play_AB hi (Or.inr ⟨i, rfl⟩), card_erase_of_mem he]
    have := blB_play_B (a' := e) hi; have := hP.cntB; omega

/-! ### Free moves -/

/-- Vertices of untouched cores. -/
def UT (c : Fin 3) (p : Pos (Vx k h) n) : Set (Vx k h) :=
  {v | ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧ ∀ q', q'.IsCore → p (L.v c q') = none}

lemma exists_blank_off_UT (hodd : ¬ Even (blanks (Fset k h c) p)) :
    ∃ v ∈ Fset k h c, p v = none ∧ v ∉ UT c p := by
  by_contra hno
  push Not at hno
  apply hodd
  have : {v | v ∈ Fset k h c ∧ p v = none} = UT c p := by
    ext v; constructor
    · rintro ⟨hv, hn⟩; exact hno v hv hn
    · rintro ⟨L, q, hq, rfl, hall⟩; exact ⟨by simp [Leaf.v], hall q hq⟩
  unfold blanks; rw [this]
  refine even_ncard_of_sw ?_ (by rintro ⟨L, q, -, h', -⟩; simp [Leaf.v] at h')
  rintro _ ⟨L, q, hq, rfl, hall⟩
  exact ⟨L, q.swap, LPos.swap_core q hq, rfl, hall⟩

theorem Pre22.free (hP : Pre22 c C p) (hS : Sides22 c C p)
    (hodd : ¬ Even (blanks (Fset k h c) p)) :
    ∃ v' ∈ Fset k h c, ∃ e, Legal (Gr k h) p v' e ∧ Inv22 c C (play p v' e) := by
  by_cases hr : 0 < (unas c C p).card
  · obtain ⟨e, he⟩ := card_pos.mp hr
    obtain ⟨i, hi⟩ := exists_blank_A (lt_of_lt_of_le hr hP.cntA)
    obtain ⟨hl, hP'⟩ := hP.assign_A he hi
    exact ⟨_, by simp, e, hl, hP', hS.off hi (fun L q _ h' => (lf_ne_A h'.symm)),
      Odd.blanks_play (by simp) hi hodd⟩
  have hr0 : (unas c C p).card = 0 := by omega
  have hcnt0 : ∀ v e, p v = none → (unas c C (play p v e)).card ≤ blA c (play p v e) ∧
      (unas c C (play p v e)).card ≤ blB c (play p v e) := by
    intro v e hv
    have := card_le_card (unas_play_subset (c := c) (C := C) (a' := e) hv)
    omega
  have hcs0 : ∀ e, C.Cs e → ¬ Assigned c p e → False := by
    intro e hCs hna
    have : e ∈ unas c C p := mem_unas.mpr ⟨hCs, hna⟩
    rw [card_eq_zero.mp hr0] at this; simp at this
  obtain ⟨v, hv, hvn, hvT⟩ := exists_blank_off_UT hodd
  have hpar := Odd.blanks_play (a := C.c0) hv hvn hodd
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L, q, hq, rfl⟩
  · rcases hP.hU i with h' | h' <;> rw [h'] at hvn <;> cases hvn
  · have hl := hP.legal_A_c0 hvn
    exact ⟨_, hv, _, hl, hP.after hl (hcnt0 _ _ hvn) (fun h' _ => absurd rfl h'.1)
      (fun L q _ h' _ => absurd h'.symm lf_ne_A), hS.off hvn (fun L q _ h' => lf_ne_A h'.symm),
      hpar⟩
  · have hvb : v ≠ b c := fun h' => by rw [h', hP.hb] at hvn; cases hvn
    have hl := legal_color_b hP.proper hP.hb hW hvb hvn
    refine ⟨_, hv, _, hl, hP.after hl (hcnt0 _ _ hvn) (fun h' _ => absurd rfl h'.2.2)
      (fun L q _ _ h' => absurd rfl h'.2.2), hS.off hvn ?_, Odd.blanks_play hv hvn hodd⟩
    intro L q hq h'; subst h'; exact not_sat_of_core hq hW.2
  · -- a core vertex of a touched leaf
    have htouch : ∃ q', q'.IsCore ∧ p (L.v c q') ≠ none := by
      by_contra h'; push Not at h'; exact hvT ⟨L, q, hq, rfl, h'⟩
    have hpar' : ∀ e, Even (blanks (Fset k h c) (play p (L.v c q) e)) :=
      fun e => Odd.blanks_play hv hvn hodd
    by_cases hrep : ∃ q', q'.IsCore ∧ ¬ LAdj q q' ∧ p (L.v c q') ≠ none
    · obtain ⟨q', hq', hpart, hne⟩ := hrep
      obtain ⟨e, he⟩ := opt_ne_none hne
      have hl := hP.legal_part hq hq' hpart he hvn
      refine ⟨_, hv, e, hl, hP.after hl (hcnt0 _ _ hvn) (fun hCs hna => (hcs0 e hCs hna).elim)
        (fun L' q'' _ _ hCs => hP.hcoreA L q' e hq' he hCs), hS.after hvn ?_ ?_, hpar' e⟩
      · intro L' i hvx hY
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvx
        obtain ⟨i', rfl⟩ : ∃ i', q' = .x i' := by
          cases q' <;> simp_all [LAdj, Adj0]
        obtain ⟨h1, h2⟩ := hS.1 L hY i'
        exact ⟨fun h' => h1 (h' ▸ he), fun h' => h2 (h' ▸ he)⟩
      · intro L' j hvy hX
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvy
        obtain ⟨j', rfl⟩ : ∃ j', q' = .y j' := by
          cases q' <;> simp_all [LAdj, Adj0]
        obtain ⟨h1, h2⟩ := hS.2 L hX j'
        exact ⟨fun h' => h1 (h' ▸ he), fun h' => h2 (h' ▸ he)⟩
    · push Not at hrep
      obtain ⟨q', hq', hne⟩ := htouch
      have hqq' : LAdj q q' := by
        by_contra h'; exact hne (hrep q' hq' h')
      have hl := hP.legal_core_c0 hq hvn (fun r hr hqr => (hS.opp_ne hq hrep r hr hqr).1)
      refine ⟨_, hv, _, hl, hP.after hl (hcnt0 _ _ hvn) (fun h' _ => absurd rfl h'.1)
        (fun _ _ _ _ h' => absurd rfl h'.1), hS.after hvn ?_ ?_, hpar' _⟩
      · intro L' i hvx hY
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvx
        obtain ⟨j, rfl⟩ : ∃ j, q' = .y j := by
          cases q' <;> simp_all [LAdj, Adj0]
        exact absurd (hY j) hne
      · intro L' j hvy hX
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvy
        obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
          cases q' <;> simp_all [LAdj, Adj0]
        exact absurd (hX i) hne

/-! ### One round of the Section 2.2 defense -/

lemma core_not_adj_A {L : Leaf k h} {q : LPos} (hq : q.IsCore) {i : Fin (k - 3)} :
    ¬ (Gr k h).Adj (L.v c q) (Vx.a c i) := by
  intro h'; rcases (adj_core hq).mp h' with ⟨_, _, h''⟩ | ⟨_, h''⟩ | h'' | ⟨_, _, _, h''⟩ <;>
    simp at h''

lemma sat_not_adj_B {L : Leaf k h} {q : LPos} (hq : q.IsSat) {i : Fin (k - 3)} :
    ¬ (Gr k h).Adj (L.v c q) (bb c i) := by
  intro h'; rcases (adj_sat hq).mp h' with ⟨_, _, h''⟩ | h'' | ⟨_, h''⟩ | ⟨_, h''⟩ <;>
    simp at h''

lemma A_not_adj_B {i j : Fin (k - 3)} : ¬ (Gr k h).Adj (Vx.a c i) (bb c j) := by
  intro h'; rcases adj_a.mp h' with h'' | ⟨_, _, _, _, _, h''⟩ <;> simp at h''

theorem Inv22.step (hI : Inv22 c C p) {v : Vx k h} (hv : v ∈ Fset k h c) {e : Fin n}
    (hl : Legal (Gr k h) p v e) :
    ∃ v' ∈ Fset k h c, ∃ e', Legal (Gr k h) (play p v e) v' e' ∧
      Inv22 c C (play (play p v e) v' e') := by
  have hP := hI.pre
  have hS := hI.sides
  have hodd : ¬ Even (blanks (Fset k h c) (play p v e)) := Even.blanks_play hv hl.1 hI.par
  have hpar2 : ∀ v' e', v' ∈ Fset k h c → play p v e v' = none →
      Even (blanks (Fset k h c) (play (play p v e) v' e')) :=
    fun v' e' hv' hn' => Odd.blanks_play hv' hn' hodd
  -- R1: an unassigned color in a core
  by_cases hc1 : ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧ C.Cs e ∧ ¬ Assigned c p e
  · obtain ⟨L, q, hq, rfl, hCs, hna⟩ := hc1
    have he : e ∈ unas c C p := mem_unas.mpr ⟨hCs, hna⟩
    obtain ⟨i, hi⟩ := exists_blank_A (lt_of_lt_of_le (card_pos.mpr ⟨e, he⟩) hP.cntA)
    obtain ⟨hlA, hP'⟩ := hP.assign_A he hi
    have hne : L.v c q ≠ Vx.a c i := lf_ne_A
    have hlv : Legal (Gr k h) (play p (Vx.a c i) e) (L.v c q) e :=
      hlA.play_other hl hne.symm (Or.inl (core_not_adj_A hq))
    have hlA' : Legal (Gr k h) (play p (L.v c q) e) (Vx.a c i) e :=
      hl.play_other hlA hne (Or.inl (fun h' => core_not_adj_A hq h'.symm))
    refine ⟨Vx.a c i, by simp, e, hlA', ?_⟩
    rw [play_comm hne]
    have hassig : Assigned c (play p (Vx.a c i) e) e := ⟨i, Or.inl (play_self _ _ _)⟩
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ h' => absurd hassig h')
      (fun _ _ _ _ _ => ⟨i, play_self _ _ _⟩), ?_, ?_⟩
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blA_play_off (fun _ => lf_ne_A)]
      exact hP'.cntA
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blB_play_off (fun _ => lf_ne_B)]
      exact hP'.cntB
    · refine (hS.off hi (fun L' r _ h' => lf_ne_A h'.symm)).after hlv.1
        (fun _ _ _ _ => ⟨hCs.1, hCs.2.1⟩) (fun _ _ _ _ => ⟨hCs.1, hCs.2.1⟩)
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hi)
  -- R2: an unassigned color on a satellite
  by_cases hc2 : ∃ (L : Leaf k h) (q : LPos), q.IsSat ∧ v = L.v c q ∧ C.Cs e ∧ ¬ Assigned c p e
  · obtain ⟨L, q, hq, rfl, hCs, hna⟩ := hc2
    have he : e ∈ unas c C p := mem_unas.mpr ⟨hCs, hna⟩
    obtain ⟨i, hi⟩ := exists_blank_B (lt_of_lt_of_le (card_pos.mpr ⟨e, he⟩) hP.cntB)
    obtain ⟨hlB, hP'⟩ := hP.assign_B he hi
    have hne : L.v c q ≠ bb c i := lf_ne_B
    have hlv : Legal (Gr k h) (play p (bb c i) e) (L.v c q) e :=
      hlB.play_other hl hne.symm (Or.inl (sat_not_adj_B hq))
    have hlB' : Legal (Gr k h) (play p (L.v c q) e) (bb c i) e :=
      hl.play_other hlB hne (Or.inl (fun h' => sat_not_adj_B hq h'.symm))
    refine ⟨bb c i, by simp, e, hlB', ?_⟩
    rw [play_comm hne]
    have hassig : Assigned c (play p (bb c i) e) e := ⟨i, Or.inr (play_self _ _ _)⟩
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ h' => absurd hassig h') ?_, ?_, ?_⟩
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blA_play_off (fun _ => lf_ne_A)]
      exact hP'.cntA
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blB_play_off (fun _ => lf_ne_B)]
      exact hP'.cntB
    · intro L' q' hq' h' _
      obtain ⟨-, rfl⟩ := Leaf.v_eq_v.mp h'
      exact absurd hq (not_sat_of_core hq')
    · refine (hS.off hi (fun L' r _ h' => lf_ne_B h'.symm)).off hlv.1 ?_
      intro L' r hr h'
      obtain ⟨-, rfl⟩ := Leaf.v_eq_v.mp h'
      exact not_sat_of_core hr hq
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hi)
  -- R3: a move on A that does not assign, while colors remain
  by_cases hc3 : (∃ i, v = Vx.a c i) ∧ ¬ (C.Cs e ∧ ¬ Assigned c p e) ∧ 0 < (unas c C p).card
  · obtain ⟨⟨i, rfl⟩, hnr, hr⟩ := hc3
    obtain ⟨e', he'⟩ := card_pos.mp hr
    obtain ⟨j, hj⟩ := exists_blank_B (lt_of_lt_of_le hr hP.cntB)
    obtain ⟨hlB, hP'⟩ := hP.assign_B he' hj
    have hne : (Vx.a c i : Vx k h) ≠ bb c j := by simp
    have hlv : Legal (Gr k h) (play p (bb c j) e') (Vx.a c i) e :=
      hlB.play_other hl hne.symm (Or.inl A_not_adj_B)
    have hlB' : Legal (Gr k h) (play p (Vx.a c i) e) (bb c j) e' :=
      hl.play_other hlB hne (Or.inl (fun h' => A_not_adj_B h'.symm))
    refine ⟨bb c j, by simp, e', hlB', ?_⟩
    rw [play_comm hne]
    have hee' : e ≠ e' := by
      rintro rfl; exact hnr (mem_unas.mp he')
    have heu : e ∉ unas c C (play p (bb c j) e') := by
      intro h'
      obtain ⟨hCs, hna⟩ := mem_unas.mp h'
      exact hnr ⟨hCs, fun ha => hna (ha.play hj)⟩
    have hun_eq : unas c C (play (play p (bb c j) e') (Vx.a c i) e) =
        unas c C (play p (bb c j) e') := by
      rw [unas_play_AB hlv.1 (Or.inl ⟨i, rfl⟩), erase_eq_of_notMem heu]
    have hc1 := unas_play_AB (C := C) (a' := e') hj (Or.inr ⟨j, rfl⟩)
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_A h'.symm)
      (fun L q _ h' _ => absurd h'.symm lf_ne_A), ?_, ?_⟩
    · rw [hun_eq, hc1, card_erase_of_mem he']
      have h1 := blA_play_A (p := play p (bb c j) e') (a' := e) hlv.1
      have h2 := blA_play_off (c := c) (p := p) (a' := e') (v := bb c j) (fun _ => by simp)
      have := hP.cntA; omega
    · rw [hun_eq, blB_play_off (fun _ => by simp)]; exact hP'.cntB
    · exact (hS.off hj (fun L r _ h' => lf_ne_B h'.symm)).off hlv.1
        (fun L r _ h' => lf_ne_A h'.symm)
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hj)
  -- R4: a move on B that does not assign, while colors remain
  by_cases hc4 : (∃ i, v = bb c i) ∧ ¬ (C.Cs e ∧ ¬ Assigned c p e) ∧ 0 < (unas c C p).card
  · obtain ⟨⟨i, rfl⟩, hnr, hr⟩ := hc4
    obtain ⟨e', he'⟩ := card_pos.mp hr
    obtain ⟨j, hj⟩ := exists_blank_A (lt_of_lt_of_le hr hP.cntA)
    obtain ⟨hlA, hP'⟩ := hP.assign_A he' hj
    have hne : (bb c i : Vx k h) ≠ Vx.a c j := by simp
    have hlv : Legal (Gr k h) (play p (Vx.a c j) e') (bb c i) e :=
      hlA.play_other hl hne.symm (Or.inl (fun h' => A_not_adj_B h'.symm))
    have hlA' : Legal (Gr k h) (play p (bb c i) e) (Vx.a c j) e' :=
      hl.play_other hlA hne (Or.inl A_not_adj_B)
    refine ⟨Vx.a c j, by simp, e', hlA', ?_⟩
    rw [play_comm hne]
    have heu : e ∉ unas c C (play p (Vx.a c j) e') := by
      intro h'
      obtain ⟨hCs, hna⟩ := mem_unas.mp h'
      exact hnr ⟨hCs, fun ha => hna (ha.play hj)⟩
    have hun_eq : unas c C (play (play p (Vx.a c j) e') (bb c i) e) =
        unas c C (play p (Vx.a c j) e') := by
      rw [unas_play_AB hlv.1 (Or.inr ⟨i, rfl⟩), erase_eq_of_notMem heu]
    have hc1 := unas_play_AB (C := C) (a' := e') hj (Or.inl ⟨j, rfl⟩)
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_B h'.symm)
      (fun L q _ h' _ => absurd h'.symm lf_ne_B), ?_, ?_⟩
    · rw [hun_eq, blA_play_off (fun _ => by simp)]; exact hP'.cntA
    · rw [hun_eq, hc1, card_erase_of_mem he']
      have h1 := blB_play_B (p := play p (Vx.a c j) e') (a' := e) hlv.1
      have h2 := blB_play_off (c := c) (p := p) (a' := e') (v := Vx.a c j) (fun _ => by simp)
      have := hP.cntB; omega
    · exact (hS.off hj (fun L r _ h' => lf_ne_A h'.symm)).off hlv.1
        (fun L r _ h' => lf_ne_B h'.symm)
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hj)
  -- R5: first use of c0 or pp in a core whose opposite part is blank
  have hoffAB : ∀ (L : Leaf k h) (q : LPos) (x : Fin n) (pp' : Pos (Vx k h) n),
      (unas c C (play pp' (L.v c q) x)).card = (unas c C pp').card ∧
      blA c (play pp' (L.v c q) x) = blA c pp' ∧ blB c (play pp' (L.v c q) x) = blB c pp' :=
    fun L q x pp' => ⟨by rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B)],
      blA_play_off (fun _ => lf_ne_A), blB_play_off (fun _ => lf_ne_B)⟩
  have notCs : ∀ x : Fin n, (x = C.c0 ∨ x = C.pp) → ¬ C.Cs x := by
    rintro x (rfl | rfl) hx
    · exact hx.1 rfl
    · exact hx.2.1 rfl
  by_cases hc5 : ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧ (e = C.c0 ∨ e = C.pp) ∧
      ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') = none
  · obtain ⟨L, q, hq, rfl, hepp, hopp⟩ := hc5
    set e'' := if e = C.c0 then C.pp else C.c0 with he''
    have he''1 : e'' ≠ e := by
      rw [he'']; split_ifs with h'
      · exact fun h'' => hP.hpc (h''.trans h')
      · exact fun h'' => h' h''.symm
    have he''2 : e'' = C.c0 ∨ e'' = C.pp := by rw [he'']; split_ifs <;> simp
    have hP1 : Pre22 c C (play p (L.v c q) e) := hP.after hl
      ⟨by rw [(hoffAB L q e p).1, (hoffAB L q e p).2.1]; exact hP.cntA,
       by rw [(hoffAB L q e p).1, (hoffAB L q e p).2.2]; exact hP.cntB⟩
      (fun h' => absurd h' (notCs e hepp)) (fun _ _ _ _ h' => absurd h' (notCs e hepp))
    -- the opposite vertex
    obtain ⟨qo, hqo, hqqo, hqo_eq, hqx, hqy⟩ : ∃ qo, qo.IsCore ∧ LAdj q qo ∧
        (∀ r, r.IsCore → LAdj qo r → ¬ LAdj q r) ∧ (∀ i, q = .x i → qo = .y 6) ∧
        (∀ j, q = .y j → qo = .x 0) := by
      cases q with
      | x i => exact ⟨.y 6, by simp, by simp, fun r hr hr' => by
          cases r <;> simp_all [LAdj, Adj0], fun _ _ => rfl, fun _ h' => (by cases h')⟩
      | y j => exact ⟨.x 0, by simp, by simp, fun r hr hr' => by
          cases r <;> simp_all [LAdj, Adj0], fun _ h' => (by cases h'), fun _ _ => rfl⟩
      | sx => exact absurd hq (by simp)
      | sp _ => exact absurd hq (by simp)
    have hne : L.v c q ≠ L.v c qo := fun h' => ladj_irrefl q (Leaf.v_inj.mp h' ▸ hqqo)
    have hqon : p (L.v c qo) = none := hopp qo hqo hqqo
    -- vertices in the part of q avoid c0 and pp
    have hpart : ∀ r, r.IsCore → ¬ LAdj q r → p (L.v c r) ≠ some C.c0 ∧ p (L.v c r) ≠ some C.pp := by
      intro r hr hqr
      cases q with
      | x i =>
        obtain ⟨i', rfl⟩ : ∃ i', r = .x i' := by cases r <;> simp_all [LAdj, Adj0]
        exact hS.1 L (fun j => hopp (.y j) (by simp) (by simp)) i'
      | y j =>
        obtain ⟨j', rfl⟩ : ∃ j', r = .y j' := by cases r <;> simp_all [LAdj, Adj0]
        exact hS.2 L (fun i => hopp (.x i) (by simp) (by simp)) j'
      | sx => exact absurd hq (by simp)
      | sp _ => exact absurd hq (by simp)
    have hlo : Legal (Gr k h) (play p (L.v c q) e) (L.v c qo) e'' := by
      refine ⟨by rw [play_ne _ hne.symm]; exact hqon, fun y hy => ?_⟩
      rcases core_nbr hqo hy with ⟨r, hr, hqor, rfl⟩ | hW
      · have hqr := hqo_eq r hr hqor
        by_cases hrq : r = q
        · subst hrq; rw [play_self]; exact fun h' => he''1 (Option.some.inj h').symm
        · rw [play_ne _ (fun h' => hrq (Leaf.v_inj.mp h'))]
          rcases he''2 with h' | h'
          · rw [h']; exact (hpart r hr hqr).1
          · rw [h']; exact (hpart r hr hqr).2
      · rcases he''2 with h' | h'
        · rw [h']; exact hP1.W_ne_c0 hW
        · rw [h']; exact hP1.W_ne_pp hW
    refine ⟨L.v c qo, by simp [Leaf.v], e'', hlo, ⟨?_, ?_, ?_⟩⟩
    · refine hP1.after hlo ⟨?_, ?_⟩ (fun h' => absurd h' (notCs e'' he''2))
        (fun _ _ _ _ h' => absurd h' (notCs e'' he''2))
      · rw [(hoffAB L qo e'' _).1, (hoffAB L qo e'' _).2.1]; exact hP1.cntA
      · rw [(hoffAB L qo e'' _).1, (hoffAB L qo e'' _).2.2]; exact hP1.cntB
    · -- sides: the leaf L now has both parts represented
      have hval : ∀ L' : Leaf k h, L' ≠ L → ∀ r,
          play (play p (L.v c q) e) (L.v c qo) e'' (L'.v c r) = p (L'.v c r) := by
        intro L' hL' r
        rw [play_ne _ (fun h' => hL' (Leaf.v_eq_v.mp h').1),
          play_ne _ (fun h' => hL' (Leaf.v_eq_v.mp h').1)]
      have hq2 : play (play p (L.v c q) e) (L.v c qo) e'' (L.v c q) = some e := by
        rw [play_ne _ hne, play_self]
      have hqo2 : play (play p (L.v c q) e) (L.v c qo) e'' (L.v c qo) = some e'' := play_self _ _ _
      constructor
      · intro L' hY i
        by_cases hL : L' = L
        · subst hL; exfalso
          rcases (show (∃ i', q = .x i') ∨ ∃ j', q = .y j' by
            cases q <;> simp_all) with ⟨i', rfl⟩ | ⟨j', rfl⟩
          · have hq6 := hqx i' rfl; subst hq6; rw [hY 6] at hqo2; cases hqo2
          · rw [hY j'] at hq2; cases hq2
        · rw [hval L' hL]
          exact hS.1 L' (fun j => by rw [← hval L' hL]; exact hY j) i
      · intro L' hX j
        by_cases hL : L' = L
        · subst hL; exfalso
          rcases (show (∃ i', q = .x i') ∨ ∃ j', q = .y j' by
            cases q <;> simp_all) with ⟨i', rfl⟩ | ⟨j', rfl⟩
          · rw [hX i'] at hq2; cases hq2
          · have hq0 := hqy j' rfl; subst hq0; rw [hX 0] at hqo2; cases hqo2
        · rw [hval L' hL]
          exact hS.2 L' (fun i => by rw [← hval L' hL]; exact hX i) j
    · exact hpar2 _ _ (by simp [Leaf.v]) hlo.1
  -- free move
  have hcnt : (unas c C (play p v e)).card ≤ blA c (play p v e) ∧
      (unas c C (play p v e)).card ≤ blB c (play p v e) := by
    by_cases hvA : ∃ i, v = Vx.a c i
    · obtain ⟨i, rfl⟩ := hvA
      have hB' := blB_play_off (c := c) (p := p) (a' := e) (v := Vx.a c i) (fun _ => by simp)
      by_cases hred : C.Cs e ∧ ¬ Assigned c p e
      · have he : e ∈ unas c C p := mem_unas.mpr hred
        rw [unas_play_AB hl.1 (Or.inl ⟨i, rfl⟩), card_erase_of_mem he, hB']
        have := blA_play_A (a' := e) hl.1; have := hP.cntA; have := hP.cntB; omega
      · have h0 : (unas c C p).card = 0 := by
          by_contra h0; exact hc3 ⟨⟨i, rfl⟩, hred, Nat.pos_of_ne_zero h0⟩
        have := card_le_card (unas_play_subset (c := c) (C := C) (a' := e) hl.1); omega
    by_cases hvB : ∃ i, v = bb c i
    · obtain ⟨i, rfl⟩ := hvB
      have hA' := blA_play_off (c := c) (p := p) (a' := e) (v := bb c i) (fun _ => by simp)
      by_cases hred : C.Cs e ∧ ¬ Assigned c p e
      · have he : e ∈ unas c C p := mem_unas.mpr hred
        rw [unas_play_AB hl.1 (Or.inr ⟨i, rfl⟩), card_erase_of_mem he, hA']
        have := blB_play_B (a' := e) hl.1; have := hP.cntA; have := hP.cntB; omega
      · have h0 : (unas c C p).card = 0 := by
          by_contra h0; exact hc4 ⟨⟨i, rfl⟩, hred, Nat.pos_of_ne_zero h0⟩
        have := card_le_card (unas_play_subset (c := c) (C := C) (a' := e) hl.1); omega
    push Not at hvA hvB
    rw [unas_play_off hvA hvB, blA_play_off hvA, blB_play_off hvB]
    exact ⟨hP.cntA, hP.cntB⟩
  have hP1 : Pre22 c C (play p v e) := by
    refine hP.after hl hcnt ?_ ?_
    · intro hCs hna L q hvq
      rcases core_or_sat q with hq | hq
      · exact hc1 ⟨L, q, hq, hvq, hCs, hna⟩
      · exact hc2 ⟨L, q, hq, hvq, hCs, hna⟩
    · intro L q hq hvq hCs
      have hA : Assigned c p e := by
        by_contra hna; exact hc1 ⟨L, q, hq, hvq, hCs, hna⟩
      obtain ⟨i, hi | hi⟩ := hA
      · exact ⟨i, hi⟩
      · subst hvq
        exact absurd hi (hl.2 _ ((adj_core hq).mpr (Or.inr (Or.inl ⟨i, rfl⟩))))
  have hS1 : Sides22 c C (play p v e) := by
    refine hS.after hl.1 ?_ ?_
    · intro L i hvx hY
      by_contra hce
      have hce' : e = C.c0 ∨ e = C.pp := by
        by_contra h'; push Not at h'; exact hce h'
      refine hc5 ⟨L, .x i, by simp, hvx, hce', fun q' hq' hqq' => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, q' = .y j := by
        rcases ladj_x.mp hqq' with h' | rfl
        · exact h'
        · exact absurd hq' (by simp)
      exact hY j
    · intro L j hvy hX
      by_contra hce
      have hce' : e = C.c0 ∨ e = C.pp := by
        by_contra h'; push Not at h'; exact hce h'
      refine hc5 ⟨L, .y j, by simp, hvy, hce', fun q' hq' hqq' => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
        rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
        · exact h'
        · exact absurd hq' (by simp)
      exact hX i
  exact hP1.free hS1 hodd

/-- **Section 2.2.** From the two-protected-color invariant Alice wins on the copy. -/
theorem Inv22.win (hI : Inv22 c C p) : AliceWinsIn (Gr k h) (Fset k h c) false p :=
  aliceWinsIn_of_inv (Fset k h c) (Inv22 c C) (fun _ h => h.not_blocked)
    (fun _ h v hv a hl => Or.inr (h.step hv hl)) p hI

end ZhuColoringGame

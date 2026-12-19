import Conjectures.ZhuColoringGame.Board

/-!
# Section 2.1: Alice's defense with three protected colors
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

/-- A leaf of one of the trees of a copy. -/
structure Leaf (k h : ℕ) where
  t : Fin (2 * k)
  w : List Bool
  hw : w.length = h

/-- The vertex at position `q` of leaf `L` in copy `c`. -/
abbrev Leaf.v (L : Leaf k h) (c : Fin 3) (q : LPos) : Vx k h := lf c L.t L.w L.hw q

lemma Leaf.v_inj {L : Leaf k h} {c : Fin 3} {q q' : LPos} : L.v c q = L.v c q' ↔ q = q' := by
  simp [Leaf.v]

lemma lf_eq_leaf_v {L : Leaf k h} {c c' : Fin 3} {t w hw q q'} :
    (lf c' t w hw q : Vx k h) = L.v c q' ↔ c' = c ∧ t = L.t ∧ w = L.w ∧ q = q' := by
  simp [Leaf.v]

lemma Leaf.adj_v {L : Leaf k h} {c : Fin 3} {q q' : LPos} :
    (Gr k h).Adj (L.v c q) (L.v c q') ↔ LAdj q q' := by
  rcases core_or_sat q with hq | hq
  · rw [Leaf.v, adj_core hq]; simp [Leaf.v]
  · rw [Leaf.v, adj_sat hq]; simp [Leaf.v]

/-- The three protected colors of Section 2.1. -/
structure Cfg21 (n : ℕ) where
  c0 : Fin n
  c1 : Fin n
  c2 : Fin n

def Cfg21.P (C : Cfg21 n) (a : Fin n) : Prop := a = C.c0 ∨ a = C.c1 ∨ a = C.c2

section
variable (c : Fin 3) (C : Cfg21 n) (p : Pos (Vx k h) n) (L : Leaf k h)

/-- Part `X` has a colored vertex (identical neighbourhoods secure all of `X`). -/
def SecX : Prop := ∃ i, p (L.v c (.x i)) ≠ none

/-- Part `Y` is secured. -/
def SecY : Prop :=
  (∀ j, p (L.v c (.y j)) ≠ none) ∨ (∃ j a, p (L.v c (.y j)) = some a ∧ C.P a) ∨
    ((∀ i, p (L.v c (.x i)) ≠ none) ∧ ∃ a, C.P a ∧ ∀ i, p (L.v c (.x i)) ≠ some a)

/-- A safe core. -/
def Safe : Prop := SecX c p L ∧ SecY c C p L

/-- At most one of the three colors is represented in the core. -/
def AtMostOne : Prop :=
  ∀ q q' a a', q.IsCore → q'.IsCore → p (L.v c q) = some a → p (L.v c q') = some a' →
    C.P a → C.P a' → a = a'

/-- Persistent facts. -/
structure Base21 : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some C.c0
  hu1 : ∃ i, p (u c i) = some C.c1
  hu2 : ∃ i, p (u c i) = some C.c2
  d01 : C.c0 ≠ C.c1
  d02 : C.c0 ≠ C.c2
  d12 : C.c1 ≠ C.c2

/-- The invariant of Section 2.1 before Bob's turns. -/
structure Inv21 : Prop where
  base : Base21 c C p
  leaf : ∀ L : Leaf k h, Safe c C p L ∨ AtMostOne c C p L
  hb : p (b c) ≠ none ∨ (forb (Gr k h) p (b c)).card ≤ 4
  par : Even (blanks (Fset k h c) p)

end

variable {c : Fin 3} {C : Cfg21 n} {p : Pos (Vx k h) n} {L : Leaf k h}

lemma Base21.after (hB : Base21 c C p) {v : Vx k h} {a : Fin n} (hl : Legal (Gr k h) p v a) :
    Base21 c C (play p v a) := by
  obtain ⟨hp, hz, ⟨i1, h1⟩, ⟨i2, h2⟩, d01, d02, d12⟩ := hB
  exact ⟨hp.play hl, play_of_some hl hz, ⟨i1, play_of_some hl h1⟩,
    ⟨i2, play_of_some hl h2⟩, d01, d02, d12⟩

/-- No vertex of `W` carries a protected color. -/
lemma Base21.W_ne (hB : Base21 c C p) {y : Vx k h} (hy : IsW c y) {a : Fin n} (ha : C.P a) :
    p y ≠ some a := by
  rcases ha with rfl | rfl | rfl
  · exact isW_ne_hub hB.proper hB.hz hy
  · obtain ⟨i, hi⟩ := hB.hu1; exact isW_ne_U hB.proper hi hy
  · obtain ⟨i, hi⟩ := hB.hu2; exact isW_ne_U hB.proper hi hy

lemma Base21.P_mem_forb_b (hB : Base21 c C p) {a : Fin n} (ha : C.P a) :
    a ∈ forb (Gr k h) p (b c) := by
  rw [mem_forb]
  rcases ha with rfl | rfl | rfl
  · exact ⟨z, adj_b.mpr (Or.inl rfl), hB.hz⟩
  · obtain ⟨i, hi⟩ := hB.hu1; exact ⟨u c i, adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩)), hi⟩
  · obtain ⟨i, hi⟩ := hB.hu2; exact ⟨u c i, adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩)), hi⟩

/-- A protected color absent from the opposite part is legal at a blank core vertex. -/
lemma Base21.legal_core (hB : Base21 c C p) {q : LPos} (hq : q.IsCore) {a : Fin n} (ha : C.P a)
    (hn : p (L.v c q) = none) (hopp : ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') ≠ some a) :
    Legal (Gr k h) p (L.v c q) a := by
  refine ⟨hn, fun y hy => ?_⟩
  rcases core_nbr hq hy with ⟨q', hq', hqq', rfl⟩ | hW
  · exact hopp q' hq' hqq'
  · exact hB.W_ne hW ha

/-- A color on one vertex of `X` is legal on the others. -/
lemma legal_x_of_x (hp : Proper (Gr k h) p) {i i' : Fin 3} {a : Fin n}
    (h' : p (L.v c (.x i')) = some a) (hn : p (L.v c (.x i)) = none) :
    Legal (Gr k h) p (L.v c (.x i)) a :=
  ⟨hn, fun y hy => hp _ _ _ ((adj_x_iff i i').mp hy) h'⟩

/-- A color used in a part is legal on any other vertex of that part, unless the vertex's own
satellite (the only other neighbour outside the shared ones) carries it. -/
lemma legal_same_part (hp : Proper (Gr k h) p) {q q' : LPos} (hq : q.IsCore) (hq' : q'.IsCore)
    (hpart : ¬ LAdj q q') {a : Fin n} (h' : p (L.v c q') = some a) (hn : p (L.v c q) = none)
    (hsat : ∀ s, s.IsSat → LAdj q s → p (L.v c s) ≠ some a) :
    Legal (Gr k h) p (L.v c q) a := by
  refine ⟨hn, fun y hy => ?_⟩
  by_cases hys : ∃ s, s.IsSat ∧ y = L.v c s
  · obtain ⟨s, hs, rfl⟩ := hys
    exact hsat s hs (Leaf.adj_v.mp hy)
  · push Not at hys
    refine hp _ _ _ (adj_same_part (c := c) hq hq' hpart hy ?_) h'
    right; intro s
    by_cases hs : s.IsSat
    · left; intro h; exact hys s hs h
    · right; exact hs

lemma Safe.after (hS : Safe c C p L) {v : Vx k h} {a : Fin n} (hv : p v = none) :
    Safe c C (play p v a) L := by
  have mono : ∀ x, p x ≠ none → play p v a x ≠ none := fun x hx => play_ne_none hx
  have mono' : ∀ x b, p x = some b → play p v a x = some b := by
    intro x b hx; rw [play_ne _ (by rintro rfl; rw [hv] at hx; cases hx)]; exact hx
  obtain ⟨⟨i, hi⟩, hY⟩ := hS
  refine ⟨⟨i, mono _ hi⟩, ?_⟩
  rcases hY with hY | ⟨j, b', hj, hb'⟩ | ⟨hX, b', hb', hXb⟩
  · exact Or.inl (fun j => mono _ (hY j))
  · exact Or.inr (Or.inl ⟨j, b', mono' _ _ hj, hb'⟩)
  · refine Or.inr (Or.inr ⟨fun i => mono _ (hX i), b', hb', fun i h => ?_⟩)
    have : v ≠ L.v c (.x i) := fun he => hX i (he ▸ hv)
    rw [play_ne _ (Ne.symm this)] at h
    exact hXb i h

lemma AtMostOne.after (hA : AtMostOne c C p L) {v : Vx k h} {a : Fin n}
    (hv : ∀ q, q.IsCore → v ≠ L.v c q) : AtMostOne c C (play p v a) L := by
  intro q q' a1 a2 hq hq' h1 h2 hP1 hP2
  rw [play_ne _ (Ne.symm (hv q hq))] at h1
  rw [play_ne _ (Ne.symm (hv q' hq'))] at h2
  exact hA q q' a1 a2 hq hq' h1 h2 hP1 hP2

/-- Two protected colors on opposite parts make a core safe. -/
lemma safe_of_opp {q q' : LPos} (hq : q.IsCore) (hq' : q'.IsCore) (hqq : LAdj q q') {a a' : Fin n}
    (h1 : p (L.v c q) = some a) (h2 : p (L.v c q') = some a') (hP : C.P a) (hP' : C.P a') :
    Safe c C p L := by
  cases q <;> cases q' <;> simp_all [LAdj, Adj0]
  · rename_i i j
    exact ⟨⟨i, by simp [h1]⟩, Or.inr (Or.inl ⟨j, a', h2, hP'⟩)⟩
  · rename_i j i
    exact ⟨⟨i, by simp [h2]⟩, Or.inr (Or.inl ⟨j, a, h1, hP⟩)⟩

/-- The three protected colors are distinct, so a protected color avoids any given one. -/
lemma Cfg21.exists_ne (hB : Base21 c C p) (d : Fin n) : ∃ e, C.P e ∧ e ≠ d := by
  by_cases h : C.c0 = d
  · exact ⟨C.c1, Or.inr (Or.inl rfl), fun h' => hB.d01 (h.trans h'.symm)⟩
  · exact ⟨C.c0, Or.inl rfl, h⟩

lemma Cfg21.exists_ne₂ (hB : Base21 c C p) (d d' : Fin n) : ∃ e, C.P e ∧ e ≠ d ∧ e ≠ d' := by
  by_cases h0 : C.c0 ≠ d ∧ C.c0 ≠ d'
  · exact ⟨C.c0, Or.inl rfl, h0⟩
  by_cases h1 : C.c1 ≠ d ∧ C.c1 ≠ d'
  · exact ⟨C.c1, Or.inr (Or.inl rfl), h1⟩
  by_cases h2 : C.c2 ≠ d ∧ C.c2 ≠ d'
  · exact ⟨C.c2, Or.inr (Or.inr rfl), h2⟩
  exfalso
  simp only [not_and_or, not_not] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first | exact hB.d01 (h0.trans h1.symm) | exact hB.d02 (h0.trans h2.symm) | exact hB.d12 (h1.trans h2.symm)

lemma Leaf.v_eq_v {L L' : Leaf k h} {c : Fin 3} {q q' : LPos} :
    L.v c q = L'.v c q' ↔ L = L' ∧ q = q' := by
  cases L; cases L'
  simp only [Leaf.v, lf.injEq, true_and, Leaf.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma not_core_of_ne_leaf {L L' : Leaf k h} {c : Fin 3} {q : LPos} (hne : L ≠ L') :
    ∀ r, r.IsCore → L.v c q ≠ L'.v c r := fun r _ he => hne (Leaf.v_eq_v.mp he).1

lemma opt_ne_none {o : Option (Fin n)} (h : o ≠ none) : ∃ a, o = some a :=
  Option.ne_none_iff_exists'.mp h

/-- Every blank core vertex of a safe or nearly empty core has a legal color. -/
lemma legal_core_of_leaf (hB : Base21 c C p) (hL : Safe c C p L ∨ AtMostOne c C p L)
    {q : LPos} (hq : q.IsCore) (hn : p (L.v c q) = none) : ∃ a, Legal (Gr k h) p (L.v c q) a := by
  rcases hL with ⟨⟨i', hi'⟩, hY⟩ | hA
  · cases q with
    | x i =>
      obtain ⟨a, ha⟩ := opt_ne_none hi'
      exact ⟨a, legal_x_of_x hB.proper ha hn⟩
    | y j =>
      rcases hY with hY | ⟨j', a, hj', hP⟩ | ⟨hX, a, hP, hXa⟩
      · exact absurd hn (hY j)
      · refine ⟨a, hB.legal_core hq hP hn (fun q' hq' hqq' => ?_)⟩
        obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
          rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
          · exact h'
          · exact absurd hq' (by simp)
        exact hB.proper _ _ _ (Leaf.adj_v.mpr (by simp)) hj'
      · refine ⟨a, hB.legal_core hq hP hn (fun q' hq' hqq' => ?_)⟩
        obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
          rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
          · exact h'
          · exact absurd hq' (by simp)
        exact hXa i
    | sx => exact absurd hq (by simp)
    | sp _ => exact absurd hq (by simp)
  · -- some protected color is absent from the whole core
    have key : ∃ a, C.P a ∧ ∀ r, r.IsCore → p (L.v c r) ≠ some a := by
      by_cases h0 : ∃ r, r.IsCore ∧ p (L.v c r) = some C.c0
      · obtain ⟨r, hr, hr0⟩ := h0
        refine ⟨C.c1, Or.inr (Or.inl rfl), fun r' hr' hr1 => hB.d01 ?_⟩
        exact hA r r' _ _ hr hr' hr0 hr1 (Or.inl rfl) (Or.inr (Or.inl rfl))
      · push Not at h0
        exact ⟨C.c0, Or.inl rfl, h0⟩
    obtain ⟨a, hP, ha⟩ := key
    exact ⟨a, hB.legal_core hq hP hn (fun q' hq' _ => ha q' hq')⟩

/-- Blank vertices of `W` have a legal color under the count condition at `b`. -/
lemma legal_W (hB : Base21 c C p) {v : Vx k h} (hW : IsW c v) (hvn : p v = none)
    (hb : p (b c) ≠ none ∨ (forb (Gr k h) p (b c)).card < n) : ∃ a, Legal (Gr k h) p v a := by
  by_cases hvb : v = b c
  · subst hvb
    rcases hb with hb | hb
    · exact absurd hvn hb
    · exact exists_legal_of_forb_card hvn hb
  · rcases hb with hb | hb
    · obtain ⟨f, hf⟩ := opt_ne_none hb
      exact ⟨f, legal_color_b hB.proper hf hW hvb hvn⟩
    · exact exists_legal_of_forb_card hvn
        (lt_of_le_of_lt (Finset.card_le_card (forb_subset_forb_b hW hvb p)) hb)

lemma isW_or_core_or_UA {v : Vx k h} (hv : v ∈ Fset k h c) :
    (∃ i, v = u c i) ∨ (∃ i, v = a c i) ∨ IsW c v ∨
      ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q := by
  cases v with
  | u c' i => simp only [mem_Fset_u] at hv; subst hv; exact Or.inl ⟨i, rfl⟩
  | a c' i => simp only [mem_Fset_a] at hv; subst hv; exact Or.inr (Or.inl ⟨i, rfl⟩)
  | bb c' i => simp only [mem_Fset_bb] at hv; subst hv; exact Or.inr (Or.inr (Or.inl rfl))
  | b c' => simp only [mem_Fset_b] at hv; subst hv; exact Or.inr (Or.inr (Or.inl rfl))
  | node c' t π hπ => simp only [mem_Fset_node] at hv; subst hv; exact Or.inr (Or.inr (Or.inl rfl))
  | lf c' t w hw q =>
    simp only [mem_Fset_lf] at hv; subst hv
    rcases core_or_sat q with hq | hq
    · exact Or.inr (Or.inr (Or.inr ⟨⟨t, w, hw⟩, q, hq, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hq⟩))
  | z => exact absurd hv id
  | cl _ _ => exact absurd hv id

lemma legal_hub_U (hB : Base21 c C p) {i : Fin 3} (hn : p (u c i) = none) :
    Legal (Gr k h) p (u c i) C.c0 :=
  ⟨hn, fun y hy => isW_ne_hub hB.proper hB.hz (adj_u.mp hy)⟩

lemma legal_hub_A (hB : Base21 c C p) {i : Fin (k - 3)} (hn : p (a c i) = none) :
    Legal (Gr k h) p (a c i) C.c0 := by
  refine ⟨hn, fun y hy => isW_ne_hub (c := c) hB.proper hB.hz ?_⟩
  rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, hq, rfl⟩
  · exact rfl
  · exact ⟨rfl, hq⟩

theorem Inv21.not_blocked (hn6 : 6 ≤ n) (hI : Inv21 c C p) :
    ¬ BlockedIn (Gr k h) (Fset k h c) p := by
  rintro ⟨v, hv, hvn, hall⟩
  suffices ∃ a, Legal (Gr k h) p v a by
    obtain ⟨a, hl⟩ := this
    obtain ⟨w, hw, hwa⟩ := hall a
    exact hl.2 w hw hwa
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L, q, hq, rfl⟩
  · exact ⟨_, legal_hub_U hI.base hvn⟩
  · exact ⟨_, legal_hub_A hI.base hvn⟩
  · exact legal_W hI.base hW hvn (hI.hb.imp id (fun h => by omega))
  · exact legal_core_of_leaf hI.base (hI.leaf L) hq hvn

/-- Alice's free move once `b` is colored. -/
lemma free_move (hB : Base21 c C p) (hok : ∀ L, Safe c C p L ∨ AtMostOne c C p L)
    (hbc : p (b c) ≠ none) {v : Vx k h} (hv : v ∈ Fset k h c) (hvn : p v = none) :
    ∃ a, Legal (Gr k h) p v a ∧ ∀ L, Safe c C (play p v a) L ∨ AtMostOne c C (play p v a) L := by
  -- moves off the cores preserve every leaf condition
  have off : ∀ a, (∀ L : Leaf k h, ∀ r, r.IsCore → v ≠ L.v c r) →
      ∀ L, Safe c C (play p v a) L ∨ AtMostOne c C (play p v a) L := by
    intro a hoff L
    rcases hok L with hS | hA
    · exact Or.inl (hS.after hvn)
    · exact Or.inr (hA.after (hoff L))
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L0, q, hq, rfl⟩
  · exact ⟨_, legal_hub_U hB hvn, off _ (fun L r _ => by simp [Leaf.v])⟩
  · exact ⟨_, legal_hub_A hB hvn, off _ (fun L r _ => by simp [Leaf.v])⟩
  · have hvb : v ≠ b c := fun h => hbc (h ▸ hvn)
    obtain ⟨f, hf⟩ := opt_ne_none hbc
    refine ⟨f, legal_color_b hB.proper hf hW hvb hvn, off _ (fun L r hr he => ?_)⟩
    subst he
    exact not_sat_of_core hr hW.2
  · -- a core vertex of leaf L0
    have other : ∀ a, ∀ L, L ≠ L0 → Safe c C (play p (L0.v c q) a) L ∨
        AtMostOne c C (play p (L0.v c q) a) L := by
      intro a L hL
      rcases hok L with hS | hA
      · exact Or.inl (hS.after hvn)
      · exact Or.inr (hA.after (not_core_of_ne_leaf (Ne.symm hL)))
    suffices ∃ a, Legal (Gr k h) p (L0.v c q) a ∧ (Safe c C (play p (L0.v c q) a) L0 ∨
        AtMostOne c C (play p (L0.v c q) a) L0) by
      obtain ⟨a, hl, h0⟩ := this
      refine ⟨a, hl, fun L => ?_⟩
      by_cases hL : L = L0
      · subst hL; exact h0
      · exact other a L hL
    rcases hok L0 with hS | hA
    · obtain ⟨a, hl⟩ := legal_core_of_leaf hB (Or.inl hS) hq hvn
      exact ⟨a, hl, Or.inl (hS.after hvn)⟩
    · by_cases hex : ∃ q', q'.IsCore ∧ ∃ d, p (L0.v c q') = some d ∧ C.P d
      · obtain ⟨q', hq', d, hd, hPd⟩ := hex
        by_cases hqq : LAdj q q'
        · obtain ⟨e, hPe, hed⟩ := C.exists_ne hB d
          have hl : Legal (Gr k h) p (L0.v c q) e := by
            refine hB.legal_core hq hPe hvn (fun r hr _ hre => hed ?_)
            exact hA r q' e d hr hq' hre hd hPe hPd
          refine ⟨e, hl, Or.inl ?_⟩
          exact safe_of_opp hq hq' hqq (play_self _ _ _) (play_of_some hl hd) hPe hPd
        · have hl : Legal (Gr k h) p (L0.v c q) d :=
            legal_same_part hB.proper hq hq' hqq hd hvn
              (fun s hs _ => hB.W_ne (show IsW c (L0.v c s) from ⟨rfl, hs⟩) hPd)
          refine ⟨d, hl, Or.inr ?_⟩
          intro r r' a1 a2 hr hr' h1 h2 hP1 hP2
          have key : ∀ r'' a'', r''.IsCore → play p (L0.v c q) d (L0.v c r'') = some a'' →
              C.P a'' → a'' = d := by
            intro r'' a'' hr'' h'' hP''
            rcases play_eq_some.mp h'' with ⟨-, rfl⟩ | ⟨-, h''⟩
            · rfl
            · exact hA r'' q' a'' d hr'' hq' h'' hd hP'' hPd
          rw [key r a1 hr h1 hP1, key r' a2 hr' h2 hP2]
      · push Not at hex
        have hl : Legal (Gr k h) p (L0.v c q) C.c0 :=
          hB.legal_core hq (Or.inl rfl) hvn (fun r hr _ hre => hex r hr C.c0 hre (Or.inl rfl))
        refine ⟨C.c0, hl, Or.inr ?_⟩
        intro r r' a1 a2 hr hr' h1 h2 hP1 hP2
        have key : ∀ r'' a'', r''.IsCore → play p (L0.v c q) C.c0 (L0.v c r'') = some a'' →
            C.P a'' → a'' = C.c0 := by
          intro r'' a'' hr'' h'' hP''
          rcases play_eq_some.mp h'' with ⟨-, rfl⟩ | ⟨-, h''⟩
          · rfl
          · exact absurd hP'' (hex r'' hr'' a'' h'')
        rw [key r a1 hr h1 hP1, key r' a2 hr' h2 hP2]

/-- The compulsory reply: a second protected color on one side of an unsafe core. -/
lemma comp_move (hB : Base21 c C p) {q : LPos} (hq : q.IsCore) {a : Fin n}
    (hl : Legal (Gr k h) p (L.v c q) a) (hA : AtMostOne c C p L)
    (hS : ¬ Safe c C (play p (L.v c q) a) L) (hA' : ¬ AtMostOne c C (play p (L.v c q) a) L) :
    ∃ q', ∃ e, Legal (Gr k h) (play p (L.v c q) a) (L.v c q') e ∧ C.P e ∧
      Safe c C (play (play p (L.v c q) a) (L.v c q') e) L := by
  set p1 := play p (L.v c q) a with hp1
  have hB1 : Base21 c C p1 := hB.after hl
  -- extract the old protected color
  have hold : C.P a ∧ ∃ r, r.IsCore ∧ r ≠ q ∧ ∃ d, p (L.v c r) = some d ∧ C.P d ∧ d ≠ a := by
    simp only [AtMostOne, not_forall] at hA'
    obtain ⟨r1, r2, a1, a2, hr1, hr2, h1, h2, hP1, hP2, hne⟩ := hA'
    rcases play_eq_some.mp h1 with ⟨he1, rfl⟩ | ⟨hne1, h1'⟩ <;>
      rcases play_eq_some.mp h2 with ⟨he2, rfl⟩ | ⟨hne2, h2'⟩
    · exact absurd rfl hne
    · refine ⟨hP1, r2, hr2, fun h => hne2 (h ▸ rfl), a2, h2', hP2, fun h => hne h.symm⟩
    · refine ⟨hP2, r1, hr1, fun h => hne1 (h ▸ rfl), a1, h1', hP1, hne⟩
    · exact absurd (hA r1 r2 a1 a2 hr1 hr2 h1' h2' hP1 hP2) hne
  obtain ⟨hPa, r, hr, hrq, d, hd, hPd, hda⟩ := hold
  have hd1 : p1 (L.v c r) = some d := play_of_some hl hd
  have ha1 : p1 (L.v c q) = some a := play_self _ _ _
  have hqr : ¬ LAdj q r := fun h => hS (safe_of_opp hq hr h ha1 hd1 hPa hPd)
  -- protected colors in the core of p1 are a or d
  have hcore : ∀ r' e, r'.IsCore → p1 (L.v c r') = some e → C.P e → e = a ∨ e = d := by
    intro r' e hr' he hPe
    rcases play_eq_some.mp he with ⟨-, rfl⟩ | ⟨-, he'⟩
    · exact Or.inl rfl
    · exact Or.inr (hA r' r e d hr' hr he' hd hPe hPd)
  obtain ⟨e, hPe, hea, hed⟩ := C.exists_ne₂ hB a d
  have hopp_ok : ∀ q', q'.IsCore → p1 (L.v c q') = none → LAdj q q' →
      Legal (Gr k h) p1 (L.v c q') e := by
    intro q' hq' hn' hqq'
    refine hB1.legal_core hq' hPe hn' (fun r' hr' _ hre => ?_)
    rcases hcore r' e hr' hre hPe with h | h
    · exact hea h
    · exact hed h
  cases q with
  | x i =>
    -- an opposite blank exists in Y
    by_cases hY : ∀ j, p1 (L.v c (.y j)) ≠ none
    · exact absurd ⟨⟨i, by simp [ha1]⟩, Or.inl hY⟩ hS
    push Not at hY
    obtain ⟨j, hj⟩ := hY
    have hlj := hopp_ok (.y j) (by simp) hj (by simp)
    exact ⟨.y j, e, hlj, hPe, safe_of_opp (isCore_x i) (isCore_y j) (by simp)
      (play_of_some hlj ha1) (play_self _ _ _) hPa hPe⟩
  | y j =>
    by_cases hX : ∃ i, p1 (L.v c (.x i)) ≠ none
    · exact absurd ⟨hX, Or.inr (Or.inl ⟨j, a, ha1, hPa⟩)⟩ hS
    push Not at hX
    have hlx := hopp_ok (.x 0) (by simp) (hX 0) (by simp)
    exact ⟨.x 0, e, hlx, hPe, safe_of_opp (isCore_y j) (isCore_x 0) (by simp)
      (play_of_some hlx ha1) (play_self _ _ _) hPa hPe⟩
  | sx => exact absurd hq (by simp)
  | sp _ => exact absurd hq (by simp)

/-- One round of the Section 2.1 defense. -/
theorem Inv21.step (hn6 : 6 ≤ n) (hI : Inv21 c C p) {v : Vx k h} (hv : v ∈ Fset k h c) {a : Fin n}
    (hl : Legal (Gr k h) p v a) :
    ∃ v' ∈ Fset k h c, ∃ a', Legal (Gr k h) (play p v a) v' a' ∧
      Inv21 c C (play (play p v a) v' a') := by
  set p1 := play p v a with hp1
  have hB1 : Base21 c C p1 := hI.base.after hl
  have hodd : ¬ Even (blanks (Fset k h c) p1) := Even.blanks_play hv hl.1 hI.par
  have hpar2 : ∀ v' a', v' ∈ Fset k h c → p1 v' = none →
      Even (blanks (Fset k h c) (play p1 v' a')) := fun v' a' hv' hn' => Odd.blanks_play hv' hn' hodd
  by_cases hcomp : ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧
      ¬ Safe c C p1 L ∧ ¬ AtMostOne c C p1 L
  · obtain ⟨L, q, hq, rfl, hS, hA'⟩ := hcomp
    have hA : AtMostOne c C p L := by
      rcases hI.leaf L with h' | h'
      · exact absurd (h'.after hl.1) hS
      · exact h'
    obtain ⟨q', e, hl', hPe, hS2⟩ := comp_move hI.base hq hl hA hS hA'
    refine ⟨L.v c q', by simp [Leaf.v], e, hl', ⟨hB1.after hl', fun L' => ?_, ?_, ?_⟩⟩
    · by_cases hL : L' = L
      · subst hL; exact Or.inl hS2
      · rcases hI.leaf L' with h' | h'
        · exact Or.inl ((h'.after hl.1).after hl'.1)
        · exact Or.inr ((h'.after (not_core_of_ne_leaf (Ne.symm hL))).after
            (not_core_of_ne_leaf (Ne.symm hL)))
    · rcases hI.hb with hb | hb
      · exact Or.inl (play_ne_none (play_ne_none hb))
      · right
        have hPa : C.P a := by
          by_contra hPa
          apply hA'
          intro r r' a1 a2 hr hr' h1 h2 hP1 hP2
          rcases play_eq_some.mp h1 with ⟨-, rfl⟩ | ⟨-, h1'⟩
          · exact absurd hP1 hPa
          rcases play_eq_some.mp h2 with ⟨-, rfl⟩ | ⟨-, h2'⟩
          · exact absurd hP2 hPa
          exact hA r r' a1 a2 hr hr' h1' h2' hP1 hP2
        have h1 : forb (Gr k h) p1 (b c) ⊆ forb (Gr k h) p (b c) :=
          forb_play_of_mem (hI.base.P_mem_forb_b hPa)
        have h2 : forb (Gr k h) (play p1 (L.v c q') e) (b c) ⊆ forb (Gr k h) p1 (b c) :=
          forb_play_of_mem (hB1.P_mem_forb_b hPe)
        exact (Finset.card_le_card (h2.trans h1)).trans hb
    · exact hpar2 _ _ (by simp [Leaf.v]) hl'.1
  · -- no compulsory reply: every leaf is fine after Bob's move
    have hok : ∀ L, Safe c C p1 L ∨ AtMostOne c C p1 L := by
      intro L
      by_cases hvL : ∃ q, q.IsCore ∧ v = L.v c q
      · obtain ⟨q, hq, hvq⟩ := hvL
        by_contra hno
        push Not at hno
        exact hcomp ⟨L, q, hq, hvq, hno.1, hno.2⟩
      · push Not at hvL
        rcases hI.leaf L with h' | h'
        · exact Or.inl (h'.after hl.1)
        · exact Or.inr (h'.after (fun r hr he => hvL r hr he))
    by_cases hb1 : p1 (b c) = none
    · have hb0 : p (b c) = none := (play_eq_none.mp hb1).2
      have hcard : (forb (Gr k h) p1 (b c)).card < n := by
        rcases hI.hb with hb | hb
        · exact absurd hb0 hb
        · have : (forb (Gr k h) p1 (b c)).card ≤ (forb (Gr k h) p (b c)).card + 1 :=
            forb_card_play_le
          omega
      obtain ⟨f, hf⟩ := exists_legal_of_forb_card hb1 hcard
      refine ⟨b c, by simp, f, hf, ⟨hB1.after hf, fun L => ?_, Or.inl (by simp), ?_⟩⟩
      · rcases hok L with h' | h'
        · exact Or.inl (h'.after hb1)
        · exact Or.inr (h'.after (fun r _ he => by simp [Leaf.v] at he))
      · exact hpar2 _ _ (by simp) hb1
    · have hne : blanks (Fset k h c) p1 ≠ 0 := fun h0 => hodd (h0 ▸ ⟨0, rfl⟩)
      obtain ⟨v', hv', hvn'⟩ := exists_blank_of_blanks_ne_zero hne
      obtain ⟨a', hl', hok'⟩ := free_move hB1 hok hb1 hv' hvn'
      exact ⟨v', hv', a', hl', ⟨hB1.after hl', hok', Or.inl (play_ne_none hb1),
        hpar2 _ _ hv' hvn'⟩⟩

/-- **Section 2.1.** From the three-protected-color invariant Alice wins on the copy. -/
theorem Inv21.win (hn6 : 6 ≤ n) (hI : Inv21 c C p) : AliceWinsIn (Gr k h) (Fset k h c) false p :=
  aliceWinsIn_of_inv (Fset k h c) (Inv21 c C) (fun _ h => h.not_blocked hn6)
    (fun _ h v hv a hl => Or.inr (h.step hn6 hv hl)) p hI

end ZhuColoringGame

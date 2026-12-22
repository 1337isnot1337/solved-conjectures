import Conjectures.ZhuColoringGame.AliceMain

/-!
# Section 4: the leaf attack

Inside one leaf, with all of its outside neighbours colored, every core vertex admits exactly
the three colors `c0, pp, vv`, and `vv`, `ff` are not used outside next to the satellites.
Bob, to move on the blank leaf, wins the game restricted to the leaf.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

/-- The vertex set of a leaf. -/
abbrev Leaf.set (L : Leaf k h) (c : Fin 3) : Set (Vx k h) := leafSet c L.t L.w L.hw

lemma Leaf.v_mem_set {L : Leaf k h} {c : Fin 3} {q : LPos} : L.v c q ∈ L.set c := ⟨q, rfl⟩

lemma Leaf.mem_set {L : Leaf k h} {c : Fin 3} {v : Vx k h} : v ∈ L.set c ↔ ∃ q, v = L.v c q :=
  Iff.rfl

lemma leaf_nbr_cases {L : Leaf k h} {c : Fin 3} {q : LPos} {w : Vx k h}
    (hw : (Gr k h).Adj (L.v c q) w) :
    (∃ q', w = L.v c q' ∧ LAdj q q') ∨ ∀ q', w ≠ L.v c q' := by
  by_cases h' : ∃ q', w = L.v c q'
  · obtain ⟨q', rfl⟩ := h'
    exact Or.inl ⟨q', rfl, Leaf.adj_v.mp hw⟩
  · push Not at h'; exact Or.inr h'

section
variable (c : Fin 3) (L : Leaf k h) (c0 pp vv ff : Fin n) (p : Pos (Vx k h) n)

/-- The environment of the leaf attack. -/
structure LeafEnv : Prop where
  d0p : c0 ≠ pp
  d0v : c0 ≠ vv
  dpv : pp ≠ vv
  dfv : ff ≠ vv
  core_out : ∀ q, q.IsCore → ∀ w, (Gr k h).Adj (L.v c q) w → (∀ q', w ≠ L.v c q') →
    ∀ x, p w = some x → x ≠ c0 ∧ x ≠ pp ∧ x ≠ vv
  core_blk : ∀ q, q.IsCore → ∀ x, x ≠ c0 → x ≠ pp → x ≠ vv →
    ∃ w, (∀ q', w ≠ L.v c q') ∧ (Gr k h).Adj (L.v c q) w ∧ p w = some x
  sat_out : ∀ s, s.IsSat → ∀ w, (Gr k h).Adj (L.v c s) w → (∀ q', w ≠ L.v c q') →
    p w ≠ some vv ∧ p w ≠ some ff

end

variable {c : Fin 3} {L : Leaf k h} {c0 pp vv ff : Fin n} {p : Pos (Vx k h) n}

lemma LeafEnv.after (E : LeafEnv c L c0 pp vv ff p) {v : Vx k h} (hv : v ∈ L.set c) (a : Fin n) :
    LeafEnv c L c0 pp vv ff (play p v a) := by
  obtain ⟨q0, rfl⟩ := hv
  have out : ∀ w, (∀ q', w ≠ L.v c q') → play p (L.v c q0) a w = p w :=
    fun w hw => play_ne _ (hw q0)
  refine ⟨E.d0p, E.d0v, E.dpv, E.dfv, ?_, ?_, ?_⟩
  · intro q hq w hw hwo x hx; rw [out w hwo] at hx; exact E.core_out q hq w hw hwo x hx
  · intro q hq x h0 hp hv
    obtain ⟨w, hwo, hw, hx⟩ := E.core_blk q hq x h0 hp hv
    exact ⟨w, hwo, hw, by rw [out w hwo]; exact hx⟩
  · intro s hs w hw hwo; rw [out w hwo]; exact E.sat_out s hs w hw hwo

lemma LeafEnv.legal_core (E : LeafEnv c L c0 pp vv ff p) {q : LPos} (hq : q.IsCore) {x : Fin n}
    (hx : x = c0 ∨ x = pp ∨ x = vv) (hn : p (L.v c q) = none)
    (hnb : ∀ q', LAdj q q' → p (L.v c q') ≠ some x) : Legal (Gr k h) p (L.v c q) x := by
  refine ⟨hn, fun w hw hwx => ?_⟩
  rcases leaf_nbr_cases hw with ⟨q', rfl, hqq⟩ | hwo
  · exact hnb q' hqq hwx
  · obtain ⟨h0, hp, hv⟩ := E.core_out q hq w hw hwo x hwx
    rcases hx with rfl | rfl | rfl
    · exact h0 rfl
    · exact hp rfl
    · exact hv rfl

lemma LeafEnv.legal_sat (E : LeafEnv c L c0 pp vv ff p) {s : LPos} (hs : s.IsSat) {x : Fin n}
    (hx : x = vv ∨ x = ff) (hn : p (L.v c s) = none)
    (hnb : ∀ q', LAdj s q' → p (L.v c q') ≠ some x) : Legal (Gr k h) p (L.v c s) x := by
  refine ⟨hn, fun w hw hwx => ?_⟩
  rcases leaf_nbr_cases hw with ⟨q', rfl, hqq⟩ | hwo
  · exact hnb q' hqq hwx
  · obtain ⟨hv, hf⟩ := E.sat_out s hs w hw hwo
    rcases hx with rfl | rfl
    · exact hv hwx
    · exact hf hwx

lemma LeafEnv.core_color (E : LeafEnv c L c0 pp vv ff p) {q : LPos} (hq : q.IsCore) {x : Fin n}
    (hl : Legal (Gr k h) p (L.v c q) x) : x = c0 ∨ x = pp ∨ x = vv := by
  by_contra hne
  push Not at hne
  obtain ⟨w, -, hw, hwx⟩ := E.core_blk q hq x hne.1 hne.2.1 hne.2.2
  exact hl.2 w hw hwx

/-- A blank core vertex seeing `c0`, `pp`, `vv` inside the leaf is blocked. -/
lemma LeafEnv.blocked (E : LeafEnv c L c0 pp vv ff p) {q : LPos} (hq : q.IsCore)
    (hn : p (L.v c q) = none) (h0 : ∃ q', LAdj q q' ∧ p (L.v c q') = some c0)
    (hp : ∃ q', LAdj q q' ∧ p (L.v c q') = some pp) (hv : ∃ q', LAdj q q' ∧ p (L.v c q') = some vv) :
    BlockedIn (Gr k h) (L.set c) p := by
  refine ⟨L.v c q, Leaf.v_mem_set, hn, fun x => ?_⟩
  by_cases hx : x = c0 ∨ x = pp ∨ x = vv
  · rcases hx with rfl | rfl | rfl
    · obtain ⟨q', hqq, h'⟩ := h0; exact ⟨_, Leaf.adj_v.mpr hqq, h'⟩
    · obtain ⟨q', hqq, h'⟩ := hp; exact ⟨_, Leaf.adj_v.mpr hqq, h'⟩
    · obtain ⟨q', hqq, h'⟩ := hv; exact ⟨_, Leaf.adj_v.mpr hqq, h'⟩
  · push Not at hx
    obtain ⟨w, -, hw, hwx⟩ := E.core_blk q hq x hx.1 hx.2.1 hx.2.2
    exact ⟨w, hw, hwx⟩


/-! ### The delay potential -/

/-- The two vertices of `Y` seen by satellite `sp s`. -/
def ya (s : Fin 3) : Fin 7 := ⟨2 * s.val, by omega⟩
def yb (s : Fin 3) : Fin 7 := ⟨2 * s.val + 1, by omega⟩

lemma ladj_y_sp : ∀ (j : Fin 7) (s : Fin 3), LAdj (y j) (sp s) ↔ j = ya s ∨ j = yb s := by
  decide

lemma ladj_sp_y : ∀ (s : Fin 3) (j : Fin 7), LAdj (sp s) (y j) ↔ j = ya s ∨ j = yb s := by
  decide

lemma ya_ne_yb : ∀ s s' : Fin 3, ya s ≠ yb s' := by decide
lemma ya_inj : ∀ s s' : Fin 3, ya s = ya s' → s = s' := by decide
lemma yb_inj : ∀ s s' : Fin 3, yb s = yb s' → s = s' := by decide

section
variable (c : Fin 3) (L : Leaf k h) (vv : Fin n) (p : Pos (Vx k h) n)

/-- Vertices whose coloring counts as a delay. -/
def Del : LPos → Prop
  | sp _ => True
  | y j => ∀ s : Fin 3, LAdj (y j) (sp s) → p (L.v c (sp s)) ≠ some vv
  | _ => False

open Classical in
/-- The delay potential. -/
noncomputable def Phi : ℕ :=
  (Finset.univ.filter (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q)).card

end

lemma del_play_iff {q0 : LPos} {x : Fin n}
    (hq0 : ∀ s, q0 = sp s → x ≠ vv ∧ p (L.v c (sp s)) ≠ some vv) (q : LPos) :
    Del c L vv (play p (L.v c q0) x) q ↔ Del c L vv p q := by
  cases q with
  | y j =>
    simp only [Del]
    refine forall_congr' (fun s => imp_congr_right (fun _ => ?_))
    by_cases hs : q0 = sp s
    · subst hs
      rw [play_self]
      obtain ⟨h1, h2⟩ := hq0 s rfl
      simp only [ne_eq, Option.some.injEq]
      exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [play_ne _ (by rw [Ne, Leaf.v_inj]; exact Ne.symm hs)]
  | _ => simp [Del]

lemma phi_play1 {q0 : LPos} (hn : p (L.v c q0) = none) (hD : Del c L vv p q0) {x : Fin n}
    (hq0 : ∀ s, q0 = sp s → x ≠ vv ∧ p (L.v c (sp s)) ≠ some vv) :
    Phi c L vv (play p (L.v c q0) x) + 1 = Phi c L vv p := by
  classical
  unfold Phi
  have : (Finset.univ.filter (fun q : LPos =>
      play p (L.v c q0) x (L.v c q) = none ∧ Del c L vv (play p (L.v c q0) x) q)) =
      (Finset.univ.filter (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q)).erase q0 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, del_play_iff hq0]
    by_cases hq : q = q0
    · subst hq; simp
    · rw [play_ne _ (by rw [Ne, Leaf.v_inj]; exact hq)]; tauto
  convert Finset.card_erase_add_one (s := Finset.univ.filter
    (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q)) (a := q0) (by simp [hn, hD])

lemma phi_play3 {s : Fin 3} (hn : p (L.v c (sp s)) = none) (ha : p (L.v c (y (ya s))) = none)
    (hb : p (L.v c (y (yb s))) = none) :
    Phi c L vv (play p (L.v c (sp s)) vv) + 3 = Phi c L vv p := by
  classical
  unfold Phi
  set S := Finset.univ.filter (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q) with hS
  have hDa : ∀ j, (j = ya s ∨ j = yb s) → Del c L vv p (y j) := by
    intro j hj s' hs'
    have : s' = s := by
      rcases (ladj_y_sp j s').mp hs' with h1 | h1 <;> rcases hj with h2 | h2 <;> rw [h1] at h2
      · exact ya_inj _ _ h2
      · exact absurd h2 (ya_ne_yb _ _)
      · exact absurd h2.symm (ya_ne_yb _ _)
      · exact yb_inj _ _ h2
    subst this; rw [hn]; simp
  have m1 : sp s ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn, trivial⟩
  have m2 : y (ya s) ∈ S.erase (sp s) := by simp [hS, ha, hDa _ (Or.inl rfl)]
  have m3 : y (yb s) ∈ (S.erase (sp s)).erase (y (ya s)) := by
    have : yb s ≠ ya s := fun h => ya_ne_yb s s h.symm
    simp [hS, hb, hDa _ (Or.inr rfl), this]
  have : (Finset.univ.filter (fun q : LPos =>
      play p (L.v c (sp s)) vv (L.v c q) = none ∧ Del c L vv (play p (L.v c (sp s)) vv) q)) =
      ((S.erase (sp s)).erase (y (ya s))).erase (y (yb s)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hS]
    by_cases hq : q = sp s
    · subst hq; simp
    rw [play_ne _ (by rw [Ne, Leaf.v_inj]; exact hq)]
    cases q with
    | y j =>
      simp only [Del]
      by_cases hj : j = ya s ∨ j = yb s
      · have hfalse : ¬ ∀ s' : Fin 3, LAdj (y j) (sp s') →
            play p (L.v c (sp s)) vv (L.v c (sp s')) ≠ some vv := by
          intro hall; exact hall s ((ladj_y_sp j s).mpr hj) (play_self _ _ _)
        rcases hj with rfl | rfl <;> simp [hfalse, ya_ne_yb]
      · have hiff : (∀ s' : Fin 3, LAdj (y j) (sp s') →
            play p (L.v c (sp s)) vv (L.v c (sp s')) ≠ some vv) ↔
            (∀ s' : Fin 3, LAdj (y j) (sp s') → p (L.v c (sp s')) ≠ some vv) := by
          refine forall_congr' (fun s' => imp_congr_right (fun hs' => ?_))
          have : s' ≠ s := by rintro rfl; exact hj ((ladj_y_sp j s').mp hs')
          rw [play_ne _ (by rw [Ne, Leaf.v_inj]; simp [this])]
        push Not at hj
        rw [hiff]
        simp [hj.1, hj.2]
    | sp s' => simp [Del, hq]
    | x i => simp [Del]
    | sx => simp [Del]
  rw [this, Finset.card_erase_of_mem m3, Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1]
  have : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, m1⟩
  have : 2 ≤ S.card := by
    have := Finset.card_erase_of_mem m1
    have := Finset.card_pos.mpr ⟨_, m2⟩
    omega
  have : 3 ≤ S.card := by
    have := Finset.card_erase_of_mem m1
    have := Finset.card_erase_of_mem m2
    have := Finset.card_pos.mpr ⟨_, m3⟩
    omega
  omega


/-! ### The delay phase -/

section
variable (c : Fin 3) (L : Leaf k h) (c0 pp vv ff : Fin n) (p : Pos (Vx k h) n)

/-- Positions of the delay phase: a reserved pair `r` whose satellite has `vv`. -/
structure Delay (r : Fin 3) : Prop where
  env : LeafEnv c L c0 pp vv ff p
  hsx : p (L.v c sx) = some vv
  hX : ∀ i, p (L.v c (x i)) = none
  hY : ∀ j, p (L.v c (y j)) = none ∨ p (L.v c (y j)) = some vv
  hr : p (L.v c (sp r)) = some vv
  hra : p (L.v c (y (ya r))) = none
  hrb : p (L.v c (y (yb r))) = none

end

lemma even_of_succ {a b : ℕ} (h : a + 1 = b) (hb : ¬ Even b) : Even a := by
  subst h; rcases Nat.even_or_odd a with h' | h'
  · exact h'
  · exact absurd (h'.add_one) hb

lemma odd_of_succ {a b : ℕ} (h : a + 1 = b) (hb : Even b) : ¬ Even a := by
  subst h; intro h'; exact Nat.not_even_one ((Nat.even_add.mp hb).mp h')

lemma odd_of_add3 {a b : ℕ} (h : a + 3 = b) (hb : Even b) : ¬ Even a := by
  subst h; intro h'
  have : Even 3 := (Nat.even_add.mp hb).mp h'
  exact absurd this (by decide)

lemma v_ne {L : Leaf k h} {c : Fin 3} {q q' : LPos} (hq : q ≠ q') : L.v c q ≠ L.v c q' := by
  rw [Ne, Leaf.v_inj]; exact hq

lemma Delay.after {r : Fin 3} (D : Delay c L c0 pp vv ff p r) {q0 : LPos} {x : Fin n}
    (hX : ∀ i, q0 ≠ LPos.x i) (hsx : q0 ≠ sx) (hY : ∀ j, q0 = y j → x = vv)
    (hr : q0 ≠ sp r) (hra : q0 ≠ y (ya r)) (hrb : q0 ≠ y (yb r)) :
    Delay c L c0 pp vv ff (play p (L.v c q0) x) r := by
  refine ⟨D.env.after Leaf.v_mem_set x, ?_, fun i => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · rw [play_ne _ (v_ne (Ne.symm hsx))]; exact D.hsx
  · rw [play_ne _ (v_ne (Ne.symm (hX i)))]; exact D.hX i
  · by_cases hj : q0 = y j
    · subst hj; rw [play_self, hY j rfl]; exact Or.inr rfl
    · rw [play_ne _ (v_ne (Ne.symm hj))]; exact D.hY j
  · rw [play_ne _ (v_ne (Ne.symm hr))]; exact D.hr
  · rw [play_ne _ (v_ne (Ne.symm hra))]; exact D.hra
  · rw [play_ne _ (v_ne (Ne.symm hrb))]; exact D.hrb

/-- Bob can always answer with a delay when the potential is odd. -/
lemma Delay.bob {r : Fin 3} (D : Delay c L c0 pp vv ff p r) (hodd : ¬ Even (Phi c L vv p)) :
    ∃ q0 x, Legal (Gr k h) p (L.v c q0) x ∧ Delay c L c0 pp vv ff (play p (L.v c q0) x) r ∧
      Even (Phi c L vv (play p (L.v c q0) x)) := by
  classical
  have hpos : Phi c L vv p ≠ 0 := fun h' => hodd (h' ▸ ⟨0, rfl⟩)
  unfold Phi at hpos
  obtain ⟨q0, hq0⟩ := Finset.card_ne_zero.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq0
  obtain ⟨hn, hD⟩ := hq0
  cases q0 with
  | x i => exact absurd hD id
  | sx => exact absurd hD id
  | sp s =>
    have hsr : s ≠ r := by rintro rfl; rw [D.hr] at hn; cases hn
    refine ⟨sp s, ff, D.env.legal_sat (isSat_sp s) (Or.inr rfl) hn ?_, ?_, ?_⟩
    · intro q' hq' h'
      obtain ⟨j, rfl, -⟩ := ladj_sp.mp hq'
      rcases D.hY j with h2 | h2 <;> rw [h2] at h'
      · cases h'
      · exact D.env.dfv (Option.some_inj.mp h').symm
    · exact D.after (by simp) (by simp) (by simp) (by simp [hsr]) (by simp) (by simp)
    · refine even_of_succ (phi_play1 hn hD ?_) hodd
      intro s' hs'; cases hs'; exact ⟨D.env.dfv, by rw [hn]; simp⟩
  | y j =>
    have hjr : ∀ t, (t = ya r ∨ t = yb r) → j ≠ t := by
      rintro t ht rfl
      exact hD r ((ladj_y_sp _ r).mpr ht) D.hr
    refine ⟨y j, vv, D.env.legal_core (isCore_y j) (Or.inr (Or.inr rfl)) hn ?_, ?_, ?_⟩
    · intro q' hq' h'
      rcases ladj_y.mp hq' with ⟨i, rfl⟩ | ⟨s, rfl, hs⟩
      · rw [D.hX i] at h'; cases h'
      · exact hD s hq' h'
    · refine D.after (by simp) (by simp) (by intro j' hj'; rfl) (by simp) ?_ ?_
      · simp only [ne_eq, LPos.y.injEq]; exact hjr _ (Or.inl rfl)
      · simp only [ne_eq, LPos.y.injEq]; exact hjr _ (Or.inr rfl)
    · refine even_of_succ (phi_play1 hn hD ?_) hodd
      intro s' hs'; cases hs'


lemma fin3_succ_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

lemma other_color (E : LeafEnv c L c0 pp vv ff p) {x : Fin n} (hx : x = c0 ∨ x = pp) :
    ∃ e', ((x = c0 ∧ e' = pp) ∨ (x = pp ∧ e' = c0)) ∧ e' ≠ vv ∧ (e' = c0 ∨ e' = pp ∨ e' = vv) := by
  rcases hx with rfl | rfl
  · exact ⟨pp, Or.inl ⟨rfl, rfl⟩, E.dpv, Or.inr (Or.inl rfl)⟩
  · exact ⟨c0, Or.inr ⟨rfl, rfl⟩, E.d0v, Or.inl rfl⟩

/-- Two core vertices `q1, q2` adjacent to the core vertex `q` and carrying `c0, pp` in some
order, plus a `vv` neighbour, block `q`. -/
lemma LeafEnv.blocked2 (E : LeafEnv c L c0 pp vv ff p) {q q1 q2 q3 : LPos} (hq : q.IsCore)
    (hn : p (L.v c q) = none) (h1 : LAdj q q1) (h2 : LAdj q q2) (h3 : LAdj q q3) {x e' : Fin n}
    (he : (x = c0 ∧ e' = pp) ∨ (x = pp ∧ e' = c0)) (hx1 : p (L.v c q1) = some x)
    (hx2 : p (L.v c q2) = some e') (hx3 : p (L.v c q3) = some vv) :
    BlockedIn (Gr k h) (L.set c) p := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact E.blocked hq hn ⟨q1, h1, hx1⟩ ⟨q2, h2, hx2⟩ ⟨q3, h3, hx3⟩
  · exact E.blocked hq hn ⟨q2, h2, hx2⟩ ⟨q1, h1, hx1⟩ ⟨q3, h3, hx3⟩

/-- The delay phase is won by Bob. -/
theorem delay_win : ∀ p : Pos (Vx k h) n,
    (∃ r, Delay c L c0 pp vv ff p r ∧ Even (Phi c L vv p)) →
    BobWinsIn (Gr k h) (L.set c) true p := by
  refine bobWinsIn_of_inv _ _ ?_ ?_
  · rintro p ⟨r, D, -⟩ hc
    exact hc _ (Leaf.v_mem_set (q := LPos.x 0)) (D.hX 0)
  rintro p ⟨r, D, hev⟩ v hv col hl
  obtain ⟨q, rfl⟩ := hv
  right
  cases q with
  | sx => exact absurd (hl.1.symm.trans D.hsx) (by simp)
  | x i =>
    have hx := D.env.core_color (isCore_x i) hl
    have hx' : col = c0 ∨ col = pp := by
      rcases hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · subst h'; exact absurd D.hsx (hl.2 _ (Leaf.adj_v.mpr (ladj_x_sx i)))
    obtain ⟨e', he', hev', he3⟩ := other_color D.env hx'
    have E1 := D.env.after (Leaf.v_mem_set (q := LPos.x i)) col
    have hn1 : play p (L.v c (LPos.x i)) col (L.v c (LPos.x (i + 1))) = none := by
      rw [play_ne _ (v_ne (by simp [fin3_succ_ne]))]; exact D.hX _
    have hl2 : Legal (Gr k h) (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' := by
      refine E1.legal_core (isCore_x _) he3 hn1 (fun q' hq' h' => ?_)
      rcases ladj_x.mp hq' with ⟨j, rfl⟩ | rfl
      · rw [play_ne _ (v_ne (by simp))] at h'
        rcases D.hY j with h2 | h2 <;> rw [h2] at h'
        · cases h'
        · exact hev' (Option.some_inj.mp h').symm
      · rw [play_ne _ (v_ne (by simp)), D.hsx] at h'
        exact hev' (Option.some_inj.mp h').symm
    refine ⟨_, Leaf.v_mem_set, e', hl2, Or.inl ?_⟩
    refine (E1.after Leaf.v_mem_set e').blocked2 (q := y (ya r)) (isCore_y _) ?_
      (ladj_y_x i _) (ladj_y_x (i + 1) _) ((ladj_y_sp _ r).mpr (Or.inl rfl)) he' ?_ (play_self _ _ _) ?_
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hra
    · rw [play_ne _ (v_ne (by simp [fin3_succ_ne])), play_self]
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hr
  | y j =>
    have hx := D.env.core_color (isCore_y j) hl
    rcases hx with hx | hx | hx
    rotate_left 2
    · -- a delay with `vv`
      subst col
      have hjr : (j = ya r ∨ j = yb r) → False := fun ht =>
        hl.2 _ (Leaf.adj_v.mpr ((ladj_y_sp j r).mpr ht)) D.hr
      have hD : Del c L vv p (y j) := fun s hs => hl.2 _ (Leaf.adj_v.mpr hs)
      have D1 : Delay c L c0 pp vv ff (play p (L.v c (y j)) vv) r :=
        D.after (by simp) (by simp) (by intro j' h'; rfl) (by simp)
          (by simp only [ne_eq, LPos.y.injEq]; exact fun h' => hjr (Or.inl h'))
          (by simp only [ne_eq, LPos.y.injEq]; exact fun h' => hjr (Or.inr h'))
      have hodd := odd_of_succ (phi_play1 (x := vv) hl.1 hD (by intro s hs; cases hs)) hev
      obtain ⟨q0, col', hl', D2, hev2⟩ := D1.bob hodd
      exact ⟨_, Leaf.v_mem_set, col', hl', Or.inr ⟨r, D2, hev2⟩⟩
    all_goals
      obtain ⟨e', he', hev', he3⟩ := other_color D.env (by first | exact Or.inl hx | exact Or.inr hx)
      have E1 := D.env.after (Leaf.v_mem_set (q := y j)) col
      obtain ⟨t, ht, htj⟩ : ∃ t, (t = ya r ∨ t = yb r) ∧ t ≠ j := by
        by_cases h' : j = ya r
        · exact ⟨yb r, Or.inr rfl, by rw [h']; exact fun h2 => ya_ne_yb r r h2.symm⟩
        · exact ⟨ya r, Or.inl rfl, Ne.symm h'⟩
      have hn1 : play p (L.v c (y j)) col (L.v c (y t)) = none := by
        rw [play_ne _ (v_ne (by simp [htj]))]
        rcases ht with rfl | rfl
        · exact D.hra
        · exact D.hrb
      have hl2 : Legal (Gr k h) (play p (L.v c (y j)) col) (L.v c (y t)) e' := by
        refine E1.legal_core (isCore_y _) he3 hn1 (fun q' hq' h' => ?_)
        rcases ladj_y.mp hq' with ⟨i, rfl⟩ | ⟨s, rfl, hs⟩
        · rw [play_ne _ (v_ne (by simp)), D.hX i] at h'; cases h'
        · have : s = r := by
            have h3 := (ladj_y_sp t s).mp hq'
            rcases ht with rfl | rfl <;> rcases h3 with h3 | h3
            · exact (ya_inj _ _ h3).symm
            · exact absurd h3 (ya_ne_yb _ _)
            · exact absurd h3.symm (ya_ne_yb _ _)
            · exact (yb_inj _ _ h3).symm
          subst this
          rw [play_ne _ (v_ne (by simp)), D.hr] at h'
          exact hev' (Option.some_inj.mp h').symm
      refine ⟨_, Leaf.v_mem_set, e', hl2, Or.inl ?_⟩
      refine (E1.after Leaf.v_mem_set e').blocked2 (q := LPos.x 0) (isCore_x _) ?_
        (ladj_x_y 0 j) (ladj_x_y 0 t) (ladj_x_sx 0) he' ?_ (play_self _ _ _) ?_
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hX 0
      · rw [play_ne _ (v_ne (by simp [Ne.symm htj])), play_self]
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hsx
  | sp s =>
    have hsr : s ≠ r := by rintro rfl; exact absurd (hl.1.symm.trans D.hr) (by simp)
    have D1 : Delay c L c0 pp vv ff (play p (L.v c (sp s)) col) r :=
      D.after (by simp) (by simp) (by simp) (by simp [hsr]) (by simp) (by simp)
    have hodd : ¬ Even (Phi c L vv (play p (L.v c (sp s)) col)) := by
      by_cases hxv : col = vv
      · subst hxv
        have hya : p (L.v c (y (ya s))) = none := by
          rcases D.hY (ya s) with h' | h'
          · exact h'
          · exact absurd h' (hl.2 _ (Leaf.adj_v.mpr ((ladj_sp_y s _).mpr (Or.inl rfl))))
        have hyb : p (L.v c (y (yb s))) = none := by
          rcases D.hY (yb s) with h' | h'
          · exact h'
          · exact absurd h' (hl.2 _ (Leaf.adj_v.mpr ((ladj_sp_y s _).mpr (Or.inr rfl))))
        exact odd_of_add3 (phi_play3 hl.1 hya hyb) hev
      · refine odd_of_succ (phi_play1 hl.1 trivial ?_) hev
        intro s' hs'; cases hs'; exact ⟨hxv, by rw [hl.1]; simp⟩
    obtain ⟨q0, col', hl', D2, hev2⟩ := D1.bob hodd
    exact ⟨_, Leaf.v_mem_set, col', hl', Or.inr ⟨r, D2, hev2⟩⟩


/-! ### The opening of the leaf attack -/

lemma pick_pair : ∀ q : LPos, ∃ s : Fin 3, q ≠ sp s ∧ q ≠ y (ya s) ∧ q ≠ y (yb s) := by decide

/-- Two colors `c0, pp` in `X` and all pairs untouched: Bob wins with Alice to move. -/
lemma xdouble_win (E : LeafEnv c L c0 pp vv ff p) {i1 i2 : Fin 3}
    (hx1 : p (L.v c (LPos.x i1)) = some c0) (hx2 : p (L.v c (LPos.x i2)) = some pp)
    (hU : ∀ s, p (L.v c (sp s)) = none ∧ p (L.v c (y (ya s))) = none ∧
      p (L.v c (y (yb s))) = none) :
    BobWinsIn (Gr k h) (L.set c) true p := by
  refine BobWinsIn.alice (fun hc => hc _ (Leaf.v_mem_set (q := sp 0)) (hU 0).1) ?_
  rintro v ⟨q, rfl⟩ col hl
  obtain ⟨s, h1, h2, h3⟩ := pick_pair q
  obtain ⟨hs, ha, hb⟩ := hU s
  have E1 := E.after (Leaf.v_mem_set (q := q)) col
  have hl2 : Legal (Gr k h) (play p (L.v c q) col) (L.v c (sp s)) vv := by
    refine E1.legal_sat (isSat_sp s) (Or.inl rfl) (by rw [play_ne _ (v_ne (Ne.symm h1))]; exact hs)
      (fun q' hq' h' => ?_)
    obtain ⟨j, rfl, hj⟩ := ladj_sp.mp hq'
    have hj' : j = ya s ∨ j = yb s := (ladj_sp_y s j).mp hq'
    rcases hj' with rfl | rfl
    · rw [play_ne _ (v_ne (Ne.symm h2)), ha] at h'; cases h'
    · rw [play_ne _ (v_ne (Ne.symm h3)), hb] at h'; cases h'
  refine BobWinsIn.bob _ vv Leaf.v_mem_set hl2 (BobWinsIn.blocked ?_)
  refine (E1.after Leaf.v_mem_set vv).blocked (q := y (ya s)) (isCore_y _) ?_
    ⟨LPos.x i1, ladj_y_x _ _, play_of_some hl2 (play_of_some hl hx1)⟩
    ⟨LPos.x i2, ladj_y_x _ _, play_of_some hl2 (play_of_some hl hx2)⟩
    ⟨sp s, (ladj_y_sp _ s).mpr (Or.inl rfl), play_self _ _ _⟩
  rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (Ne.symm h2))]; exact ha

lemma phi_st1 (hblank : ∀ q, q ≠ sx → p (L.v c q) = none) (hsx : p (L.v c sx) = some vv) :
    Phi c L vv p = 10 := by
  classical
  unfold Phi
  have key : ∀ q : LPos, (p (L.v c q) = none ∧ Del c L vv p q) ↔
      (q.IsSat ∧ q ≠ sx) ∨ (∃ j, q = y j) := by
    intro q
    cases q with
    | x i => simp [Del]
    | sx => simp [hsx, Del]
    | sp s => simp [Del, hblank (sp s) (by simp)]
    | y j =>
      simp only [Del, hblank (y j) (by simp), true_and]
      refine ⟨fun _ => Or.inr ⟨j, rfl⟩, fun _ s _ => ?_⟩
      rw [hblank (sp s) (by simp)]; simp
  rw [Finset.filter_congr (fun q _ => key q)]
  decide

/-- After Bob's first move `vv` on the satellite of `X`, Bob wins. -/
lemma st1_win (E : LeafEnv c L c0 pp vv ff p) (hsx : p (L.v c sx) = some vv)
    (hblank : ∀ q, q ≠ sx → p (L.v c q) = none) :
    BobWinsIn (Gr k h) (L.set c) true p := by
  refine BobWinsIn.alice (fun hc => hc _ (Leaf.v_mem_set (q := sp 0)) (hblank _ (by simp))) ?_
  rintro v ⟨q, rfl⟩ col hl
  have E1 := E.after (Leaf.v_mem_set (q := q)) col
  -- the delay case, shared by moves on `Y` with `vv` and on the satellites `sp`
  have delay : (∀ i, q ≠ LPos.x i) → q ≠ sx → (∀ j, q = y j → col = vv) →
      (∀ s, q = sp s → col = vv → p (L.v c (y (ya s))) = none ∧ p (L.v c (y (yb s))) = none) →
      BobWinsIn (Gr k h) (L.set c) false (play p (L.v c q) col) := by
    intro hqx hqsx hqy hqsp
    obtain ⟨r, h1, h2, h3⟩ := pick_pair q
    have hn1 : play p (L.v c q) col (L.v c (sp r)) = none := by
      rw [play_ne _ (v_ne (Ne.symm h1))]; exact hblank _ (by simp)
    have hna : play p (L.v c q) col (L.v c (y (ya r))) = none := by
      rw [play_ne _ (v_ne (Ne.symm h2))]; exact hblank _ (by simp)
    have hnb : play p (L.v c q) col (L.v c (y (yb r))) = none := by
      rw [play_ne _ (v_ne (Ne.symm h3))]; exact hblank _ (by simp)
    have hl2 : Legal (Gr k h) (play p (L.v c q) col) (L.v c (sp r)) vv := by
      refine E1.legal_sat (isSat_sp r) (Or.inl rfl) hn1 (fun q' hq' h' => ?_)
      obtain ⟨j, rfl, -⟩ := ladj_sp.mp hq'
      rcases (ladj_sp_y r j).mp hq' with rfl | rfl
      · rw [hna] at h'; cases h'
      · rw [hnb] at h'; cases h'
    refine BobWinsIn.bob _ vv Leaf.v_mem_set hl2 (delay_win (c0 := c0) (pp := pp) (vv := vv) (ff := ff) _ ⟨r, ?_, ?_⟩)
    · refine ⟨E1.after Leaf.v_mem_set vv, ?_, fun i => ?_, fun j => ?_, play_self _ _ _, ?_, ?_⟩
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (Ne.symm hqsx))]; exact hsx
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (Ne.symm (hqx i)))]
        exact hblank _ (by simp)
      · rw [play_ne _ (v_ne (by simp))]
        by_cases hj : q = y j
        · subst hj; rw [play_self, hqy j rfl]; exact Or.inr rfl
        · rw [play_ne _ (v_ne (Ne.symm hj))]; exact Or.inl (hblank _ (by simp))
      · rw [play_ne _ (v_ne (by simp))]; exact hna
      · rw [play_ne _ (v_ne (by simp))]; exact hnb
    · have h10 := phi_st1 hblank hsx
      have h2' := phi_play3 (vv := vv) hn1 hna hnb
      have h1' : Phi c L vv (play p (L.v c q) col) + 1 = Phi c L vv p ∨
          Phi c L vv (play p (L.v c q) col) + 3 = Phi c L vv p := by
        cases q with
        | x i => exact absurd rfl (hqx i)
        | sx => exact absurd rfl hqsx
        | y j =>
          left
          refine phi_play1 hl.1 (fun s _ => by rw [hblank _ (by simp)]; simp) ?_
          intro s hs; cases hs
        | sp s =>
          by_cases hcv : col = vv
          · subst hcv; right
            obtain ⟨ha, hb⟩ := hqsp s rfl rfl
            exact phi_play3 hl.1 ha hb
          · left
            refine phi_play1 hl.1 trivial ?_
            intro s' hs'; cases hs'; exact ⟨hcv, by rw [hl.1]; simp⟩
      rw [Nat.even_iff]; omega
  cases q with
  | sx => exact absurd (hl.1.symm.trans hsx) (by simp)
  | sp s =>
    refine delay (by simp) (by simp) (by simp) ?_
    intro s' hs' hcv; cases hs'
    exact ⟨hblank _ (by simp), hblank _ (by simp)⟩
  | x i =>
    have hx := E.core_color (isCore_x i) hl
    have hx' : col = c0 ∨ col = pp := by
      rcases hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · subst h'; exact absurd hsx (hl.2 _ (Leaf.adj_v.mpr (ladj_x_sx i)))
    obtain ⟨e', he', hev', he3⟩ := other_color E hx'
    have hl2 : Legal (Gr k h) (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' := by
      refine E1.legal_core (isCore_x _) he3
        (by rw [play_ne _ (v_ne (by simp [fin3_succ_ne]))]; exact hblank _ (by simp))
        (fun q' hq' h' => ?_)
      rcases ladj_x.mp hq' with ⟨j, rfl⟩ | rfl
      · rw [play_ne _ (v_ne (by simp)), hblank _ (by simp)] at h'; cases h'
      · rw [play_ne _ (v_ne (by simp)), hsx] at h'
        exact hev' (Option.some_inj.mp h').symm
    refine BobWinsIn.bob _ e' Leaf.v_mem_set hl2 ?_
    have hU : ∀ s, play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e'
        (L.v c (sp s)) = none ∧
        play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' (L.v c (y (ya s))) = none ∧
        play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' (L.v c (y (yb s))) = none := by
      intro s
      refine ⟨?_, ?_, ?_⟩ <;>
        rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))] <;> exact hblank _ (by simp)
    have hxi : play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e'
        (L.v c (LPos.x i)) = some col := by
      rw [play_ne _ (v_ne (by simp [fin3_succ_ne, Ne.symm (fin3_succ_ne i)])), play_self]
    have hxi1 : play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e'
        (L.v c (LPos.x (i + 1))) = some e' := play_self _ _ _
    have E2 := E1.after (Leaf.v_mem_set (q := LPos.x (i + 1))) e'
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact xdouble_win E2 hxi hxi1 hU
    · exact xdouble_win E2 hxi1 hxi hU
  | y j =>
    have hx := E.core_color (isCore_y j) hl
    by_cases hcv : col = vv
    · subst hcv
      exact delay (by simp) (by simp) (by intro j' _; rfl) (by simp)
    have hx' : col = c0 ∨ col = pp := by
      rcases hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd h' hcv
    obtain ⟨e', he', hev', he3⟩ := other_color E hx'
    obtain ⟨t, htj⟩ : ∃ t : Fin 7, t ≠ j := ⟨if j = 0 then 1 else 0, by split_ifs with h0 <;> [simp [h0]; exact fun h2 => h0 h2.symm]⟩
    have hl2 : Legal (Gr k h) (play p (L.v c (y j)) col) (L.v c (y t)) e' := by
      refine E1.legal_core (isCore_y _) he3
        (by rw [play_ne _ (v_ne (by simp [htj]))]; exact hblank _ (by simp))
        (fun q' hq' h' => ?_)
      rcases ladj_y.mp hq' with ⟨i, rfl⟩ | ⟨s, rfl, -⟩
      · rw [play_ne _ (v_ne (by simp)), hblank _ (by simp)] at h'; cases h'
      · rw [play_ne _ (v_ne (by simp)), hblank _ (by simp)] at h'; cases h'
    refine BobWinsIn.bob _ e' Leaf.v_mem_set hl2 (BobWinsIn.blocked ?_)
    refine (E1.after Leaf.v_mem_set e').blocked2 (q := LPos.x 0) (isCore_x _) ?_
      (ladj_x_y 0 j) (ladj_x_y 0 t) (ladj_x_sx 0) he' ?_ (play_self _ _ _) ?_
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact hblank _ (by simp)
    · rw [play_ne _ (v_ne (by simp [Ne.symm htj])), play_self]
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact hsx

/-- **Section 4.** On a blank leaf in the environment of the attack, Bob (to move) wins the game
restricted to the leaf. -/
theorem leaf_win (E : LeafEnv c L c0 pp vv ff p) (hall : ∀ q, p (L.v c q) = none) :
    BobWinsIn (Gr k h) (L.set c) false p := by
  have hl : Legal (Gr k h) p (L.v c sx) vv := by
    refine E.legal_sat isSat_sx (Or.inl rfl) (hall _) (fun q' hq' h' => ?_)
    rw [hall] at h'; cases h'
  refine BobWinsIn.bob _ vv Leaf.v_mem_set hl (st1_win (E.after Leaf.v_mem_set vv) (play_self _ _ _)
    (fun q hq => ?_))
  rw [play_ne _ (v_ne hq)]; exact hall q

end ZhuColoringGame

import Conjectures.ZhuColoringGame.BobND

/-!
# The control phase (Section 3.1)

Bob colors controls until all `2k - 2` of them are colored, following the three rules of
Section 3.1.  The potential `2 Kc + Oc + 2 d ≤ Cc + 2 r` (with ghost flags `d` for an Alice
deviation on the controls and `r` for Bob's single possibly new color in rule 1) yields the two
bounds needed by `ctrl_end_win`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

section counts
variable {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n}

lemma cnt_zero {P : Vx k h → Prop} (h0 : cnt P p = 0) {v : Vx k h} (hv : P v) : p v = none := by
  classical
  by_contra hne
  have hpos : 0 < cnt P p := by
    unfold cnt; exact Finset.card_pos.mpr ⟨v, by simp [hv, hne]⟩
  omega

lemma nU_sum : n0U c c0 p + n1U c c0 p =
    (univ.filter (fun i : Fin 3 => p (u c i) ≠ none)).card := by
  classical
  unfold n0U n1U
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h' | ⟨h', -⟩)
      · rw [h']; simp
      · exact h'
    · intro h'; by_cases h2 : p (u c i) = some c0
      · exact Or.inl h2
      · exact Or.inr ⟨h', h2⟩
  · rw [disjoint_left]; intro i h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h2.2 h1

lemma nU_le_two (hb : ∃ i, p (u c i) = none) : n0U c c0 p + n1U c c0 p ≤ 2 := by
  classical
  rw [nU_sum]
  obtain ⟨i, hi⟩ := hb
  have : (univ.filter (fun i : Fin 3 => p (u c i) ≠ none)).card < (univ : Finset (Fin 3)).card :=
    card_lt_card ⟨subset_univ _, fun h' => by have := h' (mem_univ i); simp [hi] at this⟩
  simp only [card_univ, Fintype.card_fin] at this
  omega

lemma nU_eq_three (hf : ∀ i, p (u c i) ≠ none) : n0U c c0 p + n1U c c0 p = 3 := by
  classical
  rw [nU_sum, filter_true_of_mem (fun i _ => hf i)]; simp

lemma n0U_play_u {i : Fin 3} (hv : p (u c i) = none) :
    n0U c c0 (play p (u c i) c0) = n0U c c0 p + 1 := by
  rw [n0U_play hv]; simp

lemma n1U_play_u {i : Fin 3} (hv : p (u c i) = none) :
    n1U c c0 (play p (u c i) c0) = n1U c c0 p := by
  rw [n1U_play hv]; simp

lemma n0U_play_off {v : Vx k h} (hv : p v = none) (hu : ∀ i, v ≠ u c i) (x : Fin n) :
    n0U c c0 (play p v x) = n0U c c0 p := by
  have : ¬ ∃ i, u c i = v := fun ⟨i, hi⟩ => hu i hi.symm
  rw [n0U_play hv]; simp [this]

lemma n1U_play_off {v : Vx k h} (hv : p v = none) (hu : ∀ i, v ≠ u c i) (x : Fin n) :
    n1U c c0 (play p v x) = n1U c c0 p := by
  have : ¬ ∃ i, u c i = v := fun ⟨i, hi⟩ => hu i hi.symm
  rw [n1U_play hv]; simp [this]

lemma exists_blank_bb (hlt : nB c p < k - 3) : ∃ j, p (bb c j) = none := by
  classical
  by_contra hall
  have hall' : ∀ j, p (bb c j) ≠ none := fun j h' => hall ⟨j, h'⟩
  unfold nB at hlt
  rw [filter_true_of_mem (fun j _ => hall' j)] at hlt
  simp at hlt

lemma nA_le : nA c p ≤ k - 3 := by
  classical
  unfold nA; exact (card_le_univ _).trans (by simp)

lemma exists_A_colored (h1 : 1 ≤ nA c p) : ∃ i x, p (a c i) = some x := by
  classical
  unfold nA at h1
  obtain ⟨i, hi⟩ := card_pos.mp h1
  simp only [mem_filter, mem_univ, true_and] at hi
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hi
  exact ⟨i, x, hx⟩

lemma nB_le_cpB (hall : ∀ j y, p (bb c j) = some y → ∃ i, p (a c i) = some y) :
    nB c p ≤ cpB c p := by
  classical
  unfold nB cpB
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hj
  exact ⟨y, hy, hall j y hy⟩

lemma uok_of (h1 : n1U c c0 p ≤ 1) (h2 : n1U c c0 p ≤ n0U c c0 p) : UOk c c0 p := by
  classical
  refine ⟨fun i j hi1 hi2 hj1 hj2 => ?_, fun ⟨i, hi1, hi2⟩ => ?_⟩
  · unfold n1U at h1
    exact card_le_one.mp h1 i (by simp [hi1, hi2]) j (by simp [hj1, hj2])
  · have : 1 ≤ n1U c c0 p := by unfold n1U; exact card_pos.mpr ⟨i, by simp [hi1, hi2]⟩
    have h3 : 0 < n0U c c0 p := by omega
    unfold n0U at h3
    obtain ⟨j, hj⟩ := card_pos.mp h3
    exact ⟨j, by simpa using hj⟩

lemma cnt_eq_zero_of {P : Vx k h → Prop} (hP : ∀ v, P v → p v = none) : cnt P p = 0 := by
  classical
  unfold cnt
  rw [card_eq_zero]
  ext v
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not]
  exact hP v

lemma Kc_pos {f : Fin n} (hb : p (b c) = some f) (hf : f ≠ c0) : 1 ≤ Kc c c0 p := by
  classical
  unfold Kc
  exact card_pos.mpr ⟨f, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hf, b c, by simp, hb⟩⟩

end counts

/-- The invariant at Bob's turns of the control phase. -/
structure CtrlInv (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) (r d : ℕ) : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  par : Even (blanks (Fset k h c) p)
  hU1 : n1U c c0 p ≤ 1
  hU2 : n1U c c0 p ≤ n0U c c0 p
  hr : r ≤ 1
  hd : d ≤ 1
  phi : 2 * Kc c c0 p + Oc c p + 2 * d ≤ Cc c p + 2 * r
  hr1 : r = 1 → d = 1 ∨ 1 ≤ Oc c p
  hr2 : r = 1 → p (b c) ≠ none
  hnd : d = 0 → Oc c p = 0 → p (b c) = none → NoDev c c0 p 0

/-- The invariant at Alice's turns of the control phase. -/
structure AftInv (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) (r d : ℕ) : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  par : ¬ Even (blanks (Fset k h c) p)
  hU1 : n1U c c0 p ≤ 1
  hU2 : n1U c c0 p ≤ n0U c c0 p
  hU3 : (∃ i, p (u c i) = none) → n1U c c0 p + 1 ≤ n0U c c0 p
  hr : r ≤ 1
  hd : d ≤ 1
  phi : 2 * Kc c c0 p + Oc c p + 2 * d + 1 ≤ Cc c p + 2 * r
  hr1 : r = 1 → d = 1 ∨ 1 ≤ Oc c p
  hr2 : r = 1 → p (b c) ≠ none
  hnd : d = 0 → Oc c p = 0 → p (b c) = none → NoDev c c0 p 1

variable {c : Fin 3} {c0 : Fin n} {p q : Pos (Vx k h) n} {r d : ℕ}

/-- Any Alice move in the copy restores the invariant (with an updated deviation flag). -/
lemma AftInv.alice (A : AftInv c c0 q r d) {w : Vx k h} (hw : w ∈ Fset k h c) {y : Fin n}
    (hl : Legal (Gr k h) q w y) : ∃ d', CtrlInv c c0 (play q w y) r d' := by
  classical
  have hn := hl.1
  have hzw : z ≠ w := by rintro rfl; exact not_mem_Fset_z hw
  have hCc := cnt_play (IsCtrl c) hn y
  have hOc := cnt_play (fun v => v ∈ Fset k h c ∧ ¬ IsCtrl c v) hn y
  have hU : n1U c c0 (play q w y) ≤ 1 ∧ n1U c c0 (play q w y) ≤ n0U c c0 (play q w y) := by
    rw [n0U_play hn, n1U_play hn]
    by_cases hwu : ∃ i, u c i = w
    · obtain ⟨i, rfl⟩ := hwu
      have h3 := A.hU3 ⟨i, hn⟩
      have h4 := nU_le_two (c0 := c0) (⟨i, hn⟩ : ∃ i', q (u c i') = none)
      split_ifs <;> omega
    · simp only [hwu, false_and, ↓reduceIte, add_zero]; exact ⟨A.hU1, A.hU2⟩
  have common : ∀ d', d' ≤ 1 →
      2 * Kc c c0 (play q w y) + Oc c (play q w y) + 2 * d' ≤ Cc c (play q w y) + 2 * r →
      (r = 1 → d' = 1 ∨ 1 ≤ Oc c (play q w y)) →
      (d' = 0 → Oc c (play q w y) = 0 → play q w y (b c) = none →
        NoDev c c0 (play q w y) 0) → CtrlInv c c0 (play q w y) r d' :=
    fun d' hd' hphi hr1 hnd =>
      ⟨A.proper.play hl, by rw [play_ne _ hzw]; exact A.hz, Odd.blanks_play hw hn A.par, hU.1, hU.2,
        A.hr, hd', hphi, hr1, fun h' => play_ne_none (A.hr2 h'), hnd⟩
  have hphi := A.phi
  by_cases hc : IsCtrl c w
  · have hOc' : Oc c (play q w y) = Oc c q := by simp only [hc, not_true_eq_false, and_false, ↓reduceIte, add_zero] at hOc; exact hOc
    have hCc' : Cc c (play q w y) = Cc c q + 1 := by simp only [hc, ↓reduceIte] at hCc; exact hCc
    by_cases hf : y ≠ c0 ∧ ¬ CtrlColor c q y
    · refine ⟨d, common d A.hd ?_ ?_ ?_⟩
      · have := Kc_play_le (c := c) (c0 := c0) q w y; omega
      · rw [hOc']; exact A.hr1
      · intro hd0 hO0 hbn
        rw [hOc'] at hO0
        obtain ⟨hwb, hbq⟩ := play_eq_none.mp hbn
        exact (A.hnd hd0 hO0 hbq).alice hc (Ne.symm hwb) hn hf.1 hf.2
    · have hy : y = c0 ∨ CtrlColor c q y := by
        rcases not_and_or.mp hf with h' | h'
        · exact Or.inl (not_not.mp h')
        · exact Or.inr (not_not.mp h')
      refine ⟨1, common 1 le_rfl ?_ ?_ ?_⟩
      · have := Kc_play_same (c := c) (c0 := c0) q w hy; omega
      · intro _; left; rfl
      · intro h'; exact absurd h' one_ne_zero
  · have hOc' : Oc c (play q w y) = Oc c q + 1 := by simp only [hc, hw, not_false_eq_true, and_self, ↓reduceIte] at hOc; exact hOc
    have hCc' : Cc c (play q w y) = Cc c q := by simp only [hc, ↓reduceIte, add_zero] at hCc; exact hCc
    refine ⟨d, common d A.hd ?_ ?_ ?_⟩
    · have := Kc_play_nonctrl (c0 := c0) q hc y; omega
    · intro _; right; omega
    · intro _ h0; omega

/-- Packaging a Bob control move. -/
lemma aft_of (I : CtrlInv c c0 p r d) {v : Vx k h} (hv : IsCtrl c v) {x : Fin n}
    (hl : Legal (Gr k h) p v x) {r' : ℕ} (hr' : r' ≤ 1)
    (hK : Kc c c0 (play p v x) + r ≤ Kc c c0 p + r')
    (hU : n1U c c0 (play p v x) ≤ 1 ∧ n1U c c0 (play p v x) ≤ n0U c c0 (play p v x) ∧
      ((∃ i, play p v x (u c i) = none) → n1U c c0 (play p v x) + 1 ≤ n0U c c0 (play p v x)))
    (hr1 : r' = 1 → d = 1 ∨ 1 ≤ Oc c p) (hr2 : r' = 1 → play p v x (b c) ≠ none)
    (hnd : d = 0 → Oc c p = 0 → play p v x (b c) = none → NoDev c c0 (play p v x) 1) :
    AftInv c c0 (play p v x) r' d := by
  classical
  have hCc : Cc c (play p v x) = Cc c p + 1 := by
    have := cnt_play (IsCtrl c) hl.1 x; simp only [hv, ↓reduceIte] at this; exact this
  have hOc : Oc c (play p v x) = Oc c p := by
    have := cnt_play (fun w => w ∈ Fset k h c ∧ ¬ IsCtrl c w) hl.1 x
    simp only [hv, not_true_eq_false, and_false, ↓reduceIte, add_zero] at this; exact this
  have hzv : z ≠ v := by rintro rfl; exact not_isCtrl_z hv
  refine ⟨I.proper.play hl, by rw [play_ne _ hzv]; exact I.hz,
    Even.blanks_play (isCtrl_inF hv) hl.1 I.par, hU.1, hU.2.1, hU.2.2, hr', I.hd, ?_, ?_, hr2, ?_⟩
  · rw [hCc, hOc]; have := I.phi; omega
  · rw [hOc]; exact hr1
  · rw [hOc]; exact hnd

/-- **Bob's control move** (rules of Section 3.1). -/
theorem CtrlInv.bob (I : CtrlInv c c0 p r d) (hbl : ∃ v, IsCtrl c v ∧ p v = none) :
    BlockedIn (Gr k h) (Fset k h c) p ∨
      ∃ v x r', IsCtrl c v ∧ Legal (Gr k h) p v x ∧ AftInv c c0 (play p v x) r' d := by
  classical
  by_cases hUb : ∃ i, p (u c i) = none
  · -- a blank vertex of `U` gets the hub color
    obtain ⟨i, hi⟩ := hUb
    have hl : Legal (Gr k h) p (u c i) c0 :=
      ⟨hi, fun w hw => isW_ne_hub I.proper I.hz (adj_u.mp hw)⟩
    refine Or.inr ⟨u c i, c0, r, by simp, hl, aft_of I (by simp) hl I.hr ?_ ?_ I.hr1 ?_ ?_⟩
    · have := Kc_play_same (c := c) (c0 := c0) p (u c i) (x := c0) (Or.inl rfl); omega
    · rw [n0U_play_u hi, n1U_play_u hi]
      have := I.hU1; have := I.hU2
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · intro h'; exact play_ne_none (I.hr2 h')
    · intro hd0 hO0 hbn
      have hbp : p (b c) = none := by rwa [play_ne _ (by simp)] at hbn
      exact (I.hnd hd0 hO0 hbp).bobU hi
  have hUf : ∀ i, p (u c i) ≠ none := fun i h' => hUb ⟨i, h'⟩
  have hUoff : ∀ v x, p v = none → (∀ i, v ≠ u c i) →
      n1U c c0 (play p v x) ≤ 1 ∧ n1U c c0 (play p v x) ≤ n0U c c0 (play p v x) ∧
      ((∃ i, play p v x (u c i) = none) →
        n1U c c0 (play p v x) + 1 ≤ n0U c c0 (play p v x)) := by
    intro v x hv hvu
    rw [n0U_play_off hv hvu, n1U_play_off hv hvu]
    exact ⟨I.hU1, I.hU2, fun ⟨i, hi⟩ => absurd (play_eq_none.mp hi).2 (hUf i)⟩
  by_cases hbc : p (b c) = none
  · have hr0 : r = 0 := by
      have := I.hr
      by_contra h'
      exact I.hr2 (by omega) hbc
    by_cases hdev : d = 1 ∨ 1 ≤ Oc c p
    · -- rule 1
      by_cases hB : BlockedIn (Gr k h) (Fset k h c) p
      · exact Or.inl hB
      obtain ⟨x, hl⟩ := exists_legal_of_not_blocked hB (isCtrl_inF (by simp : IsCtrl c (b c))) hbc
      refine Or.inr ⟨b c, x, 1, by simp, hl,
        aft_of I (by simp) hl le_rfl ?_ (hUoff _ x hbc (by simp)) (fun _ => hdev)
          (fun _ => by simp) (fun _ _ h' => by simp at h')⟩
      have := Kc_play_le (c := c) (c0 := c0) p (b c) x; omega
    have hd0 : d = 0 := by have := I.hd; omega
    have hO0 : Oc c p = 0 := by omega
    have N := I.hnd hd0 hO0 hbc
    have hcore : ∀ t w hw q, LPos.IsCore q → p (lf c t w hw q) = none :=
      fun t w hw q hq => cnt_zero hO0 (P := fun v => v ∈ Fset k h c ∧ ¬ IsCtrl c v)
        ⟨by simp, by simp⟩
    by_cases hC2 : ∃ j y, p (bb c j) = some y ∧ ∀ i, p (a c i) ≠ some y
    · -- rule 2
      obtain ⟨j, y, hy, hyA⟩ := hC2
      have hl : Legal (Gr k h) p (b c) y := by
        refine ⟨hbc, fun w hw => ?_⟩
        rcases adj_b.mp hw with rfl | ⟨j', rfl⟩ | ⟨i, rfl⟩ | ⟨t, w', hw', q, hq, rfl⟩
        · rw [I.hz]; exact fun h' => (N.hB j y hy).1 (Option.some.inj h').symm
        · exact (N.hB j y hy).2 j'
        · exact hyA i
        · rw [hcore t w' hw' q hq]; simp
      refine Or.inr ⟨b c, y, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ y hbc (by simp)) I.hr1 (fun h' => absurd h' (by omega))
        (fun _ _ h' => by simp at h')⟩
      have := Kc_play_same (c := c) (c0 := c0) p (b c) (x := y) (Or.inr ⟨bb c j, by simp, hy⟩)
      omega
    · -- rule 3
      have hall : ∀ j y, p (bb c j) = some y → ∃ i, p (a c i) = some y := fun j y hy => by
        by_contra h'
        exact hC2 ⟨j, y, hy, fun i hi => h' ⟨i, hi⟩⟩
      have h1 := nB_le_cpB hall
      have h2 := N.hcp
      have h3 := N.heq
      have h4 := nU_eq_three (c0 := c0) hUf
      have h5 := I.hU1
      have h6 := nA_le (c := c) (p := p)
      have hA1 : 1 ≤ nA c p := by omega
      have hB1 : nB c p < k - 3 := by omega
      obtain ⟨i, x, hx⟩ := exists_A_colored hA1
      obtain ⟨j, hj⟩ := exists_blank_bb hB1
      have hl : Legal (Gr k h) p (bb c j) x := by
        refine ⟨hj, fun w hw => ?_⟩
        rcases adj_bb.mp hw with rfl | ⟨j', rfl⟩ | ⟨t, w', hw', q, hq, rfl⟩
        · rw [I.hz]; exact fun h' => (N.hA i x hx).1 (Option.some.inj h').symm
        · exact (N.hA i x hx).2 j'
        · rw [hcore t w' hw' q hq]; simp
      refine Or.inr ⟨bb c j, x, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ x hj (by simp)) I.hr1 (fun h' => absurd h' (by omega))
        (fun _ _ _ => N.bobCopy hj hx)⟩
      have := Kc_play_same (c := c) (c0 := c0) p (bb c j) (x := x) (Or.inr ⟨a c i, by simp, hx⟩)
      omega
  · obtain ⟨ff, hff⟩ := Option.ne_none_iff_exists'.mp hbc
    by_cases hAb : ∃ i, p (a c i) = none
    · obtain ⟨i, hi⟩ := hAb
      have hW : ∀ w, (Gr k h).Adj (a c i) w → IsW c w := by
        intro w hw
        rcases adj_a.mp hw with rfl | ⟨t, w', hw', q, hq, rfl⟩
        · simp
        · exact ⟨rfl, hq⟩
      have hl : Legal (Gr k h) p (a c i) c0 :=
        ⟨hi, fun w hw => isW_ne_hub I.proper I.hz (hW w hw)⟩
      refine Or.inr ⟨a c i, c0, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ c0 hi (by simp)) I.hr1 (fun h' => play_ne_none (I.hr2 h'))
        (fun _ _ h' => absurd h' (play_ne_none hbc))⟩
      have := Kc_play_same (c := c) (c0 := c0) p (a c i) (x := c0) (Or.inl rfl); omega
    · obtain ⟨j, hj⟩ : ∃ j, p (bb c j) = none := by
        obtain ⟨v, hv, hvn⟩ := hbl
        cases v with
        | u c' i => simp only [isCtrl_u] at hv; subst hv; exact absurd hvn (hUf i)
        | a c' i => simp only [isCtrl_a] at hv; subst hv; exact absurd ⟨i, hvn⟩ hAb
        | bb c' j => simp only [isCtrl_bb] at hv; subst hv; exact ⟨j, hvn⟩
        | b c' => simp only [isCtrl_b] at hv; subst hv; exact absurd hvn hbc
        | _ => exact absurd hv id
      have hl : Legal (Gr k h) p (bb c j) ff := legal_color_b I.proper hff (by simp) (by simp) hj
      refine Or.inr ⟨bb c j, ff, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ ff hj (by simp)) I.hr1 (fun h' => play_ne_none (I.hr2 h'))
        (fun _ _ h' => absurd h' (play_ne_none hbc))⟩
      have := Kc_play_same (c := c) (c0 := c0) p (bb c j) (x := ff) (Or.inr ⟨b c, by simp, hff⟩)
      omega

/-- **Section 3.1.** From the control-phase invariant Bob wins the game restricted to the copy. -/
theorem ctrl_win (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) :
    ∀ N (p : Pos (Vx k h) n) r d, blanks (Fset k h c) p = N → CtrlInv c c0 p r d →
      BobWinsIn (Gr k h) (Fset k h c) false p := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p r d hN I
  by_cases hall : ∀ v, IsCtrl c v → p v ≠ none
  · have hCc := Cc_le (by omega : 3 ≤ k) c p
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (hall (b c) (by simp))
    have hf0 : f ≠ c0 := fun h' =>
      isW_ne_hub I.proper I.hz (c := c) (x := b c) (by simp) (h' ▸ hf)
    have hK1 := Kc_pos hf hf0
    have hphi := I.phi
    have hd := I.hd
    have hKO : Kc c c0 p ≤ k - 1 ∧ Oc c p ≤ 2 * k - 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp I.hr with h0 | h1
      · subst h0; omega
      · rcases I.hr1 h1 with h2 | h2 <;> subst h1 <;> omega
    exact ctrl_end_win hk hnk hnh I.proper I.hz I.par hall (uok_of I.hU1 I.hU2) hKO.1 hKO.2
  · have hbl : ∃ v, IsCtrl c v ∧ p v = none := by
      by_contra h'
      exact hall (fun v hv hn => h' ⟨v, hv, hn⟩)
    rcases I.bob hbl with hB | ⟨v, x, r', hv, hl, A⟩
    · exact BobWinsIn.blocked hB
    · refine BobWinsIn.bob v x (isCtrl_inF hv) hl (BobWinsIn.alice ?_ ?_)
      · intro hc; apply A.par; rw [blanks_eq_zero.mpr hc]; exact ⟨0, rfl⟩
      · intro w hw y hl'
        obtain ⟨d', I'⟩ := A.alice hw hl'
        refine ih _ ?_ _ _ _ rfl I'
        rw [← hN]
        exact lt_trans (blanks_play_lt hw hl'.1) (blanks_play_lt (isCtrl_inF hv) hl.1)

/-- **Section 3.1, start.** With the hub colored `c0` and the copy blank, Bob (to move) wins
the game restricted to the copy. -/
theorem ctrl_start (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) (hp : Proper (Gr k h) p)
    (hz : p z = some c0) (hall : ∀ v ∈ Fset k h c, p v = none) :
    BobWinsIn (Gr k h) (Fset k h c) false p := by
  classical
  have hu : ∀ i, p (u c i) = none := fun i => hall _ (by simp)
  have ha : ∀ i, p (a c i) = none := fun i => hall _ (by simp)
  have hb' : ∀ j, p (bb c j) = none := fun j => hall _ (by simp)
  have e0 : n0U c c0 p = 0 := by simp [n0U, hu]
  have e1 : n1U c c0 p = 0 := by simp [n1U, hu]
  have eA : nA c p = 0 := by simp [nA, ha]
  have eB : nB c p = 0 := by simp [nB, hb']
  have eP : cpB c p = 0 := by simp [cpB, hb']
  have eC : Cc c p = 0 := cnt_eq_zero_of (fun v hv => hall v (isCtrl_inF hv))
  have eO : Oc c p = 0 := cnt_eq_zero_of (fun v hv => hall v hv.1)
  have eK : Kc c c0 p = 0 := by
    unfold Kc; rw [card_eq_zero]
    ext x
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    rintro - ⟨w, hw, hwx⟩; rw [hall w (isCtrl_inF hw)] at hwx; cases hwx
  have hND : NoDev c c0 p 0 := by
    refine ⟨fun i x hx => ?_, fun j x hx => ?_, by omega, by omega⟩
    · rw [ha i] at hx; cases hx
    · rw [hb' j] at hx; cases hx
  exact ctrl_win hk hnk hnh _ p 0 0 rfl
    ⟨hp, hz, by rw [blanks_of_all_blank hall]; exact even_Fset c, by omega, by omega, by omega,
      by omega, by omega, fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
      fun _ _ _ => hND⟩

end ZhuColoringGame

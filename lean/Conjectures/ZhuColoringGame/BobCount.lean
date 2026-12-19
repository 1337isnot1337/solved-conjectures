import Conjectures.ZhuColoringGame.BobDesc

/-!
# Counting on the controls (Section 3.1)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

open Classical in
/-- Number of colored vertices satisfying `P`. -/
noncomputable def cnt (P : Vx k h → Prop) (p : Pos (Vx k h) n) : ℕ :=
  (univ.filter (fun v => P v ∧ p v ≠ none)).card

open Classical in
lemma cnt_play (P : Vx k h → Prop) {p : Pos (Vx k h) n} {v : Vx k h} (hv : p v = none)
    (x : Fin n) : cnt P (play p v x) = cnt P p + (if P v then 1 else 0) := by
  classical
  unfold cnt
  by_cases hP : P v
  · simp only [hP, ↓reduceIte]
    have : univ.filter (fun w => P w ∧ play p v x w ≠ none) =
        insert v (univ.filter (fun w => P w ∧ p w ≠ none)) := by
      ext w; by_cases hw : w = v
      · subst hw; simp [hP]
      · simp [play_ne _ hw, hw]
    rw [this, card_insert_of_notMem (by simp [hv])]
  · simp only [hP, ↓reduceIte, add_zero]
    congr 1; ext w; by_cases hw : w = v
    · subst hw; simp [hP]
    · simp [play_ne _ hw]

/-- Colored controls. -/
noncomputable abbrev Cc (c : Fin 3) (p : Pos (Vx k h) n) : ℕ := cnt (IsCtrl c) p

/-- Colored non-control vertices of the copy. -/
noncomputable abbrev Oc (c : Fin 3) (p : Pos (Vx k h) n) : ℕ :=
  cnt (fun v => v ∈ Fset k h c ∧ ¬ IsCtrl c v) p

/-- A color used on a control. -/
def CtrlColor (c : Fin 3) (p : Pos (Vx k h) n) (x : Fin n) : Prop :=
  ∃ v, IsCtrl c v ∧ p v = some x

open Classical in
/-- Number of nonzero colors used on the controls. -/
noncomputable def Kc (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) : ℕ :=
  (univ.filter (fun x : Fin n => x ≠ c0 ∧ CtrlColor c p x)).card

lemma ctrlColor_play {c : Fin 3} {p : Pos (Vx k h) n} {v : Vx k h} {x y : Fin n}
    (hy : CtrlColor c (play p v x) y) : y = x ∨ CtrlColor c p y := by
  obtain ⟨w, hw, hwy⟩ := hy
  rcases play_some_cases hwy with ⟨-, rfl⟩ | h'
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, h'⟩

lemma Kc_play_le {c : Fin 3} {c0 : Fin n} (p : Pos (Vx k h) n) (v : Vx k h) (x : Fin n) :
    Kc c c0 (play p v x) ≤ Kc c c0 p + 1 := by
  classical
  unfold Kc
  refine (card_le_card (fun y hy => ?_)).trans (card_insert_le x _)
  simp only [mem_filter, mem_univ, true_and] at hy
  rcases ctrlColor_play hy.2 with rfl | h'
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (by simp [hy.1, h'])

lemma Kc_play_same {c : Fin 3} {c0 : Fin n} (p : Pos (Vx k h) n) (v : Vx k h) {x : Fin n}
    (hx : x = c0 ∨ CtrlColor c p x) : Kc c c0 (play p v x) ≤ Kc c c0 p := by
  classical
  unfold Kc
  refine card_le_card (fun y hy => ?_)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rcases ctrlColor_play hy.2 with rfl | h'
  · rcases hx with h2 | h2
    · exact absurd h2 hy.1
    · exact ⟨hy.1, h2⟩
  · exact ⟨hy.1, h'⟩

lemma Kc_play_nonctrl {c : Fin 3} {c0 : Fin n} (p : Pos (Vx k h) n) {v : Vx k h}
    (hv : ¬ IsCtrl c v) (x : Fin n) : Kc c c0 (play p v x) ≤ Kc c c0 p := by
  classical
  unfold Kc
  refine card_le_card (fun y hy => ?_)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨w, hw, hwy⟩ := hy.2
  have : w ≠ v := by rintro rfl; exact hv hw
  exact ⟨hy.1, w, hw, by rwa [play_ne _ this] at hwy⟩

/-- There are `2k - 2` controls. -/
lemma Cc_le (hk : 3 ≤ k) (c : Fin 3) (p : Pos (Vx k h) n) : Cc c p ≤ 2 * k - 2 := by
  classical
  unfold Cc cnt
  have hsub : univ.filter (fun v => IsCtrl c v ∧ p v ≠ none) ⊆
      ((univ.image (u c : Fin 3 → Vx k h) ∪ univ.image (a c : Fin (k - 3) → Vx k h)) ∪
        univ.image (bb c : Fin (k - 3) → Vx k h)) ∪ {(b c : Vx k h)} := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    cases v <;> simp_all [IsCtrl]
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := (card_union_le (univ.image (u c : Fin 3 → Vx k h) ∪
    univ.image (a c : Fin (k - 3) → Vx k h)) (univ.image (bb c : Fin (k - 3) → Vx k h)))
  have h2 := card_union_le (univ.image (u c : Fin 3 → Vx k h))
    (univ.image (a c : Fin (k - 3) → Vx k h))
  have h3 := card_image_le (s := (univ : Finset (Fin 3))) (f := (u c : Fin 3 → Vx k h))
  have h4 := card_image_le (s := (univ : Finset (Fin (k - 3)))) (f := (a c : Fin (k - 3) → Vx k h))
  have h5 := card_image_le (s := (univ : Finset (Fin (k - 3)))) (f := (bb c : Fin (k - 3) → Vx k h))
  simp only [card_univ, Fintype.card_fin, card_singleton] at h3 h4 h5 ⊢
  omega

end ZhuColoringGame

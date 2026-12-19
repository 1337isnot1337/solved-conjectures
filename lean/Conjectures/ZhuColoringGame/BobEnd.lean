import Conjectures.ZhuColoringGame.BobCount

/-!
# End of the control phase: choosing the tree, the kept colors and the schedule
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

/-- At most one vertex of `U` has a color other than `c0`, and then some vertex has `c0`. -/
def UOk (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) : Prop :=
  (∀ i j, p (u c i) ≠ none → p (u c i) ≠ some c0 → p (u c j) ≠ none → p (u c j) ≠ some c0 →
    i = j) ∧
  ((∃ i, p (u c i) ≠ none ∧ p (u c i) ≠ some c0) → ∃ j, p (u c j) = some c0)

lemma getD_cases (l : List (Fin n)) (i : ℕ) (d : Fin n) : l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases hi : i < l.length
  · left; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · right; rw [List.getD_eq_default _ _ (by omega)]

lemma treeOf_inj {c : Fin 3} {t t' : Fin (2 * k)} {v : Vx k h} (h1 : InSub c t [] v)
    (h2 : InSub c t' [] v) : t = t' := by
  rcases h1 with ⟨ρ, hρ, -, rfl⟩ | ⟨w, hw, q, -, rfl⟩ <;>
    rcases h2 with ⟨ρ', hρ', -, he⟩ | ⟨w', hw', q', -, he⟩ <;> simp_all

/-- **End of Section 3.1.** With all controls colored, few colors on them and few touched
vertices, Bob wins the game restricted to the copy. -/
theorem ctrl_end_win (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) {c : Fin 3} {c0 : Fin n}
    {p : Pos (Vx k h) n} (hp : Proper (Gr k h) p) (hz : p z = some c0)
    (hpar : Even (blanks (Fset k h c) p)) (hctrl : ∀ v, IsCtrl c v → p v ≠ none)
    (hU : UOk c c0 p) (hK : Kc c c0 p ≤ k - 1) (hO : Oc c p ≤ 2 * k - 2) :
    BobWinsIn (Gr k h) (Fset k h c) false p := by
  classical
  -- the unused color `vv`
  obtain ⟨vv, hv0, hvc⟩ : ∃ vv, vv ≠ c0 ∧ ¬ CtrlColor c p vv := by
    by_contra hall
    push Not at hall
    have : (univ.erase c0) ⊆ univ.filter (fun x : Fin n => x ≠ c0 ∧ CtrlColor c p x) := by
      intro x hx
      have hx0 := ne_of_mem_erase hx
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hx0, hall x hx0⟩
    have h1 := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
    unfold Kc at hK
    omega
  have hvv : ∀ v, IsCtrl c v → p v ≠ some vv := fun v hv h' => hvc ⟨v, hv, h'⟩
  -- an untouched tree
  obtain ⟨t, ht⟩ : ∃ t : Fin (2 * k), ∀ v, InSub c t [] v → p v = none := by
    by_contra hall
    push Not at hall
    choose f hf1 hf2 using hall
    have hinj : Function.Injective f := fun t1 t2 he =>
      treeOf_inj (hf1 t1) (he ▸ hf1 t2)
    have hsub : univ.image f ⊆ univ.filter (fun v => (v ∈ Fset k h c ∧ ¬ IsCtrl c v) ∧
        p v ≠ none) := by
      intro v hv
      obtain ⟨t, -, rfl⟩ := mem_image.mp hv
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, hf2 t⟩
      rcases hf1 t with ⟨ρ, hρ, -, he⟩ | ⟨w, hw, q, -, he⟩ <;> rw [he] <;> simp
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h1
    unfold Oc cnt at hO
    simp only at hO
    omega
  -- the color of `b`
  obtain ⟨ff, hff⟩ : ∃ ff, p (b c) = some ff := opt_ne_none (hctrl _ (by simp))
  have hf0 : ff ≠ c0 := fun h' => isW_ne_hub (c := c) hp hz (by simp) (h' ▸ hff)
  have hfv : ff ≠ vv := fun h' => hvv _ (by simp) (h' ▸ hff)
  -- the color `pp`
  obtain ⟨pp, hp0, hpv, hpf, hUpp, hBpp⟩ : ∃ pp, c0 ≠ pp ∧ pp ≠ vv ∧ ff ≠ pp ∧
      (∀ i, p (u c i) = some c0 ∨ p (u c i) = some pp) ∧ ∀ j, p (bb c j) ≠ some pp := by
    by_cases hx : ∃ i, p (u c i) ≠ none ∧ p (u c i) ≠ some c0
    · obtain ⟨i, hi1, hi2⟩ := hx
      obtain ⟨x, hx⟩ := opt_ne_none hi1
      refine ⟨x, fun h' => hi2 (h' ▸ hx), fun h' => hvv _ (by simp) (h' ▸ hx),
        fun h' => hp _ _ _ (adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hff (h' ▸ hx), fun j => ?_,
        fun j h' => hp _ _ _ (adj_bb.mpr (Or.inr (Or.inl ⟨i, rfl⟩))) h' hx⟩
      by_cases hj : p (u c j) = some c0
      · exact Or.inl hj
      · right
        have := hU.1 i j hi1 hi2 (hctrl _ (by simp)) hj
        subst this; exact hx
    · push Not at hx
      set S : Finset (Fin n) := insert c0 (insert vv (insert ff
        (univ.image (fun j : Fin (k - 3) => (p (bb c j)).getD c0)))) with hS
      have hcard : S.card < n := by
        have := card_image_le (s := (univ : Finset (Fin (k - 3))))
          (f := fun j : Fin (k - 3) => (p (bb c j)).getD c0)
        simp only [card_univ, Fintype.card_fin] at this
        have h2 : S.card ≤ 3 + (k - 3) := by
          rw [hS]
          refine (card_insert_le _ _).trans ?_
          refine (Nat.succ_le_succ (card_insert_le _ _)).trans ?_
          refine (Nat.succ_le_succ (Nat.succ_le_succ (card_insert_le _ _))).trans ?_
          omega
        omega
      obtain ⟨pp, hpp⟩ := exists_not_mem_of_card_lt hcard
      simp only [hS, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hpp
      obtain ⟨h1, h2, h3, h4⟩ := hpp
      refine ⟨pp, Ne.symm h1, h2, Ne.symm h3, fun i => Or.inl (hx i (hctrl _ (by simp))), ?_⟩
      intro j h'
      exact h4 j (by rw [h']; rfl)
  -- the schedule
  set D : Finset (Fin n) := univ.filter (fun x => x ≠ c0 ∧ x ≠ pp ∧ x ≠ vv ∧ x ≠ ff ∧
    ¬ ∃ j, p (bb c j) = some x) with hD
  have hDcard : D.card ≤ h := by
    have hsub : D ⊆ (((univ.erase c0).erase pp).erase vv).erase ff := by
      intro x hx
      simp only [hD, mem_filter, mem_univ, true_and] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1]
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp [hf0, hpf, Ne.symm hpf, hfv]),
      card_erase_of_mem (by simp [Ne.symm hpv, hv0]),
      card_erase_of_mem (by simp [Ne.symm hp0]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at this
    omega
  set sched : ℕ → Fin n := fun i => D.toList.getD i ff with hsch
  have D0 : DescInv c t c0 pp vv ff sched [] p := by
    refine ⟨hp, hz, hpar, by simp, hctrl, hUpp, hff, hvv, hBpp, hp0, hv0.symm, hpv, hfv, hpf,
      hf0, ?_, ?_, ?_, ?_⟩
    · intro i
      rcases getD_cases D.toList i ff with h' | h'
      · right
        have := (mem_toList.mp h')
        simp only [hD, mem_filter, mem_univ, true_and] at this
        exact ⟨this.1, this.2.1, this.2.2.1⟩
      · left; exact h'
    · intro x h0 hp' hv'
      by_cases hB : ∃ j, p (bb c j) = some x
      · exact Or.inl hB
      by_cases hxf : x = ff
      · exact Or.inr (Or.inl hxf)
      right; right
      have hxD : x ∈ D.toList := mem_toList.mpr (by push Not at hB; simp [hD, h0, hp', hv', hxf, hB])
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxD
      refine ⟨i, ?_, ?_⟩
      · rw [length_toList] at hi; omega
      · simp only [hsch]; rw [List.getD_eq_getElem _ _ hi, hix]
    · intro ρ hρ _ hlen; simp at hlen
    · exact ht
  exact desc_win _ [] p rfl D0

end ZhuColoringGame

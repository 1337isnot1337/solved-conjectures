import Conjectures.ZhuColoringGame.BobEnd

/-!
# The no-deviation bookkeeping of Section 3.1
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

section
variable (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n)

open Classical in
noncomputable def n0U : ℕ := (univ.filter (fun i : Fin 3 => p (u c i) = some c0)).card
open Classical in
noncomputable def n1U : ℕ :=
  (univ.filter (fun i : Fin 3 => p (u c i) ≠ none ∧ p (u c i) ≠ some c0)).card
open Classical in
noncomputable def nA : ℕ := (univ.filter (fun i : Fin (k - 3) => p (a c i) ≠ none)).card
open Classical in
noncomputable def nB : ℕ := (univ.filter (fun j : Fin (k - 3) => p (bb c j) ≠ none)).card
open Classical in
/-- Colored vertices of `B` whose color is on `A` (Bob's copies). -/
noncomputable def cpB : ℕ :=
  (univ.filter (fun j : Fin (k - 3) => ∃ x, p (bb c j) = some x ∧ ∃ i, p (a c i) = some x)).card

/-- The structure while Alice has not deviated (`e = 0` before Bob's turns). -/
structure NoDev (e : ℕ) : Prop where
  hA : ∀ i x, p (a c i) = some x → x ≠ c0 ∧ ∀ j, p (u c j) ≠ some x
  hB : ∀ j x, p (bb c j) = some x → x ≠ c0 ∧ ∀ j', p (u c j') ≠ some x
  heq : n0U c c0 p + cpB c p = n1U c c0 p + nA c p + (nB c p - cpB c p) + e
  hcp : cpB c p ≤ nB c p

end

variable {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n}

open Classical in
lemma icnt_play {m : ℕ} (f : Fin m → Vx k h) (hf : Function.Injective f)
    (R : Option (Fin n) → Prop) (hR : ¬ R none) {v : Vx k h} (hv : p v = none) (x : Fin n) :
    (univ.filter (fun i => R (play p v x (f i)))).card =
      (univ.filter (fun i => R (p (f i)))).card + (if (∃ i, f i = v) ∧ R (some x) then 1 else 0) := by
  by_cases hc : (∃ i, f i = v) ∧ R (some x)
  · simp only [hc, and_self, ↓reduceIte]
    obtain ⟨⟨i0, rfl⟩, hRx⟩ := hc
    have : univ.filter (fun i => R (play p (f i0) x (f i))) =
        insert i0 (univ.filter (fun i => R (p (f i)))) := by
      ext i; by_cases hi : i = i0
      · subst hi; simp [hRx]
      · simp [play_ne _ (fun h' => hi (hf h')), hi]
    rw [this, card_insert_of_notMem (by simp [hv, hR])]
  · simp only [hc, ↓reduceIte, add_zero]
    congr 1; ext i
    by_cases hi : f i = v
    · subst hi; simp only [mem_filter, mem_univ, true_and, play_self, hv]
      push Not at hc
      exact ⟨fun h' => absurd h' (hc ⟨i, rfl⟩), fun h' => absurd h' hR⟩
    · simp [play_ne _ hi]

lemma u_inj : Function.Injective (u c : Fin 3 → Vx k h) := fun i j h' => by simpa using h'
lemma a_inj : Function.Injective (a c : Fin (k - 3) → Vx k h) := fun i j h' => by simpa using h'
lemma bb_inj : Function.Injective (bb c : Fin (k - 3) → Vx k h) := fun i j h' => by simpa using h'

lemma n0U_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    n0U c c0 (play p v x) = n0U c c0 p + (if (∃ i, u c i = v) ∧ x = c0 then 1 else 0) := by
  classical
  unfold n0U
  have := icnt_play (u c) u_inj (fun o => o = some c0) (by simp) hv x
  simp only [Option.some.injEq] at this
  convert this using 2 <;> (try congr 1) <;> ext <;> simp

lemma n1U_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    n1U c c0 (play p v x) = n1U c c0 p + (if (∃ i, u c i = v) ∧ x ≠ c0 then 1 else 0) := by
  classical
  unfold n1U
  have := icnt_play (u c) u_inj (fun o => o ≠ none ∧ o ≠ some c0) (by simp) hv x
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and] at this
  convert this using 2 <;> (try congr 1) <;> ext <;> simp

lemma nA_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    nA c (play p v x) = nA c p + (if ∃ i, a c i = v then 1 else 0) := by
  classical
  unfold nA
  have := icnt_play (a c) a_inj (fun o => o ≠ none) (by simp) hv x
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true] at this
  convert this using 2 <;> (try congr 1) <;> ext <;> simp

lemma nB_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    nB c (play p v x) = nB c p + (if ∃ j, bb c j = v then 1 else 0) := by
  classical
  unfold nB
  have := icnt_play (bb c) bb_inj (fun o => o ≠ none) (by simp) hv x
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true] at this
  convert this using 2 <;> (try congr 1) <;> ext <;> simp

/-- A move off `A ∪ B`, or on `A`/`B` with a color new to `A ∪ B`, does not change `cpB` except by
the new copy. -/
lemma cpB_play_off {v : Vx k h} (hv : p v = none) (hA : ∀ i, v ≠ a c i) (hB : ∀ j, v ≠ bb c j)
    (x : Fin n) : cpB c (play p v x) = cpB c p := by
  classical
  unfold cpB
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [play_ne _ (fun h' => hB j h'.symm)]
  refine exists_congr (fun y => and_congr_right (fun _ => exists_congr (fun i => ?_)))
  rw [play_ne _ (fun h' => hA i h'.symm)]

lemma cpB_play_A_fresh {v : Vx k h} (hv : p v = none) {i0 : Fin (k - 3)} (hvi : v = a c i0)
    {x : Fin n} (hx : ∀ j, p (bb c j) ≠ some x) : cpB c (play p v x) = cpB c p := by
  classical
  subst hvi
  unfold cpB
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [play_ne _ (by simp)]
  constructor
  · rintro ⟨y, hy, i, hi⟩
    refine ⟨y, hy, i, ?_⟩
    by_cases hii : i = i0
    · subst hii; rw [play_self] at hi; cases hi; exact absurd hy (hx j)
    · rwa [play_ne _ (by simp [hii])] at hi
  · rintro ⟨y, hy, i, hi⟩
    refine ⟨y, hy, i, ?_⟩
    have : i ≠ i0 := by rintro rfl; rw [hv] at hi; cases hi
    rwa [play_ne _ (by simp [this])]

lemma cpB_play_B {v : Vx k h} (hv : p v = none) {j0 : Fin (k - 3)} (hvj : v = bb c j0) (x : Fin n) :
    cpB c (play p v x) = cpB c p + (if ∃ i, p (a c i) = some x then 1 else 0) := by
  classical
  subst hvj
  unfold cpB
  have hAeq : ∀ i, play p (bb c j0) x (a c i) = p (a c i) := fun i => play_ne _ (by simp)
  simp only [hAeq]
  by_cases hc : ∃ i, p (a c i) = some x
  · simp only [hc, ↓reduceIte]
    have : univ.filter (fun j => ∃ y, play p (bb c j0) x (bb c j) = some y ∧
        ∃ i, p (a c i) = some y) =
        insert j0 (univ.filter (fun j => ∃ y, p (bb c j) = some y ∧ ∃ i, p (a c i) = some y)) := by
      ext j; by_cases hj : j = j0
      · subst hj; simp [hc]
      · simp [play_ne _ (by simp [hj] : bb c j ≠ (bb c j0 : Vx k h)), hj]
    rw [this, card_insert_of_notMem (by simp [hv])]
  · simp only [hc, ↓reduceIte, add_zero]
    congr 1; ext j; by_cases hj : j = j0
    · subst hj; simp only [mem_filter, mem_univ, true_and, play_self, hv]
      constructor
      · rintro ⟨y, hy, hy'⟩; cases hy; exact absurd hy' hc
      · rintro ⟨y, hy, -⟩; cases hy
    · simp [play_ne _ (by simp [hj] : bb c j ≠ (bb c j0 : Vx k h))]


lemma NoDev.bobU {e : ℕ} (N : NoDev c c0 p e) {i : Fin 3} (hv : p (u c i) = none) :
    NoDev c c0 (play p (u c i) c0) (e + 1) := by
  have hAe : ∀ i', play p (u c i) c0 (a c i') = p (a c i') := fun i' => play_ne _ (by simp)
  have hBe : ∀ j, play p (u c i) c0 (bb c j) = p (bb c j) := fun j => play_ne _ (by simp)
  have hUe : ∀ j y, play p (u c i) c0 (u c j) = some y → y = c0 ∨ p (u c j) = some y := by
    intro j y h'; rcases play_some_cases h' with ⟨-, rfl⟩ | h2
    · exact Or.inl rfl
    · exact Or.inr h2
  refine ⟨fun i' y hy => ?_, fun j y hy => ?_, ?_, ?_⟩
  · rw [hAe] at hy
    obtain ⟨h1, h2⟩ := N.hA i' y hy
    refine ⟨h1, fun j h3 => ?_⟩
    rcases hUe j y h3 with h4 | h4
    · exact h1 h4
    · exact h2 j h4
  · rw [hBe] at hy
    obtain ⟨h1, h2⟩ := N.hB j y hy
    refine ⟨h1, fun j' h3 => ?_⟩
    rcases hUe j' y h3 with h4 | h4
    · exact h1 h4
    · exact h2 j' h4
  · rw [n0U_play hv, n1U_play hv, nA_play hv, nB_play hv,
      cpB_play_off hv (by simp) (by simp)]
    simp only [exists_apply_eq_apply, true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
      add_zero]
    have h1 : ¬ ∃ i', a c i' = (u c i : Vx k h) := by simp
    have h2 : ¬ ∃ j, bb c j = (u c i : Vx k h) := by simp
    simp only [h1, h2, ↓reduceIte, add_zero]
    have := N.heq; omega
  · rw [nB_play hv, cpB_play_off hv (by simp) (by simp)]
    have h2 : ¬ ∃ j, bb c j = (u c i : Vx k h) := by simp
    simp only [h2, ↓reduceIte, add_zero]; exact N.hcp

lemma NoDev.bobCopy {e : ℕ} (N : NoDev c c0 p e) {j0 : Fin (k - 3)} (hv : p (bb c j0) = none)
    {i0 : Fin (k - 3)} {x : Fin n} (hx : p (a c i0) = some x) :
    NoDev c c0 (play p (bb c j0) x) (e + 1) := by
  have hAe : ∀ i', play p (bb c j0) x (a c i') = p (a c i') := fun i' => play_ne _ (by simp)
  have hUe : ∀ j, play p (bb c j0) x (u c j) = p (u c j) := fun j => play_ne _ (by simp)
  refine ⟨fun i' y hy => ?_, fun j y hy => ?_, ?_, ?_⟩
  · rw [hAe] at hy; simp only [hUe]; exact N.hA i' y hy
  · simp only [hUe]
    rcases play_some_cases hy with ⟨-, rfl⟩ | h2
    · exact N.hA i0 y hx
    · exact N.hB j y h2
  · rw [n0U_play hv, n1U_play hv, nA_play hv, nB_play hv, cpB_play_B hv rfl]
    have h1 : ¬ ∃ i', u c i' = (bb c j0 : Vx k h) := by simp
    have h2 : ¬ ∃ i', a c i' = (bb c j0 : Vx k h) := by simp
    have h3 : ∃ i, p (a c i) = some x := ⟨i0, hx⟩
    simp only [h1, h2, h3, false_and, exists_apply_eq_apply, ↓reduceIte, add_zero]
    have := N.heq; have := N.hcp; omega
  · rw [nB_play hv, cpB_play_B hv rfl]
    have h3 : ∃ i, p (a c i) = some x := ⟨i0, hx⟩
    simp only [h3, exists_apply_eq_apply, ↓reduceIte]
    have := N.hcp; omega

lemma NoDev.alice {e : ℕ} (N : NoDev c c0 p (e + 1)) {w : Vx k h} (hw : IsCtrl c w)
    (hwb : w ≠ b c) (hn : p w = none) {y : Fin n} (hy0 : y ≠ c0) (hyc : ¬ CtrlColor c p y) :
    NoDev c c0 (play p w y) e := by
  have notc : ∀ v, IsCtrl c v → p v ≠ some y := fun v hv h' => hyc ⟨v, hv, h'⟩
  have back : ∀ v z, play p w y v = some z → p v = some z ∨ (v = w ∧ z = y) := by
    intro v z h'; rcases play_some_cases h' with h2 | h2
    · exact Or.inr h2
    · exact Or.inl h2
  refine ⟨fun i z hz => ?_, fun j z hz => ?_, ?_, ?_⟩
  · rcases back _ _ hz with h1 | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := N.hA i z h1
      refine ⟨h2, fun j h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨-, rfl⟩
      · exact h3 j h5
      · exact notc _ (by simp) h1
    · refine ⟨hy0, fun j h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨h6, -⟩
      · exact notc _ (by simp) h5
      · simp at h6
  · rcases back _ _ hz with h1 | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := N.hB j z h1
      refine ⟨h2, fun j' h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨-, rfl⟩
      · exact h3 j' h5
      · exact notc _ (by simp) h1
    · refine ⟨hy0, fun j' h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨h6, -⟩
      · exact notc _ (by simp) h5
      · simp at h6
  all_goals
    have hcases : (∃ i, w = u c i) ∨ (∃ i, w = a c i) ∨ (∃ j, w = bb c j) := by
      cases w <;> simp_all [IsCtrl]
    have heq := N.heq
    have hcp := N.hcp
    rcases hcases with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · try rw [n0U_play hn, n1U_play hn, nA_play hn]
      rw [nB_play hn, cpB_play_off hn (by simp) (by simp)]
      have h1 : ¬ ∃ i', a c i' = (u c i : Vx k h) := by simp
      have h2 : ¬ ∃ j, bb c j = (u c i : Vx k h) := by simp
      simp only [h1, h2, hy0, exists_apply_eq_apply, true_and, and_false, ne_eq, not_false_eq_true,
        ↓reduceIte, add_zero]
      omega
    · try rw [n0U_play hn, n1U_play hn, nA_play hn]
      rw [nB_play hn,
        cpB_play_A_fresh hn rfl (fun j => notc _ (by simp))]
      have h1 : ¬ ∃ i', u c i' = (a c i : Vx k h) := by simp
      have h2 : ¬ ∃ j, bb c j = (a c i : Vx k h) := by simp
      simp only [h1, h2, false_and, exists_apply_eq_apply, ↓reduceIte, add_zero]
      omega
    · try rw [n0U_play hn, n1U_play hn, nA_play hn]
      rw [nB_play hn, cpB_play_B hn rfl]
      have h1 : ¬ ∃ i', u c i' = (bb c j : Vx k h) := by simp
      have h2 : ¬ ∃ i', a c i' = (bb c j : Vx k h) := by simp
      have h3 : ¬ ∃ i, p (a c i) = some y := fun ⟨i, hi⟩ => notc _ (by simp) hi
      simp only [h1, h2, h3, false_and, exists_apply_eq_apply, ↓reduceIte, add_zero]
      omega

end ZhuColoringGame

import Conjectures.ZhuColoringGame.BobCtrl

/-!
# Section 5, Bob's half: with `ℓ` colors, `k < ℓ ≤ h + 4`, Bob wins on `G`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

lemma blanks_drop_z {R : Set (Vx k h)} {p : Pos (Vx k h) n} (hz : p z ≠ none) :
    blanks R p = blanks (R \ {z}) p := by
  unfold blanks; congr 1; ext v
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rintro rfl; exact hz h2⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

/-- Bob, to move, wins the whole game once the hub is colored, a copy of `F` is blank and the
exterior blanks are even in number. -/
theorem bob_from (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) {c : Fin 3} {c0 : Fin n}
    {p : Pos (Vx k h) n} (hp : Proper (Gr k h) p) (hz : p z = some c0)
    (hall : ∀ v ∈ Fset k h c, p v = none)
    (hev : Even (blanks ((Set.univ \ Fset k h c) \ {z}) p)) :
    BobWinsIn (Gr k h) Set.univ false p := by
  have hE : NoBlankEdge (Gr k h) (Fset k h c) (Set.univ \ Fset k h c) p := by
    intro x hx _ y hy hyn hxy
    rcases nbr_of_inF hx hxy with h' | rfl
    · exact hy.2 h'
    · rw [hz] at hyn; cases hyn
  refine (bobWinsIn_pair (Set.subset_univ _) p hE).1 (ctrl_start hk hnk hnh hp hz hall) ?_
  rwa [blanks_drop_z (by rw [hz]; simp)]

/-- Two vertices leave some copy of `F` untouched. -/
lemma exists_free_copy (v w : Vx k h) : ∃ c : Fin 3, v ∉ Fset k h c ∧ w ∉ Fset k h c := by
  by_contra hcon
  have H : ∀ c : Fin 3, v ∈ Fset k h c ∨ w ∈ Fset k h c := by
    intro c; by_contra h'; exact hcon ⟨c, fun h1 => h' (Or.inl h1), fun h2 => h' (Or.inr h2)⟩
  rcases H 0 with h0 | h0 <;> rcases H 1 with h1 | h1 <;> rcases H 2 with h2 | h2 <;>
    first
    | exact absurd (inF_unique h0 h1) (by decide)
    | exact absurd (inF_unique h0 h2) (by decide)
    | exact absurd (inF_unique h1 h2) (by decide)

/-- **Bob wins with `n` colors for `k < n ≤ h + 4`** (Sections 3, 4 and 5). -/
theorem bobWins_Gr (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) : BobWins (Gr k h) n := by
  classical
  have hE0 : ∀ c : Fin 3,
      Even (blanks ((Set.univ \ Fset k h c) \ {z}) (fun _ : Vx k h => (none : Option (Fin n)))) :=
    fun c => by rw [blanks_of_all_blank (fun _ _ => rfl)]; exact even_compl_Fset c
  have hzE : ∀ c : Fin 3, (z : Vx k h) ∉ (Set.univ \ Fset k h c) \ {z} :=
    fun c h' => h'.2 rfl
  unfold BobWins
  refine BobWinsIn.alice (fun hc => hc (u 0 0) trivial rfl) (fun v _ a hl => ?_)
  by_cases hvz : v = z
  · -- Alice opened at the hub
    subst hvz
    refine bob_from hk hnk hnh (c := 0) (c0 := a) (proper_empty.play hl) (play_self _ _ _) ?_ ?_
    · intro w hw; rw [play_ne _ (by rintro rfl; exact not_mem_Fset_z hw)]
    · rw [blanks_play_not_mem (hzE 0)]; exact hE0 0
  · -- Bob colors the hub
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x ≠ a := by
      obtain ⟨x, hx⟩ := exists_not_mem_of_card_lt (s := {a}) (by simp; omega)
      exact ⟨x, by simpa using hx⟩
    have hlz : Legal (Gr k h) (play (fun _ => none) v a) z x := by
      refine ⟨by rw [play_ne _ (Ne.symm hvz)], fun w hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [play_self]; exact fun h' => hx (Option.some.inj h').symm
      · rw [play_ne _ hwv]; simp
    refine BobWinsIn.bob z x trivial hlz (BobWinsIn.alice (fun hc => ?_) (fun w _ y hl' => ?_))
    · obtain ⟨c, hc1, -⟩ := exists_free_copy v v
      have h1 : (u c 0 : Vx k h) ≠ z := by simp
      have h2 : (u c 0 : Vx k h) ≠ v := by rintro rfl; exact hc1 (by simp)
      exact hc (u c 0) trivial (by rw [play_ne _ h1, play_ne _ h2])
    · obtain ⟨c, hcv, hcw⟩ := exists_free_copy v w
      have hwz : w ≠ z := by rintro rfl; have := hl'.1; rw [play_self] at this; cases this
      have hp2 := ((proper_empty.play hl).play hlz).play hl'
      refine bob_from hk hnk hnh (c := c) (c0 := x) hp2 ?_ ?_ ?_
      · rw [play_ne _ (Ne.symm hwz), play_self]
      · intro t ht
        have h1 : t ≠ w := by rintro rfl; exact hcw ht
        have h2 : t ≠ z := by rintro rfl; exact not_mem_Fset_z ht
        have h3 : t ≠ v := by rintro rfl; exact hcv ht
        rw [play_ne _ h1, play_ne _ h2, play_ne _ h3]
      · have hvE : v ∈ (Set.univ \ Fset k h c) \ {z} := ⟨⟨trivial, hcv⟩, hvz⟩
        have hwE : w ∈ (Set.univ \ Fset k h c) \ {z} := ⟨⟨trivial, hcw⟩, hwz⟩
        have e1 := Even.blanks_play (a := a) hvE rfl (hE0 c)
        have e2 : ¬ Even (blanks ((Set.univ \ Fset k h c) \ {z})
            (play (play (fun _ => none) v a) z x)) := by
          rw [blanks_play_not_mem (hzE c)]; exact e1
        exact Odd.blanks_play hwE hl'.1 e2

end ZhuColoringGame

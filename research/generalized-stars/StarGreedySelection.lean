import StarGreedyCover
import StarGreedyUnion

/-!
# Two choices of safe sets

A small free set gives nested members. For a larger free set the
preselected rows cover enough of X that the number of extra rows
pays for every point of X omitted by the selected union.
-/

namespace Stars.Extras
open Finset

variable {r a b : ℕ} {I X : Finset (Fin r)} {F : Fin r → Finset (Fin r)}
    {Good : Finset (Fin r) → Prop}

/-- Without extra rows the ordinary Frankl–Katona theorem suffices.
Fix one index at a time until the shift is one. -/
theorem zero_extra (I X : Finset (Fin r)) (F : Fin r → Finset (Fin r)) {d : ℕ}
    (hd : 1 ≤ d) (many : I.card+d ≤ X.card) : ExtraRows I X F 0 d := by
  induction d generalizing I X with
  | zero => omega
  | succ d ih =>
    by_cases zero : d = 0
    · subst d
      obtain ⟨Z, sub, size⟩ := exists_subset_card_eq many
      obtain ⟨P, inside, ne, count⟩ := frankl_katona I Z size F
      exact ⟨P, inside.trans sub, ne, count, ∅, empty_subset _, rfl, by simp⟩
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < X.card by omega)
    by_contra fail
    apply restrict_row fail hi
    have := card_le_card (show I \ F i ⊆ I from sdiff_subset)
    exact ih _ _ (by omega) (by rw [card_erase_of_mem hi]; omega)

/-- The positive-q form of the first intersection input is sufficient. -/
theorem greedy_rows_of_positive
    (positive : ∀ (I X : Finset (Fin r)) (F : Fin r → Finset (Fin r)) (q d : ℕ),
      1 ≤ q → 2*q+1 ≤ d → I.card+d+q ≤ X.card → ExtraRows I X F q d) :
    GreedyRows r := by
  intro I X F q d shift many
  by_cases zero : q = 0
  · subst q
    exact zero_extra I X F (by omega) (by omega)
  exact positive I X F q d (by omega) shift many

/-- The nested indices are used precisely when the free set has at most a points. -/
theorem nested_members (nested : GreedyNested r) (rank : 2*b < r) (ab : a < b)
    (small : I.card ≤ a) (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (cover : ∀ x ∈ Iᶜ, x ∈ F x ∧ F x ⊆ insert x I ∧ Good (F x)) :
    ∃ U V : Finset (Fin r), U ⊆ V ∧ U.card = r-b ∧ V.card = r-a ∧ Good U ∧ Good V := by
  have many : I.card+(r-b-I.card)+(b-a) ≤ Iᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨P, out, _, count, Q, out', sub, count'⟩ :=
    nested I Iᶜ F (b-a) (r-b-I.card) (by omega) (by omega) many
  obtain ⟨good, size, _⟩ := covered_union empty join cover out
  obtain ⟨good', size', _⟩ := covered_union empty join cover out'
  exact ⟨_, _, biUnion_subset_biUnion_of_subset_left F sub, by omega, by omega, good, good'⟩

/-- The extensions must be outside the free set. Their number is
at least the number of cheap positions outside the selected union. -/
theorem covering_member (rows : GreedyRows r) (rank : 2*b < r)
    (sub : X ⊆ I) (few : I.card+X.card ≤ b) (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (cover : ∀ x ∈ Iᶜ, x ∈ F x ∧ F x ⊆ insert x I ∧ Good (F x)) :
    ∃ U : Finset (Fin r), U.card = r-b ∧ Good U ∧
      ∃ Y ⊆ Uᶜ, Disjoint I Y ∧ (X ∩ Uᶜ).card ≤ Y.card ∧ ∀ y ∈ Y, Good (insert y U) := by
  obtain ⟨P, out, count, Y, inside, enough, disj⟩ := cover_rows rows rank sub few F
  obtain ⟨good, size, lift⟩ := covered_union empty join cover out
  obtain ⟨away, sep, grow⟩ := lift Y inside disj
  have eq : X ∩ (P.biUnion F)ᶜ = X \ P.biUnion F := by ext; simp
  exact ⟨_, by omega, good, Y, away, sep, by rwa [eq], grow⟩

end Stars.Extras

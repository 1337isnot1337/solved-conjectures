import Conjectures.GrekosGrowthCarry

/-! A sum on each side can spoil at most 4(h−2) positions in total.
An intact position precludes the congruence at every higher period. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Block
variable {P : Set ℕ} {h m n R X M L i j a b V : ℕ} {B : Finset ℕ}

private theorem intact {k : ℕ} (x y : Fin k → ℕ)
    (hx : ∀ j, (bad X M B L (x j)).card ≤ 2)
    (hy : ∀ j, (bad X M B L (y j)).card ≤ 2) (hl : 4*k < L) :
    ∃ i < L, (∀ j, digit X M i (x j) ∈ B) ∧ ∀ j, digit X M i (y j) ∈ B := by
  let faults (z : Fin k → ℕ) := univ.biUnion fun j => bad X M B L (z j)
  have size (z : Fin k → ℕ) (hz : ∀ j, (bad X M B L (z j)).card ≤ 2) :
      (faults z).card ≤ k*2 := by
    exact (card_biUnion_le_card_mul _ _ 2 (fun j _ => hz j)).trans (by simp)
  have hlt : (faults x ∪ faults y).card < (range L).card := by
    rw [card_range]
    exact (card_union_le _ _).trans_lt
      ((Nat.add_le_add (size x hx) (size y hy)).trans_lt (by omega))
  have sub : ¬range L ⊆ faults x ∪ faults y := fun h => hlt.not_ge (card_le_card h)
  obtain ⟨i,hi,hf⟩ := not_subset.mp sub
  have ok (z : Fin k → ℕ) (hne : i ∉ faults z) (j) : digit X M i (z j) ∈ B := by
    by_contra badj
    exact hne (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hi,badj⟩⟩)
  exact ⟨i,mem_range.mp hi,ok x (fun e => hf (mem_union_left _ e)),
    ok y (fun e => hf (mem_union_right _ e))⟩

theorem separation (s : Alphabet h M B) (hi : R < X) (hl : 4*(h-2) < L)
    (hb : ∀ j < L, digit X M j b = 4*h) :
    Separated {x | x ≤ R ∨ x ∈ ordinary P X M B L} h (place X M L) b := by
  have e (z : ℕ) (hz : z ≤ R ∨ z ∈ ordinary P X M B L) : (bad X M B L z).card ≤ 2 := by
    rcases hz with le|mem
    · simp [bad_small s (le.trans_lt hi)]
    exact mem.2
  intro x y hx hy eq
  obtain ⟨j,hj,ha,hb'⟩ := intact x y (fun k => e _ (hx k)) (fun k => e _ (hy k)) hl
  exact forbidden_digit s (hb j hj) x y ha hb' (eq.of_dvd (place_dvd hj))

theorem strict_mark (hh : 3 ≤ h) (e : Separated {x | x ≤ R ∨ x ∈ P} h m b) : b ∉ P := by
  intro hb
  let i : Fin (h-2) := ⟨0,by omega⟩
  refine e (fun j => if j = i then b else 0) (fun _ => 0) ?_ (fun _ => Or.inl (Nat.zero_le _)) ?_
  · intro j
    by_cases hj : j = i
    · rw [ite_eq_left hj]
      exact Or.inr hb
    rw [ite_eq_right hj]
    exact Or.inl (Nat.zero_le _)
  simp [Nat.ModEq]

end Block
end
end GrekosOrderGrowth

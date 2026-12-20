import Conjectures.UlamOddAlignFamily

namespace Ulam.Odd.Align
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K : ℕ} {C t z N : ℝ} {Q A : System (Fin n)}

theorem row_codegree (a : Source d C t Q) (s : Scale d K n C t z N) {y : Fin n}
    (sub : A ⊆ link Q y) (w : Finset (Fin n)) (k : w.card ≤ d) :
    (codegree A w:ℝ) ≤ N^2*t^(d-w.card) := by
  by_cases m : y ∈ w
  · have e : A.filter (fun b => w ⊆ b) = ∅ := eq_empty_iff_forall_notMem.mpr fun b h =>
      (mem_link.mp (sub (mem_filter.mp h).1)).1 ((mem_filter.mp h).2 m)
    have := s.tpos
    rw [codegree,e,card_empty,Nat.cast_zero]
    positivity
  have step : codegree A w ≤ codegree Q (insert y w) := by
    apply card_le_card_of_injOn (fun e => insert y e)
    · intro b h
      obtain ⟨u,v⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_link.mp (sub u)).2,insert_subset_insert _ v⟩
    intro b hb c hc eq
    have one := (mem_link.mp (sub (mem_filter.mp hb).1)).1
    have two := (mem_link.mp (sub (mem_filter.mp hc).1)).1
    exact (erase_insert one).symm.trans
      ((congrArg (fun e : Finset (Fin n) => e.erase y) eq).trans (erase_insert two))
  have h := a.cap (insert y w) (by rw [card_insert_of_notMem m]; omega)
    (by rw [card_insert_of_notMem m]; omega)
  rw [card_insert_of_notMem m,Nat.add_sub_add_right] at h
  have t₀ := s.tpos
  have n₀ := s.pos
  refine (Nat.cast_le.mpr step).trans (h.trans ?_)
  rw [sq,mul_assoc]
  exact mul_le_mul s.cap (s.hcap _ (by omega)) (by positivity) n₀.le

theorem row_choices (s : Scale d K n C t z N) (Q : System (Fin n)) (y : Fin n) :
    ∃ A ⊆ link Q y, (A.card:ℝ) ≤ t^d ∧ min (degree Q y:ℝ) (t^d) ≤ 2*A.card := by
  let u := min (degree Q y) ⌊t^d⌋₊
  obtain ⟨A,m,e⟩ := exists_subset_card_eq
    (show u ≤ (link Q y).card by rw [← degree_link]; exact min_le_left _ _)
  refine ⟨A,m,?_,?_⟩
  · rw [e]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (pow_nonneg s.tpos.le _))
  rw [e]
  unfold u
  rw [Nat.cast_min]
  rcases le_total (degree Q y:ℝ) (⌊t^d⌋₊:ℝ) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (degree Q y)])
  rw [min_eq_right h]
  have g : 1 ≤ ⌊t^d⌋₊ := Nat.le_floor (by simpa using one_le_pow₀ s.tge (n:=d))
  have p : (1:ℝ) ≤ (⌊t^d⌋₊:ℝ) := by exact_mod_cast g
  exact (min_le_right _ _).trans (by linarith only [p,Nat.lt_floor_add_one (t^d)])

end
end Ulam.Odd.Align

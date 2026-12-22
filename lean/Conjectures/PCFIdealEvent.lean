import Conjectures.PCFIdealSymmetry

/-! Adjoin vertices to an avoidance event. Only the groups of the
vertices already tested need to be disjoint from those added next. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}

def avoids (F : Ω → V → Option D) (x : V) (S : Finset V) (ω : Ω) : Prop :=
  ∀ i ∈ S, F ω i ≠ F ω x

theorem System.Law.collide (h : M.Law F) (cap : Q ≤ (M.colors y).card)
    (distinct : x ∉ M.group y) {S : Finset V} (outside : ∀ i ∈ S, i ∉ M.group y) :
    (Q:ℝ) * prob (fun ω => avoids F x S ω ∧ F ω y = F ω x) ≤ prob (avoids F x S) := by
  rw [← h.partition x _, ← h.partition x (avoids F x S),mul_sum]
  refine sum_le_sum fun c _ => ?_
  let E : Ω → Prop := fun ω => avoids F x S ω ∧ F ω x = some c
  have e : (fun ω => (avoids F x S ω ∧ F ω y = F ω x) ∧ F ω x = some c) =
      (fun ω => E ω ∧ F ω y = some c) := by
    funext ω
    unfold E
    by_cases hc : F ω x = some c <;> simp [hc]
  rw [e]
  apply h.color_le cap
  intro ω ω' eq
  unfold E avoids
  rw [eq x distinct]
  refine and_congr_left fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun hi => by rw [eq i (outside i hi)]

theorem System.Law.miss (h : M.Law F) (pos : 0 < Q) {S T : Finset V}
    (cap : ∀ y ∈ T, Q ≤ (M.colors y).card)
    (distinct : ∀ y ∈ T, x ∉ M.group y)
    (outside : ∀ y ∈ T, ∀ i ∈ S, i ∉ M.group y) :
    (1-(T.card:ℝ)/Q) * prob (avoids F x S) ≤ prob (avoids F x (S ∪ T)) := by
  let E (y : V) (ω : Ω) := avoids F x S ω ∧ F ω y = F ω x
  let B (ω : Ω) := ∃ y ∈ T, E y ω
  have bad : (Q:ℝ) * prob B ≤ T.card * prob (avoids F x S) := by
    refine le_trans (mul_le_mul_of_nonneg_left (prob_exists T E) (Nat.cast_nonneg Q)) ?_
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => h.collide (cap y hy) (distinct y hy) (outside y hy)
  have low : prob (avoids F x S) ≤ prob (avoids F x (S ∪ T)) + prob B := by
    refine le_trans (prob_mono ?_) (prob_or _ _)
    intro ω hw
    by_cases b : B ω
    · exact Or.inr b
    refine Or.inl fun i hi eq => ?_
    rcases mem_union.mp hi with a|a
    · exact hw i a eq
    exact b ⟨i,a,hw,eq⟩
  have qp : 0 < (Q:ℝ) := by exact_mod_cast pos
  apply le_of_mul_le_mul_right _ qp
  rw [show (1-(T.card:ℝ)/Q) * prob (avoids F x S) * Q =
    (Q-(T.card:ℝ))*prob (avoids F x S) by field_simp]
  linarith only [bad,mul_le_mul_of_nonneg_right low qp.le]

omit [DecidableEq V] [DecidableEq D] in
theorem prob_avoids_empty [Nonempty Ω] (F : Ω → V → Option D) (x : V) :
    prob (avoids F x ∅) = 1 := by
  simp [prob,avoids,avg_const]

end
end PCF

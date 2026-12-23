import StrongTarget

/-! Compare the inductive solvability predicate with ordinary legal moves.
Also check the least-mass interpretation of the two threshold definitions. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {C D : V → ℕ}

/-- Change exactly two coordinates along an edge, subtracting two and adding one. -/
def Move (G : SimpleGraph V) (A B : V → ℕ) :=
  ∃ u v, G.Adj u v ∧ 2 ≤ A u ∧ B u = A u - 2 ∧ B v = A v + 1 ∧
    ∀ z, z ≠ u → z ≠ v → B z = A z

def Reaches (G : SimpleGraph V) (C D : V → ℕ) :=
  ∃ A, Relation.ReflTransGen (Move G) C A ∧ ∀ v, D v ≤ A v

theorem solves_iff : Solves G C D ↔ Reaches G C D := by
  constructor
  · intro s
    induction s with
    | @done A B le => exact ⟨A, .refl, le⟩
    | @step A B u v e _ ih =>
      obtain ⟨Z, path, le⟩ := ih
      refine ⟨Z, path.head ?_, le⟩
      refine ⟨u, v, e, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [unitAt, e.ne]
      · simp [unitAt, e.ne']
      intro i a b
      simp [unitAt, a, b]
  rintro ⟨Z, path, le⟩
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .done le
  | @head A B step _ ih =>
    obtain ⟨u, v, e, pay, left, right, same⟩ := step
    let R := fun i => A i - twice (unitAt u) i
    have a : A = R + twice (unitAt u) := by
      ext i
      by_cases h : i = u
      · subst i; simp [R]; omega
      simp [R, unitAt, h]
    have b : B = R + unitAt v := by
      ext i
      by_cases h : i = u
      · subst i; simp [R, unitAt, e.ne, left]
      by_cases k : i = v
      · subst i; simp [R, unitAt, e.ne', right]
      simp [R, unitAt, h, k, same i h k]
    rw [a]
    exact .step e (b ▸ ih)

variable [Fintype V]

/-- In the stated class the infimum is attained, even for zero demand. -/
theorem target_iff (c : Common G) (D : V → ℕ) (m : ℕ) :
    target G D ≤ m ↔ ∀ C, m ≤ mass C → Reaches G C D := by
  constructor
  · intro a C b
    exact solves_iff.mp (target_spec (upper c D) C (a.trans b))
  intro h
  exact target_le (fun C b => solves_iff.mpr (h C b))

theorem single_iff (c : Common G) (t m : ℕ) :
    single G t ≤ m ↔ ∀ r C, m ≤ mass C → Reaches G C (stack r t) := by
  unfold single
  rw [Finset.sup_le_iff]
  simp only [mem_univ, forall_const, target_iff c]

/-- Direct statement about actual plays. -/
theorem strong_moves (c : Common G) (ht : 0 < mass D)
    (large : single G (mass D) + 1 ≤ mass C + supp D) :
    ∃ A, Relation.ReflTransGen (Move G) C A ∧ ∀ v, D v ≤ A v := by
  have a := strong_target c ht
  exact (target_iff c D (mass C)).mp (by omega) C le_rfl

end
end StrongTarget

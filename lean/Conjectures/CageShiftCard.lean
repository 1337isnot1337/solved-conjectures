import Conjectures.CageShiftBound

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

def around (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : ℕ → Finset V
  | 0 => B
  | k+1 => around G B k ∪ (around G B k).biUnion (fun v => G.neighborFinset v)

theorem inner (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (k : ℕ) :
    B ⊆ around G B k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => rw [around]; exact fun _ h => mem_union.mpr (Or.inl (ih h))

theorem out_step {B : Finset V} {k : ℕ} (out : x ∉ around G B (k+1)) (e : G.Adj y x) :
    y ∉ around G B k := by
  intro h
  rw [around] at out
  exact out (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨y,h,(G.mem_neighborFinset _ _).mpr e⟩)))

theorem around_bound (reg : G.IsRegularOfDegree d) (B : Finset V) (k : ℕ) :
    (around G B k).card ≤ (d+1)^k * B.card := by
  induction k with
  | zero => simp [around]
  | succ k ih =>
    rw [around]
    have near : ((around G B k).biUnion (fun v => G.neighborFinset v)).card ≤ (around G B k).card * d := by
      refine card_biUnion_le.trans ?_
      simp only [card_neighborFinset_eq_degree,reg _,sum_const,smul_eq_mul,le_refl]
    calc
      _ ≤ (around G B k).card + ((around G B k).biUnion (fun v => G.neighborFinset v)).card :=
        card_union_le _ _
      _ ≤ (around G B k).card + (around G B k).card * d := Nat.add_le_add_left near _
      _ = (d+1) * (around G B k).card := by ring
      _ ≤ _ := by rw [pow_succ',mul_assoc]; exact Nat.mul_le_mul_left _ ih

def excluded (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (D : Matrix V V ℝ) (j : ℕ) :=
  around G (bad G r D j) j

theorem excluded_bound (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ) (integ : ∀ x y, ∃ n : ℤ, D x y = n)
    {M : ℝ} (rows : ∀ x, ∑ y, |D x y| ≤ M) (k : ℕ) (le : j+1+2*k ≤ r) :
    (↑(d-1:ℕ) : ℝ)^k * (excluded G r D j).card ≤
      ((d:ℝ)+1)^j * (2 * d * Fintype.card V * M) := by
  have c : ((excluded G r D j).card:ℝ) ≤ ((d:ℝ)+1)^j * (bad G r D j).card := by
    unfold excluded
    exact_mod_cast around_bound reg (bad G r D j) j
  apply (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (↑(d-1:ℕ) : ℝ)^k)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bad_rows hg reg comm integ rows k le) (by positivity)
end
end MooreGap.Cage.Shift

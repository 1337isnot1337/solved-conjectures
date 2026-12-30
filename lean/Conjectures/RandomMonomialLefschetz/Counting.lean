import Conjectures.RandomMonomialLefschetz.Algebra
import Conjectures.RandomMonomialLefschetz.Prob
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite sets of monomials and the two random models

The probabilities `prob₁` and `prob₂` are written with the finite sums of `Prob`.
-/

namespace RandomMonomialLefschetz

open Finset ProbabilityTheory

variable {n : ℕ}

/-- The monomials whose exponent of `x_i` lies in `s i` for all `i`. -/
noncomputable def box (s : Fin n → Finset ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset s).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_box {s : Fin n → Finset ℕ} {u : Fin n →₀ ℕ} : u ∈ box s ↔ ∀ i, u i ∈ s i := by
  simp only [box, mem_map, Fintype.mem_piFinset, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · intro h
    exact ⟨u, h, Finsupp.equivFunOnFinite.symm_apply_apply u⟩

theorem card_box (s : Fin n → Finset ℕ) : #(box s) = ∏ i, #(s i) := by
  rw [box, card_map, Fintype.card_piFinset]

theorem finite_degree_le (n D : ℕ) : {u : Fin n →₀ ℕ | u.degree ≤ D}.Finite :=
  (box fun _ : Fin n => range (D + 1)).finite_toSet.subset fun u hu =>
    mem_coe.mpr (mem_box.mpr fun i => mem_range.mpr
      (Nat.lt_succ_of_le ((Finsupp.le_degree i u).trans hu)))

theorem finite_lowMonomials (n D : ℕ) : (lowMonomials n D).Finite :=
  (finite_degree_le n D).subset fun _ hu => hu.2

theorem finite_monomialsOfDegree (n D : ℕ) : (monomialsOfDegree n D).Finite :=
  (finite_degree_le n D).subset fun _ hu => le_of_eq hu

/-- The non-constant monomials of degree at most `D`, as a finite set. -/
noncomputable def low (n D : ℕ) : Finset (Fin n →₀ ℕ) := (finite_lowMonomials n D).toFinset

/-- The monomials of degree `D`, as a finite set. -/
noncomputable def mons (n D : ℕ) : Finset (Fin n →₀ ℕ) := (finite_monomialsOfDegree n D).toFinset

theorem mem_low {D : ℕ} {u : Fin n →₀ ℕ} : u ∈ low n D ↔ u ≠ 0 ∧ u.degree ≤ D := by
  rw [low, Set.Finite.mem_toFinset]; rfl

theorem mem_mons {D : ℕ} {u : Fin n →₀ ℕ} : u ∈ mons n D ↔ u.degree = D := by
  rw [mons, Set.Finite.mem_toFinset]; rfl

theorem prob₁_eq (n D : ℕ) (p : unitInterval) (E : Set (Fin n →₀ ℕ) → Prop) :
    prob₁ n D p E = Pr (low n D) p fun B => E B := by
  rw [prob₁, ← Set.Finite.coe_toFinset (finite_lowMonomials n D), setBernoulli_real_eq]
  rfl

theorem prob₁_nonneg (n D : ℕ) (p : unitInterval) (E : Set (Fin n →₀ ℕ) → Prop) :
    0 ≤ prob₁ n D p E := MeasureTheory.measureReal_nonneg

theorem prob₁_le_one (n D : ℕ) (p : unitInterval) (E : Set (Fin n →₀ ℕ) → Prop) :
    prob₁ n D p E ≤ 1 := by
  rw [prob₁_eq]; exact Pr_le_one p.2.1 p.2.2

theorem prob₂_eq (n D : ℕ) (p : unitInterval) (E : Set (Fin n →₀ ℕ) → Prop) :
    prob₂ n D p E = Pr (mons n D) p (fun B => B.Nonempty ∧ E B) /
      Pr (mons n D) p (fun B => B.Nonempty) := by
  have hm : MeasurableSet {B : Set (Fin n →₀ ℕ) | B.Nonempty} := by
    have : {B : Set (Fin n →₀ ℕ) | B.Nonempty} = {∅}ᶜ := by
      ext B; simp [Set.nonempty_iff_ne_empty]
    rw [this]
    exact (MeasurableSet.singleton _).compl
  rw [prob₂, MeasureTheory.measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def, ← Set.Finite.coe_toFinset (finite_monomialsOfDegree n D),
    setBernoulli_real_eq, setBernoulli_real_eq, inv_mul_eq_div]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, coe_nonempty]
  rfl

theorem degree_le_card_mul {u : Fin n →₀ ℕ} {m : ℕ} (h : ∀ i, u i ≤ m) : u.degree ≤ n * m := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, u i ≤ ∑ _i : Fin n, m := sum_le_sum fun i _ => h i
    _ = n * m := by simp

theorem card_low_le (n D : ℕ) : #(low n D) ≤ (D + 1) ^ n := by
  calc #(low n D) ≤ #(box fun _ : Fin n => range (D + 1)) := card_le_card fun u hu =>
        mem_box.mpr fun i => mem_range.mpr
          (Nat.lt_succ_of_le ((Finsupp.le_degree i u).trans (mem_low.mp hu).2))
    _ = _ := by rw [card_box]; simp

/-- The number of monomials of degree `d` in `n + 1` variables. -/
theorem card_mons (n d : ℕ) : #(mons (n + 1) d) = (d + n).choose n := by
  classical
  have : mons (n + 1) d = (univ : Finset (Fin (n + 1))).finsuppAntidiag d := by
    ext u
    rw [mem_mons, mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    simp
  rw [this, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
    show n + 1 + d - 1 = d + n by omega, Nat.choose_symm_add]

end RandomMonomialLefschetz

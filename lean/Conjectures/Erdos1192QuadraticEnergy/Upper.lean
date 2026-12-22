import Conjectures.Erdos1192QuadraticEnergy.Construction
import Mathlib.Tactic

/-!
# Theorem (A), part 2: graphs meeting the energy bound
-/

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial

section Polys

variable {F : Type*} [Field F] {s d b h : ℕ}

/-- The quadratic coordinate `∑_{a,b} A(a,b) X_a X_b` as a polynomial. -/
noncomputable def qPoly (A : Fin d × Fin d → F) : MvPolynomial (Fin d) F :=
  ∑ q, C (A q) * (X q.1 * X q.2)

/-- The coordinate `∑_μ c(μ) X^μ` (degree at most `s`) as a polynomial. -/
noncomputable def fPoly (c : Mon s d → F) : MvPolynomial (Fin d) F :=
  ∑ μ, C (c μ) * ∏ t, X (μ.2 t)

lemma eval_qPoly (A : Fin d × Fin d → F) (x : Fin d → F) : eval x (qPoly A) = qEval A x := by
  simp [qPoly, qEval, map_sum]

lemma eval_fPoly (c : Mon s d → F) (x : Fin d → F) : eval x (fPoly c) = fEval c x := by
  simp [fPoly, fEval, map_sum, map_prod]

lemma totalDegree_qPoly (A : Fin d × Fin d → F) : (qPoly A).totalDegree ≤ 2 := by
  refine totalDegree_finsetSum_le fun q _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, totalDegree_X]

lemma totalDegree_fPoly (c : Mon s d → F) : (fPoly c).totalDegree ≤ s := by
  refine totalDegree_finsetSum_le fun μ _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

end Polys

section P1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

lemma card_P1_le (n : ℕ) :
    #(univ.filter fun xy : (Fin (n + 1) → Fin d → F) × (Fin (n + 1) → Fin d → F) =>
        mSum xy.1 = mSum xy.2) ≤
      Fintype.card F ^ ((n + 1) * d) * Fintype.card F ^ (n * d) := by
  have hc : Fintype.card F ^ ((n + 1) * d) * Fintype.card F ^ (n * d) =
      #(univ : Finset ((Fin (n + 1) → Fin d → F) × (Fin n → Fin d → F))) := by
    simp [Fintype.card_prod, ← pow_mul, mul_comm]
  rw [hc]
  refine card_le_card_of_injOn (fun xy => (xy.1, fun i => xy.2 i.succ))
    (fun _ _ => mem_univ _) ?_
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy hxy'
  simp only [Prod.mk.injEq] at heq ⊢
  obtain ⟨rfl, hy⟩ := heq
  refine ⟨rfl, ?_⟩
  funext i a
  refine Fin.cases ?_ (fun j => congrFun (congrFun hy j) a) i
  have e1 := congrFun hxy a
  have e2 := congrFun hxy' a
  simp only [mSum, Fin.sum_univ_succ] at e1 e2
  have : ∑ i : Fin n, y i.succ a = ∑ i : Fin n, y' i.succ a :=
    sum_congr rfl fun i _ => congrFun (congrFun hy i) a
  rw [this] at e1
  linear_combination e2 - e1

end P1

section UpperNat

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- The natural-number form of the upper bound: for `r = n + 1` there are coefficient choices
with `E_r(B) q^(b+h) ≤ q^((2r-1)d) + (d+1)4^d q^(b + rd + δ) + r^r q^(b + h + rd)`. -/
theorem exists_graph_nat {n : ℕ} (hk : ∀ k, 1 ≤ k → k ≤ n + 1 → (k : F) ≠ 0)
    (h2 : (2 : F) ≠ 0) (b h : ℕ) :
    ∃ (A : Fin b → Fin d × Fin d → F) (c : Fin h → Mon (n + 1) d → F),
      energy (n + 1) (univ.image (graphMap A c)) * Fintype.card F ^ (b + h) ≤
        Fintype.card F ^ ((n + 1) * d) * Fintype.card F ^ (n * d) +
        Fintype.card F ^ b * ((d + 1) * 4 ^ d *
          Fintype.card F ^ ((n + 1) * d + delta (n + 1) d)) +
        Fintype.card F ^ (b + h) * (Fintype.card F ^ ((n + 1) * d) * (n + 1) ^ (n + 1)) := by
  obtain ⟨A, c, hAc⟩ := exists_good_graph (F := F) (r := n + 1) (d := d) (b := b) (h := h) (n + 1)
  refine ⟨A, c, hAc.trans ?_⟩
  have hr : ((n + 1 : ℕ) : F) ≠ 0 := hk (n + 1) (by omega) le_rfl
  have e1 := card_P1_le (F := F) (d := d) n
  have e2 := card_V2_le (F := F) (d := d) hr h2
  have e3 := card_momentsAgree_le (F := F) (r := n + 1) (d := d) hk
  refine Nat.add_le_add (Nat.add_le_add e1 (Nat.mul_le_mul_left _ ?_))
    (Nat.mul_le_mul_left _ ?_)
  · convert e2
  · convert e3

end UpperNat

end Erdos1192QuadraticEnergy

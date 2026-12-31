import HookCells
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin

/-!
# A determinant for the corner recurrence with a boundary row

Use Stanley's major-index formula in its Vandermonde form. The row
parameter p records the row of the next larger entry. Advancing p
changes one row of the determinant. At the other end a triangular
column operation gives the factor q^n. Work over ℤ[X] throughout.
-/

noncomputable section
namespace HookAudit.Formula
open Finset Polynomial Sporadic Rows Cells

variable {r : ℕ}

/-- A row with parameter d and its change when we pass it. -/
private def powers (d : ℕ) : Fin r → R := fun j => (q^d)^j.val

private def moved (d : ℕ) : Fin r → R :=
  powers d + (-z d) • powers (d-1)

def track (x : Fin r → ℕ) (p : ℕ) : Matrix (Fin r) (Fin r) R :=
  .of fun i => if i.val < p then moved (x i) else powers (x i)

theorem at_zero (x : Fin r → ℕ) :
    track x 0 = Matrix.vandermonde (fun i => q^(x i)) := by
  apply Matrix.ext
  intro i j
  simp [track, powers]

private theorem entry (d k : ℕ) :
    q^k * ((q^d)^k + -z d * (q^(d-1))^k) =
    q^d * ((q^d)^k + -z k * (q^d)^(k-1)) := by
  cases d with
  | zero => simp [z]
  | succ d =>
    cases k with
    | zero => simp [z]
    | succ k =>
      simp only [Nat.add_sub_cancel,z,pow_succ, mul_pow]
      ring

-- Add a multiple of each preceding column, from right to left.
private def mix (x : Fin r → ℕ) (k : ℕ) : Matrix (Fin r) (Fin r) R :=
  .of fun i j => if k ≤ j.val
    then (q^(x i))^j.val + -z j.val * (q^(x i))^(j.val-1)
    else (q^(x i))^j.val

private theorem same_det (x : Fin r → ℕ) {k : ℕ} (hk : k < r) :
    (mix x k).det = (mix x (k+1)).det := by
  by_cases zero : k = 0
  · have eq : mix x k = mix x (k+1) := by
      apply Matrix.ext
      intro i j
      by_cases a : j.val = 0
      · simp [mix,zero,a,z]
      · simp [mix,zero,Nat.one_le_iff_ne_zero.mpr a]
    rw [eq]
  let a : Fin r := ⟨k,hk⟩
  let b : Fin r := ⟨k-1,by omega⟩
  have ne : a ≠ b := by
    intro e
    have h := congrArg Fin.val e
    change k = k-1 at h
    omega
  let M := mix x (k+1)
  have eq : mix x k = M.updateCol a (fun i => M i a + (-z k) • M i b) := by
    apply Matrix.ext
    intro i j
    by_cases yes : j = a
    · subst j
      rw [Matrix.updateCol_self]
      simp [mix,M,a,b,smul_eq_mul,show ¬k < k-1 by omega]
    · rw [Matrix.updateCol_ne yes]
      have d : j.val ≠ k := fun h => yes (Fin.ext h)
      by_cases le : k ≤ j.val
      · simp [mix, M, le, show k < j.val by omega]
      · simp [mix, M, le, show ¬k < j.val by omega]
  rw [eq, Matrix.det_updateCol_add_smul_self M ne]

private theorem first_mix (x : Fin r → ℕ) :
    (mix x 0).det = (track x 0).det := by
  have h (k : ℕ) (hk : k ≤ r) : (mix x 0).det = (mix x k).det := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (same_det x hk)
  have endMix : mix x r = track x 0 := by
    apply Matrix.ext
    intro i j
    simp [mix,track,powers,not_le.mpr j.isLt]
  rw [h r le_rfl,endMix]

/-- The determinant has the same two boundary values as the
generating polynomial with a specified next row. -/
theorem endpoint (x : Fin r → ℕ) (n : ℕ)
    (total : ∑ i, x i = n + ∑ i : Fin r, i.val) :
    (track x r).det = q^n * (track x 0).det := by
  have m : Matrix.of (fun i j : Fin r => q^j.val * track x r i j) =
      Matrix.of (fun i j : Fin r => q^(x i) * mix x 0 i j) := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.of_apply,track,ite_eq_left i.isLt,moved,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,powers,mix,Nat.zero_le,ite_true] using entry (x i) j.val
  have h := congrArg Matrix.det m
  rw [Matrix.det_mul_row,Matrix.det_mul_column,first_mix,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,total,pow_add] at h
  apply mul_left_cancel₀ (pow_ne_zero (∑ i : Fin r, i.val) (show q ≠ 0 from X_ne_zero))
  rw [h]
  ring

def down (x : Fin r → ℕ) (i : Fin r) : Fin r → ℕ :=
  Function.update x i (x i - 1)

theorem advance (x : Fin r → ℕ) (i : Fin r) :
    (track x (i.val+1)).det =
      (track x i.val).det + -z (x i) * (track (down x i) i.val).det := by
  let M := track x i.val
  have a : track x (i.val+1) = M.updateRow i (moved (x i)) := by
    apply Matrix.ext
    intro j k
    by_cases e : j = i
    · subst j
      rw [Matrix.updateRow_self]
      simp [track]
    rw [Matrix.updateRow_ne e]
    have hj : j.val ≠ i.val := fun h => e (Fin.ext h)
    have e : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [track,M,Matrix.of_apply,e]
  have b : M.updateRow i (powers (x i)) = M := by
    apply Matrix.ext
    intro j k
    by_cases e : j = i
    · subst j
      rw [Matrix.updateRow_self]
      simp [M,track]
    rw [Matrix.updateRow_ne e]
  have c : M.updateRow i (powers (x i-1)) = track (down x i) i.val := by
    apply Matrix.ext
    intro j k
    by_cases e : j = i
    · subst j
      rw [Matrix.updateRow_self]
      simp [track,down]
    rw [Matrix.updateRow_ne e]
    simp [M,track,down,e]
  rw [a,moved,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,b,c]

def heights (a : Shape) (i : Fin r) := width a i.val + i.rev.val

theorem size_heights (a : Shape) (len : a.length = r) :
    ∑ i : Fin r, heights a i = a.sum + ∑ i : Fin r, i.val := by
  subst r
  have eq : ∑ i : Fin a.length, i.rev.val = ∑ i : Fin a.length, i.val :=
    Equiv.sum_comp (Fin.revPerm) (fun x : Fin a.length => x.val)
  simp only [heights,sum_add_distrib,eq]
  congr 1
  rw [← Fin.sum_univ_getElem a]
  refine sum_congr rfl fun i _ => ?_
  simp [width,i.isLt]

theorem down_corner (a : Shape) (i : Fin r) (c : corner a i.val) :
    down (heights a) i = heights (remove a i.val) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [down,Function.update_self,heights,width_remove,ite_true]
    unfold corner at c
    omega
  have h : i.val ≠ j.val := fun v => e (Fin.ext v.symm)
  simp [down,e,heights,width_remove,h]

theorem down_blocked (a : Shape) (i : Fin r) (len : a.length = r)
    (ha : Antitone (width a)) (c : ¬corner a i.val) :
    -z (heights a i) * (track (down (heights a) i) i.val).det = 0 := by
  have eq : width a i.val = width a (i.val+1) := by
    have := ha (show i.val ≤ i.val+1 by omega)
    unfold corner at c
    omega
  by_cases last : i.val+1 < r
  · let j : Fin r := ⟨i.val+1,last⟩
    have ne : i ≠ j := fun h => Nat.ne_of_lt (show i.val < j.val from Nat.lt_succ_self _) (congrArg Fin.val h)
    have e : heights a i - 1 = heights a j := by
      simp only [heights,j,Fin.val_rev,eq]
      omega
    have same : track (down (heights a) i) i.val i =
        track (down (heights a) i) i.val j := by
      have le : ¬j.val < i.val := by simp [j]
      funext k
      simp only [track, Matrix.of_apply, lt_self_iff_false, ite_false, le,
        down,Function.update_self,Function.update_of_ne ne.symm,e]
    rw [Matrix.det_zero_of_row_eq ne same,mul_zero]
  have zero : width a (i.val+1) = 0 := by
    simp [width,List.getElem?_eq_none (show a.length ≤ i.val+1 by omega)]
  have e : heights a i = 0 := by
    rw [heights,eq,zero,Fin.val_rev]
    omega
  simp [e,z]

/-- Product of the factors up to the given integer. -/
def poch (n : ℕ) : R := ∏ i ∈ range n, z (i+1)
def bottom (x : Fin r → ℕ) : R := ∏ i, poch (x i)

theorem poch_step (n : ℕ) : poch (n+1) = poch n * z (n+1) :=
  prod_range_succ _ _

theorem lower (x : Fin r → ℕ) (i : Fin r) (pos : 0 < x i) :
    bottom x = bottom (down x i) * z (x i) := by
  have h : (∏ j ∈ univ.erase i, poch (x j)) =
      ∏ j ∈ univ.erase i, poch (down x i j) :=
    prod_congr rfl fun j hj => by rw [down,Function.update_of_ne (mem_erase.mp hj).1]
  unfold bottom
  rw [← prod_erase_mul _ _ (mem_univ i),h,
    ← prod_erase_mul univ (fun j => poch (down x i j)) (mem_univ i),
    mul_assoc,down,Function.update_self]
  have e := poch_step (x i-1)
  rw [Nat.sub_add_cancel pos] at e
  rw [e]

theorem z_ne {k : ℕ} (pos : 0 < k) : z k ≠ 0 := by
  intro h
  have s := congrArg (Polynomial.eval (0 : ℤ)) h
  simp [z,q,zero_pow (Nat.ne_of_gt pos)] at s

end HookAudit.Formula

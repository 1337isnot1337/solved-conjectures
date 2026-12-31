import HookDeterminant
import Mathlib.Tactic.LinearCombination

/-!
# Solve the corner recurrence

At p = 0 the determinant is an ordinary Vandermonde. Compare multiples
of the determinant and the tableau polynomial at each intermediate p.
Their difference is constant, and at the endpoints it scales by q^n.
-/

noncomputable section
namespace HookAudit.Formula
open Polynomial Finset Rows Cells Sporadic

private def active (a : Shape) :=
  ((List.range a.length).filter fun i => a[i+1]?.getD 0 < a[i]?.getD 0).toFinset

private theorem activated (a : Shape) (i : ℕ) : i ∈ active a ↔ corner a i := by
  simp only [active,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨valid h,h⟩⟩

private theorem branch (n : ℕ) (a : Shape) (p : ℕ) :
    g (n+1) a p = ∑ i ∈ active a, edge (n+1) p i * g n (remove a i) i := by
  rw [corners,children, List.map_map,active,
    List.sum_toFinset _ ((List.nodup_range).filter _)]
  rfl

open scoped Classical in
private theorem edge_step (n p : ℕ) (a : Shape) :
    g (n+1) a (p+1) = g (n+1) a p +
      if corner a p then -z (n+1) * g n (remove a p) p else 0 := by
  rw [branch,branch,← sub_eq_iff_eq_add',← sum_sub_distrib]
  have vanish (i : ℕ) (ne : i ≠ p) : edge (n+1) (p+1) i = edge (n+1) p i := by
    by_cases h : i < p
    · simp [edge,h,show i < p+1 by omega]
    · simp [edge,h,show ¬i < p+1 by omega]
  by_cases h : corner a p
  · rw [ite_eq_left h,sum_eq_single_of_mem p ((activated a p).mpr h)]
    · simp [edge,z]
      ring
    · intro i _ hi
      rw [vanish i hi,sub_self]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i hi
    have ne : i ≠ p := fun e => h ((activated a p).mp (e ▸ hi))
    rw [vanish i ne,sub_self]

private theorem edge_final (n : ℕ) (a : Shape) :
    g (n+1) a a.length = q^(n+1) * g (n+1) a 0 := by
  rw [branch,branch,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp [edge, valid ((activated a i).mp hi)]

variable {r : ℕ}

def flat (r : ℕ) (i : Fin r) := i.rev.val

-- Both sides are polynomials with no denominators.
private def residual (r : ℕ) (a : Shape) (p : ℕ) : R :=
  g a.sum a p * bottom (heights a : Fin r → ℕ) * (track (flat r) 0).det -
    poch a.sum * bottom (flat r) * (track (heights a : Fin r → ℕ) p).det

private theorem constant_zero (a : Shape) (len : a.length = r)
    (h : Antitone (width a)) (size : a.sum = 0) {p : ℕ} (hp : p ≤ r) :
    residual r a p = 0 := by
  have zero : ∀ i, width a i = 0 := by
    intro i
    have := width_le a i
    omega
  have heights_eq : (heights a : Fin r → ℕ) = flat r := by
    funext i
    rw [heights,zero,zero_add,flat]
  have same (k : ℕ) (hk : k ≤ r) :
      (track (heights a : Fin r → ℕ) k).det = (track (flat r) 0).det := by
    induction k with
    | zero => rw [heights_eq]
    | succ k ih =>
      let i : Fin r := ⟨k,hk⟩
      have nc : ¬corner a i.val := by simp [corner,zero]
      rw [advance _ i, down_blocked a i len h nc,add_zero]
      exact ih (by omega)
  unfold residual
  rw [same p hp,heights_eq,size]
  simp [g,tableaux,size,poch,maj]

private theorem difference (a : Shape) (len : a.length = r)
    (ha : Antitone (width a)) (n : ℕ) (size : a.sum = n+1) (i : Fin r)
    (prev : ∀ a : Shape, a.length = r → Antitone (width a) → a.sum = n →
      residual r a i.val = 0) :
    residual r a (i.val+1) = residual r a i.val := by
  unfold residual
  rw [advance _ i,size,edge_step]
  by_cases c : corner a i.val
  · have pos : 0 < heights a i := by
      unfold heights
      unfold corner at c
      omega
    have l : (remove a i.val).length = r := by simp [remove,len]
    have m := Nat.succ.inj ((size_remove c).trans size)
    have prev' := prev _ l (dec_remove ha c) m
    unfold residual at prev'
    rw [m,← down_corner a i c,sub_eq_zero] at prev'
    rw [ite_eq_left c,poch_step,lower (heights a) i pos]
    linear_combination (-z (n+1) * z (heights a i)) * prev'
  · rw [ite_eq_right c,down_blocked a i len ha c,add_zero,add_zero]

private theorem vanishes (n : ℕ) (a : Shape) (len : a.length = r)
    (h : Antitone (width a)) (size : a.sum = n) (p : ℕ) (hp : p ≤ r) :
    residual r a p = 0 := by
  induction n generalizing a p with
  | zero => exact constant_zero a len h size hp
  | succ n ih =>
    have constant (k : ℕ) (hk : k ≤ r) : residual r a k = residual r a 0 := by
      induction k with
      | zero => rfl
      | succ k next =>
        have step := difference a len h n size ⟨k,hk⟩
          (fun b l hb sz => ih b l hb sz k (by omega))
        exact step.trans (next (by omega))
    rw [constant p hp]
    have boundary : residual r a r = q^(n+1) * residual r a 0 := by
      unfold residual
      rw [endpoint _ _ (size_heights a len),size,← len, edge_final]
      ring
    have cancel : z (n+1) * residual r a 0 = 0 := by
      rw [z,sub_mul,one_mul,← boundary,constant r le_rfl,sub_self]
    exact (mul_eq_zero.mp cancel).resolve_left (z_ne (Nat.succ_pos _))

theorem determinant (a : Shape) (len : a.length = r) (h : Antitone (width a)) :
    g a.sum a 0 * bottom (heights a : Fin r → ℕ) * (track (flat r) 0).det =
    poch a.sum * bottom (flat r) * (track (heights a : Fin r → ℕ) 0).det :=
  sub_eq_zero.mp (vanishes _ a len h rfl 0 (Nat.zero_le r))

end HookAudit.Formula

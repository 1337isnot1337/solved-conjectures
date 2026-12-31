import HookAdvance
import HookSign

/-!
# Sharpness for every size

The two-row descent is the one proved for the even family.
The three-row witness uses the same denominator, with its
first numerator exponent one degree later.
-/

namespace HookAudit
open Cells Sporadic Formula Rows

def witness (n : ℕ) : Shape :=
  if n%2 = 0 then [n-2,2] else [n-2,1,1]

private theorem drop_odd (L : ℕ) (lo : 5 ≤ L) (odd : L%2 = 1) :
    diff 1 (shifted [L,1,1] (shift [L,1,1])) L = -1 := by
  have num : numer L [1,1] = [L,L+1] := by
    change [L+1-1,L+2-1] = _
    simp
  have den : (hooks [1,1]).Perm [1,2] := by decide +kernel
  have eq := (shorten L [1,1] (by simp; omega) (by decide) (by rw [num]; simp; omega)).1
  rw [num,factors_perm den] at eq
  let f := diff 1 (shifted [L,1,1] (shift [L,1,1]))
  change diff 2 f = diff (L+1) (diff L start) at eq
  have low (i) (lt : i < L) (parity : i%2 = 1) : f i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := congrFun eq i
      rw [diff,diff,ite_eq_right (by omega : ¬ L+1 ≤ i),diff,
        ite_eq_right (by omega : ¬ L ≤ i),start,ite_eq_right (by omega : i ≠ 0)] at h
      by_cases b : 2 ≤ i
      · rw [ite_eq_left b,ih (i-2) (by omega) (by omega) (by omega)] at h
        omega
      rw [ite_eq_right b] at h
      omega
  have val := congrFun eq L
  rw [diff,ite_eq_left (by omega : 2 ≤ L),low (L-2) (by omega) (by omega),
    diff,ite_eq_right (by omega : ¬ L+1 ≤ L),diff,ite_eq_left le_rfl,
    Nat.sub_self] at val
  simpa [start,show L ≠ 0 by omega] using val

private theorem drop_even (L : ℕ) (lo : 5 ≤ L) (even : L%2 = 0) :
    diff 1 (distribution (diagram [L,2])) (shift [L,2]+(L-1)) = -1 := by
  let t := (L-4)/2
  have e : 2*t+4 = L := by unfold t; omega
  have p : [L,2,0,0].Pairwise (· ≥ ·) := by simp; omega
  have product := product_two (2*t+3) (by omega)
  rw [show 2*t+3+1 = L by omega,show 2*t+3+3 = 2*t+6 by omega] at product
  have fin : Families.Polynomial (shifted [L,2,0,0] 2) :=
    ⟨limit [L,2,0,0],fun i hi => Sporadic.beyond [L,2,0,0] (i+2) (by omega : limit [L,2,0,0] < i+2)⟩
  have val := (Families.two t _ product fin).1
  have pad : diagram [L,2] = diagram [L,2,0,0] := by
    ext x
    change x.2 < width _ x.1 ↔ x.2 < width _ x.1
    rcases x with ⟨_ | _ | _ | _ | i,j⟩ <;> simp [width]
  have s : shift [L,2] = 2 := by
    simp [shift,Fin.sum_univ_succ,width]
  rw [pad,original p,s,diff,ite_eq_left (by omega)]
  rw [diff,ite_eq_left (by omega)] at val
  unfold shifted at val
  rwa [show 2+(L-1) = 2*t+3+2 by omega,show 2*t+3+2-1 = 2*t+3-1+2 by omega]

theorem early_witness (n : ℕ) (seven : 7 ≤ n) :
    (witness n).sum = n ∧ (witness n).Pairwise (· ≥ ·) ∧
    (∀ i ∈ witness n, 0 < i) ∧ Gaps.Unequal (witness n) ∧
    distribution (diagram (witness n)) (shift (witness n) + (cutoff n + 1)) + 1 =
      distribution (diagram (witness n)) (shift (witness n) + cutoff n) := by
  by_cases even : n%2 = 0
  · rw [witness,ite_eq_left even,cutoff,ite_eq_left even]
    refine ⟨by simp; omega,by simp; omega,by simp; omega,⟨1,by simp [width]; omega⟩,?_⟩
    have val := drop_even (n-2) (by omega) (by omega)
    rw [diff,ite_eq_left (by omega),show n-2-1 = n-4+1 by omega,
      show shift [n-2,2]+(n-4+1)-1 = shift [n-2,2]+(n-4) by omega] at val
    omega
  rw [witness,ite_eq_right even,cutoff,ite_eq_right even]
  have p : [n-2,1,1].Pairwise (· ≥ ·) := by simp; omega
  refine ⟨by simp; omega,p,by simp; omega,⟨1,by simp [width]; omega⟩,?_⟩
  have val := drop_odd (n-2) (by omega) (by omega)
  rw [diff,ite_eq_left (by omega)] at val
  unfold shifted at val
  rw [original p,add_comm (shift _),add_comm (shift _),show n-3+1 = n-2 by omega]
  rw [show n-2-1 = n-3 by omega] at val
  omega

end HookAudit

import Conjectures.OddEquationCore
import Mathlib.Data.Nat.Factorial.Basic

/-! Discrete integration on a single congruence class. -/
namespace OddEquation
open Finset AddMonoidAlgebra
noncomputable section

def denom (M : ℤ) (d : ℕ) : ℝ := d.factorial * (M:ℝ)^d

def rising (M : ℤ) (d : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range d, (x + ((i:ℝ)+1)*M)

def kernel (M : ℤ) (d : ℕ) (s : ℤ) : ℝ :=
  if M ∣ s ∧ s ≤ 0 then rising M d (-s) / denom M d else 0

variable {M : ℤ}

theorem denom_pos (hM : 0 < M) (d : ℕ) : 0 < denom M d :=
  mul_pos (by exact_mod_cast d.factorial_pos) (by positivity)

theorem shift_rising (M : ℤ) (d : ℕ) (x : ℝ) :
    rising M (d+1) (x-M) = rising M d x * x := by
  unfold rising
  rw [prod_range_succ']
  congr 1
  · exact prod_congr rfl fun i _ => by push_cast; ring
  · push_cast; ring

theorem shift_zero (hM : 0 < M) (s : ℤ) :
    kernel M 0 s - kernel M 0 (s+M) = delta s := by
  have hd : M ∣ s + M ↔ M ∣ s := dvd_add_self_right
  by_cases h : s = 0
  · subst s; simp [kernel,rising,denom,delta,hM.not_ge]
  by_cases hx : M ∣ s
  · have he : s+M ≤ 0 ↔ s ≤ 0 := by
      constructor
      · omega
      · intro hs
        have hn : 0 < -s := by omega
        have := Int.le_of_dvd hn (dvd_neg.mpr hx)
        omega
    simp only [kernel,rising,prod_range_zero,hd,he,delta,ite_eq_right h,sub_self]
  · simp [kernel,hd,hx,delta,h]

theorem shift_step (hM : 0 < M) (d : ℕ) (s : ℤ) :
    kernel M (d+1) s - kernel M (d+1) (s+M) = kernel M d s := by
  have hd : M ∣ s + M ↔ M ∣ s := dvd_add_self_right
  by_cases hx : M ∣ s ∧ s ≤ 0
  · have he : kernel M (d+1) (s+M) =
        rising M d (-s) * (-s:ℝ) / denom M (d+1) := by
      by_cases h : s = 0
      · subst s; simp [kernel,hM.not_ge]
      have hn : 0 < -s := by have := hx.2; omega
      have := Int.le_of_dvd hn (dvd_neg.mpr hx.1)
      rw [kernel, ite_eq_left ⟨hd.mpr hx.1,by omega⟩, Int.cast_add, neg_add, ← sub_eq_add_neg,
        shift_rising]
    rw [he,kernel,kernel,ite_eq_left hx,ite_eq_left hx,← sub_div]
    have he' : denom M (d+1) = ((d:ℝ)+1)*M * denom M d := by
      simp only [denom,Nat.factorial_succ,pow_succ];push_cast;ring
    rw [he',show rising M (d+1) (-s) = rising M d (-s)*((-s:ℝ)+((d:ℝ)+1)*M)
      from prod_range_succ _ _]
    have hm : (0:ℝ) < M := by exact_mod_cast hM
    have hd' := denom_pos hM d
    field_simp
    ring
  · have h : ¬(M ∣ s+M ∧ s+M ≤ 0) := fun q => hx ⟨hd.mp q.1,by have := q.2; omega⟩
    simp only [kernel,ite_eq_right hx,ite_eq_right h,sub_zero]

theorem shift_series (G : ℤ → ℝ) (M : ℤ) (P : Series) :
    readAt G ((1-atom M)*P) = readAt (fun s => G s - G (s+M)) P := by
  induction P using AddMonoidAlgebra.induction_on with
  | of s =>
    change readAt _ (_ * atom s) = readAt _ (atom s)
    rw [sub_mul,one_mul,atom_mul,map_sub,read_atom,read_atom,read_atom,add_comm]
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add]
  | smul r x hx => rw [mul_smul_comm,map_smul,hx,map_smul]

theorem integrate (hM : 0 < M) (d : ℕ) (P : Series) :
    readAt (kernel M d) ((1-atom M)^(d+1)*P) = readAt delta P := by
  induction d with
  | zero =>
    rw [pow_one,shift_series]
    exact congrArg (fun f => readAt f P) (funext (shift_zero hM))
  | succ d ih =>
    rw [pow_succ',mul_assoc,shift_series,show (fun s =>
      kernel M (d+1) s - kernel M (d+1) (s+M)) = kernel M d from funext (shift_step hM d)]
    exact ih

end
end OddEquation

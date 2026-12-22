import Conjectures.BinomialSidonGrowth
import Mathlib.Data.Nat.GCD.Basic

/-!
# The strict suffix gcd condition

Normalize each remaining row separately. Using the entire gcd quotient
as the next modulus works even when it is composite.
-/
namespace BinomialSidon

variable {h : ℕ}

def common : {h : ℕ} → (Fin h → ℕ) → ℕ
  | 0, _ => 0
  | _+1, c => Nat.gcd (c 0) (common (fun i => c i.succ))

/-- Read off the suffix gcds by dropping the leading entry repeatedly. -/
def Increasing : {h : ℕ} → (Fin h → ℕ) → Prop
  | 0, _ => True
  | 1, _ => True
  | _+2, c => common c < common (fun i => c i.succ) ∧
      Increasing (fun i => c i.succ)

theorem common_dvd (c : Fin h → ℕ) (i) : common c ∣ c i := by
  induction h with
  | zero => exact i.elim0
  | succ h ih =>
    rw [common]
    induction i using Fin.cases with
    | zero => exact Nat.gcd_dvd_left _ _
    | succ j => exact dvd_trans (Nat.gcd_dvd_right _ _) (ih (fun i => c i.succ) j)

theorem scale_iff (c : Fin h → ℕ) {g : ℕ} (pos : 0 < g) :
    Efficient (fun i => g * c i) ↔ Efficient c := by
  have eq (x : Fin h → ℕ) : form (fun i => g * c i) x = g * form c x := by
    simp only [form,Finset.mul_sum,mul_assoc]
  simp only [Efficient,Code,Sidon,eq,Nat.mul_right_inj pos.ne']

theorem factor_row {c : Fin (h+1) → ℕ}
    (less : common c < common (fun i => c i.succ)) :
    ∃ g a p : ℕ, ∃ d : Fin h → ℕ, 0 < g ∧ 1 < p ∧ p.Coprime a ∧
      c = (fun i => g * next a p d i) ∧
      (fun i : Fin h => c i.succ) = (fun i => common (fun j => c j.succ) * d i) ∧
      d = (fun i => c i.succ / common (fun j => c j.succ)) := by
  let t := fun i => c (Fin.succ i)
  let g := (c 0).gcd (common t)
  let p := common t / g
  let d := fun i => t i / common t
  rw [common] at less
  change g < common t at less
  have pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.zero_le _ |>.trans_lt less)
  have mul : g * p = common t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have gt : 1 < p := by
    by_contra! le
    have := Nat.mul_le_mul_left g le
    omega
  have td : t = (fun i => common t * d i) :=
    funext fun i => (Nat.mul_div_cancel' (common_dvd t i)).symm
  refine ⟨g,c 0 / g,p,d,pos,gt,(Nat.coprime_div_gcd_div_gcd pos).symm,?_,td,rfl⟩
  funext i
  induction i using Fin.cases with
  | zero => exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  | succ i =>
    change t i = g * (p * d i)
    rw [← mul_assoc,mul]
    exact congrFun td i

theorem efficient_of_increasing {c : Fin h → ℕ} (hh : 2 ≤ h) (inc : Increasing c) :
    Efficient c := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => omega
    | succ t =>
      rw [Increasing] at inc
      obtain ⟨g,a,p,d,pos,gt,cop,full,tail,defd⟩ := factor_row inc.1
      have nonzero := (Nat.zero_le _).trans_lt inc.1
      suffices Efficient (next a p d) from full.symm ▸ (scale_iff _ pos).mpr this
      cases t with
      | zero =>
        have hd : d = (fun _ => 1) := by
          rw [defd]
          simp only [common,Nat.gcd_zero_right] at nonzero ⊢
          funext i
          fin_cases i
          exact Nat.div_self nonzero
        rw [hd]
        exact binary_efficient gt cop
      | succ t =>
        have ok := ih (by omega) inc.2
        rw [tail] at ok
        exact add_coefficient (by omega) gt cop ((scale_iff d nonzero).mp ok)

end BinomialSidon

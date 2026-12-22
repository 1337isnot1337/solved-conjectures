import Conjectures.UlamConcentratedDefs
import Conjectures.UlamEmbedUniform

/-! Draw a vertex uniformly from the small side with probability one half,
and from the whole vertex set otherwise. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

abbrev Coin (H : Finset V) := Bool × ↥H × V

def value (s : Coin H) : V := if s.1 then s.2.1.val else s.2.2

def place (ω : V → Coin H) (z : V) := value (ω z)

variable [Fintype V] [Nonempty V] [Nonempty ↥H]

theorem value_mass (x : V) :
    prob (fun s : Coin H => value s = x) =
      ((if x ∈ H then (H.card:ℝ)⁻¹ else 0) + (Fintype.card V:ℝ)⁻¹)/2 := by
  classical
  have Hsum : (∑ z : ↥H, if z.val = x then (1:ℝ) else 0) = if x ∈ H then 1 else 0 := by
    by_cases h : x ∈ H
    · rw [ite_eq_left h,sum_eq_single (⟨x,h⟩ : ↥H)]
      · simp
      · intro y _ ne
        exact ite_eq_right (fun eq => ne (Subtype.ext eq))
      · simp
    simp [h,show ∀ y : ↥H, y.val ≠ x from fun y eq => h (eq ▸ y.property)]
  rw [prob,avg_prod,avg_eq,Fintype.sum_bool]
  have left : avg (fun y : ↥H × V => if y.1.val = x then (1:ℝ) else 0) =
      if x ∈ H then (H.card:ℝ)⁻¹ else 0 := by
    rw [avg_prod]
    refine Eq.trans (b:=avg (fun a : ↥H => if a.val = x then (1:ℝ) else 0)) ?_ ?_
    · apply congrArg avg
      funext a
      exact avg_const (S:=V) (if a.val = x then (1:ℝ) else 0)
    rw [avg_eq,Hsum,Fintype.card_coe]
    split <;> simp
  have right : avg (fun y : ↥H × V => if y.2 = x then (1:ℝ) else 0) =
      (Fintype.card V:ℝ)⁻¹ := by
    rw [avg_prod]
    refine Eq.trans (avg_const (S:=↥H) (avg (fun y : V => if y = x then (1:ℝ) else 0))) ?_
    rw [avg_eq]
    simp
  simp only [value,ite_true,ite_false,Bool.false_eq_true,left,right,Fintype.card_bool,
    Nat.cast_ofNat]
  ring

theorem value_cap (x : V) : prob (fun s : Coin H => value s = x) ≤ (H.card:ℝ)⁻¹ := by
  have hp : 0 < (H.card:ℝ) := by
    rw [← Fintype.card_coe]
    positivity
  have bound := one_div_le_one_div_of_le hp (Nat.cast_le.mpr (card_le_univ H))
  simp only [one_div] at bound
  rw [value_mass]
  split <;> linarith [inv_pos.mpr hp]

theorem value_forbid (B : Finset V) :
    prob (fun s : Coin H => value s ∈ B) ≤ (B.card:ℝ)*(H.card:ℝ)⁻¹ := by
  refine (prob_mono (show ∀ s : Coin H, value s ∈ B → ∃ x ∈ B, value s = x from
    fun s h => ⟨_,h,rfl⟩)).trans ((prob_exists B (fun x s => value s = x)).trans ?_)
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=B) (fun x _ => value_cap (H:=H) x)

end
end Ulam.Embed

import Conjectures.UlamLowProb

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {x y : Tuple S} {ω : Alignment n k}

def together (x y : Tuple S) (a : Fin 3) := ∀ i, (x i).val a = (y i).val a

theorem equal_x (h : wins x ω) (g : wins y ω) (i : Fin k) :
    (x i).val 0 = (y i).val 0 ↔ together x y 0 := by
  refine ⟨fun e j => (ω j).1.injective ?_,fun a => a i⟩
  exact (congrArg Prod.fst (h j i)).trans
    ((congrArg (ω i).1 e).trans (congrArg Prod.fst (g i j)))

theorem equal_z (h : wins x ω) (g : wins y ω) (i : Fin k) :
    (x i).val 2 = (y i).val 2 ↔ together x y 2 := by
  refine ⟨fun e j => (ω j).2.injective ?_,fun a => a i⟩
  exact (congrArg Prod.snd (h j i)).trans
    ((congrArg (ω i).2 e).trans (congrArg Prod.snd (g i j)))

def factorOf (n k : ℕ) (E : Prop) := if E then (n:ℝ)^(k-1) else 1

theorem price_power (n k : ℕ) (E : Prop) :
    (if E then (n:ℝ) else 1)^(k-1) = factorOf n k E := by
  by_cases h : E <;> simp [factorOf,h]

theorem joint_bound (hn : 8 ≤ n) (i : Fin k) (x y : Tuple S) :
    scale n k ^ 2 * prob (fun ω => wins x ω ∧ wins y ω) ≤
      4^k * (factorOf n k (together x y 0) * factorOf n k (together x y 2)) := by
  by_cases h : ∃ ω, wins x ω ∧ wins y ω
  · obtain ⟨τ,a,b⟩ := h
    rw [win_joint i,← avg_mul]
    refine le_trans (avg_mono ?_) (avg_const _).le
    intro ω
    let E (j : Fin k) (σ : Move n) := hit x i ω j σ ∧ hit y i ω j σ
    have t (j) (_ : j ∈ univ.erase i) : (n:ℝ)^4 * prob (E j) ≤
        4 * (if together x y 0 then (n:ℝ) else 1) * (if together x y 2 then (n:ℝ) else 1) := by
      have q := hit_pair hn (x j).val (y j).val (rotate (ω i) (x i).val) (rotate (ω i) (y i).val)
      simp only [price,equal_x a b j,equal_z a b j] at q
      exact q
    have z := prod_le_prod₀ (fun j _ => mul_nonneg (by positivity : 0 ≤ (n:ℝ)^4)
      (prob_nonneg (E j))) t
    rw [prod_mul_distrib,prod_const,prod_const,rest_card,
      ← pow_mul,show 4*(k-1) = 2*(k-1)*2 by ring,pow_mul _ _ 2,
      mul_pow,mul_pow,price_power,price_power,mul_assoc] at z
    exact z.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by unfold factorOf; split <;> split <;> positivity))
  have no (σ) : ¬(wins x σ ∧ wins y σ) := fun g => h ⟨σ,g⟩
  simp only [prob,no,ite_false,avg_const,mul_zero]
  unfold factorOf
  split <;> split <;> positivity

end
end Ulam.Low

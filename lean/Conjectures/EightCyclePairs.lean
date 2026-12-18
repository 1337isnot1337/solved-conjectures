import Conjectures.EightCycleSelection
import Conjectures.EightCycleMinimum

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

def common (G : SimpleGraph α) (A : Finset α) (x y : α) :=
  A.filter fun w => G.Adj w x ∧ G.Adj w y

def bad (G : SimpleGraph α) (A : Finset α) (x y : α) :=
  x ≠ y ∧ (common G A x y).card < 3

theorem bad_symm (x y : α) (h : bad G A x y) : bad G A y x := by
  have hc : common G A y x = common G A x y := by
    ext w
    simp only [common,mem_filter,and_comm]
  exact ⟨h.1.symm,hc ▸ h.2⟩

def cost (R : α → α → Prop) (B : Finset α) : ℝ :=
  ∑ x ∈ B, ((foes B R x).card : ℝ)

def triple (G : SimpleGraph α) (A : Finset α) (w x y : α) : ℝ :=
  if bad G A x y ∧ G.Adj w x ∧ G.Adj w y then 1 else 0

theorem cost_triple (G : SimpleGraph α) (A B : Finset α) (w : α) :
    cost (bad G A) (nbr G B w) = ∑ x ∈ B, ∑ y ∈ B, triple G A w x y := by
  unfold cost
  rw [nbr,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : G.Adj w x
  · simp only [hx,↓reduceIte]
    simp only [foes,filter_filter,triple,hx,true_and]
    rw [← sum_filter]
    simp [and_comm]
  · simp [hx,triple]

theorem triple_le (G : SimpleGraph α) (A : Finset α) (x y : α) :
    (∑ w ∈ A, triple G A w x y) ≤ 2 := by
  by_cases h : bad G A x y
  · have hm : (common G A x y).card ≤ 2 := Nat.le_of_lt_succ h.2
    simp only [triple,h,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold common at hm
    exact_mod_cast hm
  · simp [triple,h]

theorem total_cost (G : SimpleGraph α) (A B : Finset α) :
    (∑ w ∈ A, cost (bad G A) (nbr G B w)) ≤ (B.card : ℝ) * (B.card * 2) := by
  simp only [cost_triple]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ B, ∑ _ ∈ B, (2:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ => triple_le G A x y
    _ = _ := by simp

theorem low_cost [Fintype α] {d₀ : ℝ} (h : Sides G A B d₀) :
    ∃ w ∈ A, cost (bad G A) (nbr G B w) ≤ 2 * (Fintype.card α : ℝ) := by
  obtain ⟨w,hw,hm⟩ := A.exists_min_image (fun w => cost (bad G A) (nbr G B w)) h.live
  refine ⟨w,hw,?_⟩
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr h.live
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = ∑ _ ∈ A, cost (bad G A) (nbr G B w) := by simp
    _ ≤ _ := (sum_le_sum hm).trans (total_cost G A B)
    _ ≤ _ := by
      rw [mul_comm (2:ℝ)]
      have hb : (B.card : ℝ) ≤ A.card := by exact_mod_cast h.big
      exact mul_le_mul hb (mul_le_mul_of_nonneg_right (size_bound B) (by norm_num))
        (by positivity) ha.le

end
end EightCycle

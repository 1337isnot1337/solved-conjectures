import Conjectures.FastJLCore

/-!
Finite uniform averages. Using explicit indicators keeps all probability
statements about finite ensembles of linear circuits.
-/

namespace FastJL
open Finset
open scoped Classical
noncomputable section

def avg {A : Type} [Fintype A] (f : A → ℝ) :=
  (Fintype.card A:ℝ)⁻¹ * ∑ a, f a
def hit (P : Prop) : ℝ := if P then 1 else 0

theorem hit_true {P : Prop} (h : P) : hit P = 1 := by simp [hit,h]
theorem hit_false {P : Prop} (h : ¬P) : hit P = 0 := by simp [hit,h]
theorem hit_nn (P : Prop) : 0 ≤ hit P := by unfold hit; split <;> norm_num
theorem hit_le (P : Prop) : hit P ≤ 1 := by unfold hit; split <;> norm_num
theorem hit_not (P : Prop) : hit (¬P) = 1 - hit P := by by_cases h : P <;> simp [hit,h]
theorem hit_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  by_cases p : P
  · rw [hit_true p,hit_true (h p)]
  rw [hit_false p]
  exact hit_nn _

variable {A B I : Type} [Fintype A] [Fintype B] {f g : A → ℝ}

theorem avg_mono (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h a)) (by positivity)

theorem avg_congr (h : ∀ a, f a = g a) : avg f = avg g := congrArg avg (funext h)

theorem avg_nn (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (sum_nonneg fun a _ => h a)

@[simp] theorem avg_const [Nonempty A] (x : ℝ) : avg (fun _ : A => x) = x := by
  have h : (Fintype.card A:ℝ) ≠ 0 := by positivity
  simp [avg,h]

theorem avg_le [Nonempty A] {x : ℝ} (h : ∀ a, f a ≤ x) : avg f ≤ x :=
  (avg_mono h).trans_eq (avg_const x)

theorem avg_add (f g : A → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg,sum_add_distrib,mul_add]
theorem avg_sub (f g : A → ℝ) : avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,mul_sub]
theorem avg_mul (f : A → ℝ) (t : ℝ) : avg (fun a => f a * t) = avg f * t := by
  simp only [avg,← sum_mul,mul_assoc]
theorem mul_avg (t : ℝ) (f : A → ℝ) : avg (fun a => t * f a) = t * avg f := by
  simp only [avg,← mul_sum,mul_left_comm]
theorem avg_sum (S : Finset I) (f : I → A → ℝ) :
    avg (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, avg (f i) := by
  unfold avg
  rw [sum_comm,mul_sum]

theorem avg_equiv (e : A ≃ B) (f : B → ℝ) : avg (fun a => f (e a)) = avg f := by
  rw [avg,avg,e.sum_comp,Fintype.card_congr e]

theorem avg_prod (f : A × B → ℝ) : avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← mul_sum,mul_inv,
    mul_assoc]

theorem avg_swap (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_succ {m : ℕ} (f : (Fin (m+1) → A) → ℝ) :
    avg f = avg (fun a : A => avg (fun w : Fin m → A => f (Fin.cons a w))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (m+1) => A)) f,avg_prod]
  rfl

theorem avg_empty (f : (Fin 0 → A) → ℝ) (x : Fin 0 → A) : avg f = f x := by
  have h (y : Fin 0 → A) : f y = f x := congrArg f (Subsingleton.elim _ _)
  exact (avg_congr h).trans (avg_const _)

theorem event_union (S : Finset I) (P : I → A → Prop) :
    avg (fun a => hit (∃ i ∈ S, P i a)) ≤ ∑ i ∈ S, avg (fun a => hit (P i a)) := by
  rw [← avg_sum S (fun i a => hit (P i a))]
  apply avg_mono
  intro a
  by_cases h : ∃ i ∈ S, P i a
  · rw [hit_true h]
    obtain ⟨i,hi,he⟩ := h
    exact (hit_true he).symm.le.trans
      (single_le_sum (f:=fun j => hit (P j a)) (fun _ _ => hit_nn _) hi)
  rw [hit_false h]
  exact sum_nonneg fun _ _ => hit_nn _

theorem avg_hit_card (P : A → Prop) [DecidablePred P] :
    avg (fun a => hit (P a)) = ((univ.filter P).card:ℝ) / Fintype.card A := by
  have e : ∑ a, hit (P a) = ∑ _a ∈ univ.filter P, (1:ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : P a <;> simp [h,hit]
  simp [avg,e,div_eq_inv_mul]

theorem exists_avoid [Nonempty A] {P : A → Prop} (h : avg (fun a => hit (P a)) < 1) :
    ∃ a, ¬P a := by
  by_contra! he
  simp [hit_true (he _)] at h

end
end FastJL

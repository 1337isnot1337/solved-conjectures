import Conjectures.OddEquationCounts

namespace OddEquation
open Finset
noncomputable section

variable {n r : ℕ}

def bias (hr : 2 ≤ r) (t : ℝ) (c : Fin r) : ℝ :=
  if c = ⟨0,by omega⟩ then t else if c = ⟨1,by omega⟩ then -t else 0

theorem bias_abs (hr : 2 ≤ r) (t : ℝ) (c : Fin r) : |bias hr t c| ≤ |t| := by
  unfold bias
  split_ifs <;> simp

theorem bias_sum (hr : 2 ≤ r) (t : ℝ) (f : ℝ → ℝ) :
    ∑ c, f (bias hr t c) = r*f 0 + (f t + f (-t) - 2*f 0) := by
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hh (c : Fin r) : f (bias hr t c) = f 0 + (if c = a then f t-f 0 else 0) +
      (if c = b then f (-t)-f 0 else 0) := by
    by_cases ha : c = a
    · subst c;simp [bias,hab,show (⟨0,by omega⟩ : Fin r) = a from rfl]
    by_cases hb : c = b
    · subst c;simp [bias,ha,show (⟨0,by omega⟩ : Fin r) = a from rfl,
        show (⟨1,by omega⟩ : Fin r) = b from rfl]
    change f (if c = a then t else if c = b then -t else 0) = _
    simp [ha,hb]
  simp_rw [hh,sum_add_distrib]
  simp
  ring

def probs (hr : 2 ≤ r) (H : Steps) (t : ℝ) (n : ℕ) (c : Fin r) (j : Fin n) :=
  (r:ℝ)⁻¹ * H.plus (bias hr t c) n j

structure Distribution (p : Fin r → Fin n → ℝ) : Prop where
  positive : ∀ c j, 0 ≤ p c j
  total : ∀ j, ∑ c, p c j = 1

theorem Distribution.le {p : Fin r → Fin n → ℝ} (h : Distribution p)
    (c : Fin r) (j : Fin n) : p c j ≤ 1 :=
  (single_le_sum (f:=fun d => p d j) (fun d _ => h.positive d j) (mem_univ c)).trans
    (h.total j).le

theorem distribution (hr : 2 ≤ r) (H : Steps) {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    Distribution (probs hr H t n) := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  refine ⟨fun c j => mul_nonneg (by positivity)
    (H.plus_nonneg ((bias_abs hr t c).trans ht) n j),fun j => ?_⟩
  unfold probs
  rw [← mul_sum,bias_sum hr t (fun u => H.plus u n j)]
  simp [Steps.plus]
  field_simp
  ring

end
end OddEquation

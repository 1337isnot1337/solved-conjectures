import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Equal squared norms on two pairs of a line order the block norms. -/

namespace RuzsaUniform.Blocks
open Finset

abbrev Block (n q : ℕ) := Fin n → Fin q
abbrev Word (m n q : ℕ) := Fin m → Block n q

variable {n q : ℕ}

def energy (x : Block n q) : ℤ := ∑ i, ((x i).val : ℤ)^2

theorem energy_bounds (x : Block n q) : 0 ≤ energy x ∧ energy x ≤ (n*q^2 : ℕ) := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  have h := sum_le_sum (s := univ) (f := fun i => ((x i).val : ℤ)^2)
    (g := fun _ => (q : ℤ)^2) (fun i _ => pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (x i).isLt.le : ((x i).val : ℤ) ≤ q) 2)
  simpa [energy] using h

/-- The four endpoints may overlap. Unless the two pairs coincide, a
nonconstant block forces a common midpoint and nested pairs. -/
theorem ordered {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c)
    (hne : ¬ (a = c ∧ b = e)) (x y z w : Block n q)
    (hxy : energy x = energy y) (hzw : energy z = energy w)
    (hline : ∀ j, ∃ u v : ℤ,
      ((x j).val : ℤ) = u + a*v ∧ ((y j).val : ℤ) = u + b*v ∧
      ((z j).val : ℤ) = u + c*v ∧ ((w j).val : ℤ) = u + e*v) :
    (x = y ∧ z = w ∧ energy z = energy x) ∨
    (x ≠ y ∧ z ≠ w ∧ energy z < energy x) := by
  choose U V hx hy hz hw using hline
  by_cases hv : ∀ j, V j = 0
  · have ex : x = y := by
      funext j
      apply Fin.ext
      have h := (hx j).trans (show U j + a * V j = (y j).val by rw [hy, hv]; ring)
      exact_mod_cast h
    have ez : z = w := by
      funext j; apply Fin.ext
      have h := (hz j).trans (show U j + c * V j = (w j).val by rw [hw, hv]; ring)
      exact_mod_cast h
    have exz : z = x := by
      funext j; apply Fin.ext
      have h := (hz j).trans (show U j + c * V j = (x j).val by rw [hx, hv]; ring)
      exact_mod_cast h
    exact Or.inl ⟨ex,ez,congrArg energy exz⟩
  push Not at hv
  obtain ⟨j,hj⟩ := hv
  have ne {i l : ℕ} (hil : i < l) {X Y : Block n q}
      (hX : ((X j).val : ℤ) = U j + i * V j)
      (hY : ((Y j).val : ℤ) = U j + l * V j) : X ≠ Y := by
    rintro rfl
    exact (ne_of_lt hil) (by exact_mod_cast mul_right_cancel₀ hj (add_left_cancel (hX.symm.trans hY)))
  refine Or.inr ⟨ne hab (hx j) (hy j), ne hce (hz j) (hw j), ?_⟩
  let Q := ∑ i, V i ^ 2
  let R := ∑ i, 2 * U i * V i
  let S := ∑ i, U i ^ 2
  have hQ : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ j, sq_pos_of_ne_zero hj⟩
  have formula (t : ℕ) (X : Block n q)
      (hX : ∀ i, ((X i).val : ℤ) = U i + t*V i) :
      energy X = (t : ℤ)^2 * Q + t * R + S := by
    unfold energy Q R S
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hX]; ring
  rw [formula a x hx, formula b y hy] at hxy
  rw [formula c z hz, formula e w hw] at hzw
  have h₁ : ((a : ℤ) + b)*Q + R = 0 :=
    (mul_eq_zero.mp (show ((a : ℤ)-b) * (((a : ℤ)+b)*Q+R) = 0 by linarith)).resolve_left (by omega)
  have h₂ : ((c : ℤ) + e)*Q + R = 0 :=
    (mul_eq_zero.mp (show ((c : ℤ)-e) * (((c : ℤ)+e)*Q+R) = 0 by linarith)).resolve_left (by omega)
  have hm := mul_right_cancel₀ hQ.ne' (add_right_cancel (h₁.trans h₂.symm))
  have h₃ : 0 < ((c : ℤ)-a)*((b : ℤ)-c)*Q :=
    mul_pos (mul_pos (by omega) (by omega)) hQ
  rw [formula c z hz, formula a x hx]
  linarith only [h₃, congrArg (fun v => ((c : ℤ) - a)*v) h₁]

end RuzsaUniform.Blocks

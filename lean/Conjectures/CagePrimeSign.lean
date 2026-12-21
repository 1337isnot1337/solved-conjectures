import Conjectures.CagePrimeSquare

/-! The product of the two values tests whether either sign is a root.
Together with the sum, it also detects when both signs are roots. -/

namespace MooreGap.Cage.Prime
open Polynomial
noncomputable section

theorem separate (p : ℤ[X]) :
    ∃ a b : ℤ[X], ∀ x : ℝ, aeval x p = aeval (x^2) a + x * aeval (x^2) b := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨C c,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,he⟩ := hp
    obtain ⟨c,d,hf⟩ := hq
    refine ⟨a+c,b+d,fun x => ?_⟩
    rw [map_add,he,hf,map_add,map_add]
    ring
  | monomial n c ih =>
    obtain ⟨a,b,he⟩ := ih
    refine ⟨X*b,a,fun x => ?_⟩
    rw [pow_succ,← mul_assoc,map_mul,he,map_mul,aeval_X,aeval_X]
    ring

theorem symmetric_tests (p : ℤ[X]) :
    ∃ a b : ℤ[X], ∀ x : ℝ, aeval x p + aeval (-x) p = aeval (x^2) a ∧
      aeval x p * aeval (-x) p = aeval (x^2) b := by
  obtain ⟨a,b,h⟩ := separate p
  refine ⟨a+a,a^2-X*b^2,fun x => ?_⟩
  rw [h x,h (-x),neg_sq,map_add,map_sub,map_pow,map_mul,map_pow,aeval_X]
  constructor <;> ring

theorem zeros_equiv {x y : ℝ} (h : SameZeros (x^2) (y^2)) (p : ℤ[X]) :
    ((aeval x p = 0 ∨ aeval (-x) p = 0) ↔ (aeval y p = 0 ∨ aeval (-y) p = 0)) ∧
    ((aeval x p = 0 ∧ aeval (-x) p = 0) ↔ (aeval y p = 0 ∧ aeval (-y) p = 0)) := by
  obtain ⟨a,b,he⟩ := symmetric_tests p
  have both (u v : ℝ) : u = 0 ∧ v = 0 ↔ u*v = 0 ∧ u+v = 0 := by
    rw [mul_eq_zero]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp
    · rintro ⟨hu|hv,hs⟩
      · exact ⟨hu, by simpa only [hu,zero_add] using hs⟩
      · exact ⟨by simpa only [hv,add_zero] using hs,hv⟩
  constructor
  · rw [← mul_eq_zero,← mul_eq_zero,(he x).2,(he y).2,h b]
  · rw [both (aeval x p) _,both (aeval y p) _,(he x).1,(he y).1,(he x).2,(he y).2,h a,h b]

end
end MooreGap.Cage.Prime

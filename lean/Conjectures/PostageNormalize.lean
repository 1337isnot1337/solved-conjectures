import Conjectures.PostageShift

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Row h E → ℤ} {d : ℕ} {Z : Row h E → ℤ}

theorem rounded {u c w : ℝ} (hc : |(p:ℝ)*c| ≤ w) :
    -w ≤ (p:ℝ)*(u-⌊u⌋-c) ∧ (p:ℝ)*(u-⌊u⌋-c) ≤ p+w := by
  have ha : 0 ≤ (p:ℝ)*(u-⌊u⌋) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Int.floor_le u))
  have hb := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) p)
    (show u-⌊u⌋ ≤ 1 by linarith [Int.lt_floor_add_one u])
  simp only [mul_sub (p:ℝ) (u-⌊u⌋) c]
  have h := abs_le.mp hc
  constructor <;> linarith

theorem normalized {b : ℤ} {r : Row h E → ℤ}
    (hv : (n:ℤ) - M.pack z = M.volume*b) (w : ℤ) :
    ((b-h-w:ℤ):ℝ) + ∑ j, M.frac (z-r) j =
      (n:ℝ)/M.volume - h - w - ∑ j, M.frac r j := by
  have he : (n:ℝ)/M.volume - (M.pack z:ℝ)/M.volume = (b:ℝ) := by
    rw [← sub_div,div_eq_iff M.real_vol.ne',mul_comm]
    exact_mod_cast hv
  rw [M.packed] at he
  rw [M.frac_sub]
  simp only [Pi.sub_apply,sum_sub_distrib,Int.cast_sub,Int.cast_natCast]
  linarith

omit [DecidableEq E] in
theorem in_margin {y : Col h E → ℝ} (hz : Bounded M z)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hx : ∀ i, x i < q)
    (h0 : y none = 0)
    (ht : (∑ j, y (first E j)) = (n:ℝ)/M.volume - h - ⌊remainder M z n a o⌋ -
      ∑ j, M.frac (net G o q e x) j)
    (hf : ∀ j ≠ o, y (first E j) = M.frac z (port a j))
    (hw : ∀ i w, 0 ≤ y (some (i,some w)) ∧ y (some (i,some w)) ≤ 1) :
    ∀ j, Margin p (charge h E D) (y j) := by
  rintro (_|⟨i,_|w⟩)
  · rw [h0]
    exact Margin.of_unit le_rfl zero_le_one
  · change Margin _ _ (y (first E i))
    by_cases hi : i = o
    · subst i
      rw [← add_sum_erase _ _ (mem_univ o),sum_congr rfl
        (fun j hj => hf j (mem_erase.mp hj).1)] at ht
      have hy : y (first E o) = remainder M z n a o - ⌊remainder M z n a o⌋ -
          ∑ j, M.frac (net G o q e x) j := by
        unfold remainder at *
        linarith
      rw [hy]
      exact rounded (hm.fee hs hx e o)
    rw [hf _ hi]
    exact Margin.of_unit (hz.unit _).1 (hz.unit _).2.le
  exact Margin.of_unit (hw _ _).1 (hw _ _).2

end
end Postage.Lift

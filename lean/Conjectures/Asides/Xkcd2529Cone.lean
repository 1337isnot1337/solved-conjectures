import Conjectures.Asides.Xkcd2529Balance

/-! # A positive fraction of the bridge weight lies between two buffered cones -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

variable {C R n : ℕ}

theorem tail_mono (back d : Bool) (n : ℕ) {s t : ℕ} (h : s ≤ t) :
    tailMass back d n t ≤ tailMass back d n s := by
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (W_pos _).le
  unfold hit
  by_cases hh : (t:ℤ) < dev back d w
  · rw [bit_true hh,bit_true (by omega : (s:ℤ) < dev back d w)]
  · rw [bit_false hh]
    exact bit_nonneg _

private theorem recurrence (hc : Bounded C) (hr : 2*C ≤ R) (h : R ≤ n)
    (he : moment n - moment R ≤ 1/128) (back d : Bool) (s : ℕ) :
    tailMass back d n (s+4*R) ≤
      2*R * (tailMass back d n s - tailMass back d n (s+4*R)) + mass (pool n)/32 := by
  have p := hc.half hr
  apply le_of_mul_le_mul_left _ (by linarith : 0 < mass (atoms R))
  have h₁ := mul_le_mul_of_nonneg_left he (mass_nonneg (pool n))
  have h₂ := mul_le_mul_of_nonneg_right p (mass_nonneg (pool n))
  linarith [balance h back d s]

theorem cone_bound (hc : Bounded C) :
    ∃ R K : ℕ, ∀ n ≥ R, ∀ back d : Bool, tailMass back d n K ≤ mass (pool n) / 8 := by
  obtain ⟨R,hr,hR⟩ := hc.tail (show (0:ℝ) < 1/128 by norm_num)
  let L := 32*R+1
  refine ⟨R,4*R*L,fun n hn back d => ?_⟩
  let P (s : ℕ) := tailMass back d n (4*R*s)
  let M := mass (pool n)
  have hh (i : ℕ) (hi : i < L) :
      P L - M/32 ≤ 2*R * (P i - P (i+1)) := by
    have h := recurrence hc hr hn (hR n hn) back d (4*R*i)
    have ht := tail_mono back d n (Nat.mul_le_mul_left (4*R) (show i+1 ≤ L from hi))
    unfold P M
    rw [Nat.mul_succ (4*R) i] at ht ⊢
    linarith
  have e := sum_le_sum (s := range L) (fun i hi => hh i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub'] at e
  have p₀ : P 0 ≤ M := tail_le _ _ _ _
  have pL : 0 ≤ P L := tail_nonneg _ _ _ _
  have el : (L:ℝ) = 32*R+1 := by unfold L; norm_cast
  rw [el] at e
  change P L ≤ M/8
  by_contra! h
  have hM : 0 ≤ M := mass_nonneg _
  linarith [mul_le_mul_of_nonneg_left p₀ (Nat.cast_nonneg (α := ℝ) R),
    mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) R),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hM]

def buffered (n K : ℕ) := (pool n).filter fun w => ∀ back d : Bool, dev back d w ≤ (K:ℤ)

theorem buffered_bound (hc : Bounded C) :
    ∃ R K : ℕ, ∀ n ≥ R, mass (pool n) / 2 ≤ mass (buffered n K) := by
  obtain ⟨R,K,h⟩ := cone_bound hc
  refine ⟨R,K,fun n hn => ?_⟩
  have e : mass (pool n) ≤ mass (buffered n K) + tailMass false false n K +
      tailMass true false n K + tailMass false true n K + tailMass true true n K := by
    unfold mass buffered tailMass
    rw [sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have h₀ (back d : Bool) : 0 ≤ W w * hit back d K w :=
      mul_nonneg (W_pos w).le (bit_nonneg _)
    have hw := W_pos w
    split
    · linarith [h₀ false false,h₀ true false,h₀ false true,h₀ true true]
    · rename_i h'
      push Not at h'
      obtain ⟨b,d,e⟩ := h'
      have u : W w * hit b d K w = W w := by rw [hit,bit_true e,mul_one]
      cases b <;> cases d <;>
        linarith [h₀ false false,h₀ true false,h₀ false true,h₀ true true]
  linarith [h n hn false false,h n hn true false,h n hn false true,h n hn true true]

end
end MarbleWalk.Bridges

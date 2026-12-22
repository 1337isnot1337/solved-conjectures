import Conjectures.CompoundTraceJSVVariance

/-! Chebyshev's bound for independent uniform draws. A single sample
table is used for all the observables, whose errors need not be independent. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem mean_indicator (A : I → Prop) :
    mean (fun i => if A i then 1 else 0) = chance fair A := by
  simp only [mean_fair,mul_ite,mul_one,mul_zero,chance]

variable [Nonempty I]

theorem confidence {g : I → ℝ} {a : ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    {R N : ℕ} (hr : 0 < R) (hn : 0 < N) (hb : |mean g - a| ≤ 1/(2*R)) :
    1 - 4*(R:ℝ)^2/N ≤ chance fair (fun v : Fin N → I =>
      |mean (fun j => g (v j)) - a| ≤ 1/(R:ℝ)) := by
  let A (v : Fin N → I) := |mean (fun j => g (v j)) - a| ≤ 1/(R:ℝ)
  have rp : 0 < (R:ℝ) := by exact_mod_cast hr
  have bad (v : Fin N → I) : @ite ℝ (¬A v) (Classical.propDecidable _) 1 0 ≤
      4*(R:ℝ)^2 * (mean (fun j => g (v j)) - mean g)^2 := by
    split
    · next h =>
        unfold A at h
        have sub := abs_sub_le (mean (fun j => g (v j))) (mean g) a
        have lb : 1/(2*R:ℝ) ≤ |mean (fun j => g (v j)) - mean g| := by
          rw [mul_comm (2:ℝ) R,div_mul_eq_div_div]
          rw [mul_comm (2:ℝ) R,div_mul_eq_div_div] at hb
          linarith only [h,hb,sub]
        have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
          ((div_le_iff₀' (by positivity : (0:ℝ) < 2*R)).mp lb) 2
        rw [one_pow,mul_pow,mul_pow,sq_abs] at sq
        norm_num at sq
        exact sq
    positivity
  have prob := mean_mono bad
  rw [mean_scale,mean_indicator (fun v => ¬A v)] at prob
  have fail : chance fair (fun v => ¬A v) ≤ 4*(R:ℝ)^2/N := by
    have h := prob.trans (mul_le_mul_of_nonneg_left (empirical_sq hg hn) (by positivity))
    simpa only [← mul_div_assoc,mul_one] using h
  change 1 - 4*(R:ℝ)^2/N ≤ chance fair A
  linarith only [fail,chance_not fair_law A]

theorem simultaneous (g : J → I → ℝ) (a : J → ℝ)
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ 1)
    (R L N : ℕ) (hr : 0 < R) (hl : 0 < L) (hn : 0 < N)
    (size : 4*R^2*L*Fintype.card J ≤ N)
    (hb : ∀ i, |mean (g i) - a i| ≤ 1/(2*R)) :
    1 - 1/(L:ℝ) ≤ chance fair (fun v : Fin N → I =>
      ∀ i, |mean (fun j => g i (v j)) - a i| ≤ 1/(R:ℝ)) := by
  rcases isEmpty_or_nonempty J with empty | full
  · simp only [IsEmpty.forall_iff, chance, ite_true, fair_law.total]
    exact sub_le_self _ (by positivity)
  refine combine fair_law (fun i v => |mean (fun j => g i (v j)) - a i| ≤ 1/(R:ℝ))
    _ (fun _ h => h) fun i => ?_
  refine le_trans (sub_le_sub_left ?_ _) (confidence (hg i) hr hn (hb i))
  have mass : 4*(R:ℝ)^2*L*Fintype.card J ≤ N := by exact_mod_cast size
  rw [← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul, mul_assoc] using mass

end
end CompoundTrace.RandomTape.JSV.Chain

import Definitions.Def_Prove2MeErdosReveszNewSite

open Filter
open scoped Topology

namespace Prove2MeErdosReveszNewSite.Records

/-- A divergent running maximum agrees with the current wait at arbitrarily
late indices. A strict record for the maximum must be attained at its endpoint. -/
lemma frequently_record (a : ℕ) (W : ℕ → ℕ)
    (h : Tendsto (fun n => (runningMax a W n : ℝ)) atTop atTop) :
    ∃ᶠ n in atTop, runningMax a W n = W n := by
  refine ((frequently_high_scores h).and_eventually (eventually_ge_atTop a)).mono ?_
  rintro n ⟨hrec, han⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc a n)
    ⟨n, Finset.mem_Icc.mpr ⟨han, le_rfl⟩⟩ W
  obtain ⟨hai, hin⟩ := Finset.mem_Icc.mp hi
  rcases hin.eq_or_lt with rfl | hlt
  · exact hmax
  · have hi' : W i ≤ runningMax a W i := Finset.le_sup (f := W) (Finset.mem_Icc.mpr ⟨hai, le_rfl⟩)
    have hle : runningMax a W n ≤ runningMax a W i := hmax.trans_le hi'
    exact False.elim ((hrec i hlt).not_ge (Nat.cast_le.mpr hle))

/-- Passing from a normalized running maximum to the individual waits needs
only divergence of the scale, with no monotonicity assumption. -/
theorem limsup_of_max (a : ℕ) (W : ℕ → ℕ) (s : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hs : Tendsto s atTop atTop)
    (ht : Tendsto (fun n : ℕ => (runningMax a W n : ℝ) / s n) atTop (𝓝 C)) :
    Filter.limsup (fun n : ℕ => (W n : ℝ) / s n) atTop = C := by
  have hpos := hs.eventually_gt_atTop 0
  have hm : Tendsto (fun n => (runningMax a W n : ℝ)) atTop atTop := by
    refine (ht.pos_mul_atTop hC hs).congr' ?_
    filter_upwards [hpos] with n hn using div_mul_cancel₀ _ hn.ne'
  have hle : (fun n : ℕ => (W n : ℝ) / s n) ≤ᶠ[atTop]
      (fun n => (runningMax a W n : ℝ) / s n) := by
    filter_upwards [hpos, eventually_ge_atTop a] with n hn han
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.le_sup (f := W) (Finset.mem_Icc.mpr ⟨han, le_rfl⟩))) hn.le
  have hco : IsCoboundedUnder (· ≤ ·) atTop (fun n => (W n : ℝ) / s n) := by
    apply isCoboundedUnder_le_of_eventually_le _ (x := 0)
    filter_upwards [hpos] with n hn using div_nonneg (Nat.cast_nonneg _) hn.le
  refine le_antisymm ((limsup_le_limsup hle hco ht.isBoundedUnder_le).trans_eq ht.limsup_eq) ?_
  refine ht.liminf_eq.ge.trans (liminf_le_limsup_of_frequently_le ?_
    ht.isBoundedUnder_ge (ht.isBoundedUnder_le.mono_le hle))
  exact (frequently_record a W hm).mono fun n hn => by simp only [hn, le_refl]

end Prove2MeErdosReveszNewSite.Records

import Conjectures.GrinshpanKoebeSharp
import Conjectures.GrinshpanUnivalentDisk
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Koebe coordinates for a radial cut

K(z) = z/(1−z)² takes the disk onto the complement of the real ray
ending at −1/4. Multiplication by 4s/(1+s)² in this coordinate omits
only points of the radial segment starting at −s.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set
open scoped ComplexConjugate
noncomputable section

variable {z w : ℂ} {a s : ℝ}

theorem koebe_disk : DiskMap koebeMap 1 := ⟨koebeMap_holomorphic,koebeMap_injective⟩

theorem koebe_derivative (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt koebeMap ((1+z)/(1-z)^3) z := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  have hu := (hasDerivAt_id' z).div (((hasDerivAt_id' z).const_sub 1).pow 2)
    (pow_ne_zero 2 hn)
  convert! hu using 1
  norm_num
  field_simp
  ring

private theorem koebe_real (hz : z ∈ ball (0:ℂ) 1) (hi : (koebeMap z).im = 0) :
    ∃ t : ℝ, |t| < 1 ∧ z = -(t:ℂ) ∧ (koebeMap z).re = -t/(1+t)^2 := by
  have hc : conj z ∈ ball (0:ℂ) 1 := by simpa using hz
  have he : conj z = z := by
    apply koebeMap_injective hc hz
    simpa [koebeMap] using Complex.conj_eq_iff_im.mpr hi
  obtain ⟨t,rfl⟩ := Complex.conj_eq_iff_real.mp he
  refine ⟨-t,by simpa using hz,by simp,?_⟩
  rw [neg_neg,← sub_eq_add_neg,koebeMap,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]

private theorem square_root (h : 0 < 1+4*w.re ∨ w.im ≠ 0) :
    ∃ q : ℂ, 0 < q.re ∧ q^2 = 1 + 4*w := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 4*w) (by decide : 0 < 2)
  have hn : u.re ≠ 0 := by
    intro he
    have hr := congrArg Complex.re hu
    have hi := congrArg Complex.im hu
    norm_num [sq,he] at hr hi
    rcases h with h|h
    · nlinarith
    exact h (by linarith)
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · exact ⟨-u,by simpa using hneg,by rw [neg_sq,hu]⟩
  exact ⟨u,hpos,hu⟩

theorem koebe_image : w ∈ koebeMap '' ball 0 1 ↔ 0 < 1+4*w.re ∨ w.im ≠ 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases hi : (koebeMap z).im = 0
    · obtain ⟨t,ht,_,hr⟩ := koebe_real hz hi
      left
      rw [hr]
      have h₁ := abs_lt.mp ht
      have hu : 0 < 1+t := by linarith [h₁.1]
      field_simp
      nlinarith only [sq_pos_of_pos (by linarith [h₁.2] : 0 < 1-t)]
    exact Or.inr hi
  intro h
  obtain ⟨q,hq,he⟩ := square_root h
  have hm : ‖q-1‖ < ‖q+1‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  have hn : 0 < ‖q+1‖ := (norm_nonneg _).trans_lt hm
  refine ⟨(q-1)/(q+1),?_,?_⟩
  · rwa [mem_ball_zero_iff,norm_div,div_lt_one hn]
  have hn' := norm_pos_iff.mp hn
  have hu : 1 - (q-1)/(q+1) = 2/(q+1) := by field_simp; ring
  rw [koebeMap,hu]
  field_simp
  linear_combination he

theorem koebe_scale (ha : a ∈ Ioc (0:ℝ) 1) (hw : w ∈ koebeMap '' ball 0 1) :
    (a:ℂ)*w ∈ koebeMap '' ball 0 1 := by
  rw [koebe_image] at hw ⊢
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  rcases hw with hr|hi
  · exact Or.inl (by nlinarith only [ha.2,mul_pos ha.1 hr])
  exact Or.inr (mul_ne_zero ha.1.ne' hi)

def contraction (s : ℝ) := 4*s/(1+s)^2

theorem contraction_mem (hs : s ∈ Ioo (0:ℝ) 1) : contraction s ∈ Ioo (0:ℝ) 1 := by
  have := hs.1
  refine ⟨by unfold contraction; positivity,?_⟩
  rw [contraction,div_lt_one (by positivity)]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hs.2)]

theorem koebe_omitted (hs : s ∈ Ioo (0:ℝ) 1) (hz : z ∈ ball (0:ℂ) 1)
    (hn : koebeMap z / (contraction s:ℂ) ∉ koebeMap '' ball 0 1) :
    ∃ t ∈ Ico s 1, z = -(t:ℂ) := by
  have ha := (contraction_mem hs).1
  rw [koebe_image,Complex.div_ofReal_re,Complex.div_ofReal_im] at hn
  push Not at hn
  obtain ⟨t,ht,he,hr⟩ := koebe_real hz ((div_eq_zero_iff.mp hn.2).resolve_right ha.ne')
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  refine ⟨t,⟨?_,hu⟩,he⟩
  have hb := hn.1
  rw [hr,← mul_div_assoc] at hb
  have h₀ := hs.1
  have ht' : 0 < 1+t := by linarith
  have hd : contraction s ≤ 4*t/(1+t)^2 := by
    field_simp at hb ⊢
    linarith
  rw [contraction,div_le_div_iff₀ (by positivity) (by positivity)] at hd
  by_contra! hn
  have hst : 0 < 1-s*t := by nlinarith [mul_lt_mul_of_pos_left hu h₀,hs.2]
  linarith only [hd,mul_pos (sub_pos.mpr hn) hst]

end
end Grinshpan.Flow.Radial.Loewner

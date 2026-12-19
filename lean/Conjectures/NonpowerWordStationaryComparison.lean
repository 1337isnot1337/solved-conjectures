import Conjectures.NonpowerWordStationaryReference

/-! A comparison principle for the two laws in the Féray argument.
A relation on pairs of bounded tests replaces a measurable choice of
couplings. The same relation can enforce a bound for every possible
partial matching of the two input partitions. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def lazyTest (f : RankTest) : RankTest :=
  (2 : ℝ)⁻¹ • (f + splitMerge f)

theorem lazyTest_apply (f : RankTest) (x : RankSpace) :
    lazyTest f x = (f x + splitMerge f x) / 2 := by
  change (2 : ℝ)⁻¹ * (f x + splitMerge f x) = _
  ring

variable {μ ν : Measure RankSpace} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem lazy_integral (hm : ∀ᵐ x ∂μ, massPartition x) (hp : nextLaw μ = μ)
    (f g : RankTest) :
    (∫ x, (lazyTest f + g) x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  have he := nextLaw_integral hm f
  rw [hp] at he
  change (∫ x, lazyTest f x + g x ∂μ) = _
  rw [integral_add ((lazyTest f).integrable μ) (g.integrable μ)]
  simp only [lazyTest_apply,integral_div,integral_add (f.integrable μ)
    ((splitMerge f).integrable μ),← he]
  ring

theorem test_difference_le (hm : ∀ᵐ x ∂μ, massPartition x)
    (hn : ∀ᵐ y ∂ν, massPartition y) {f g : RankTest} {C : ℝ}
    (h : ∀ x y, massPartition x → massPartition y → f x - g y ≤ C) :
    (∫ x, f x ∂μ) - (∫ y, g y ∂ν) ≤ C := by
  rw [sub_le_iff_le_add]
  have hi := integral_add (μ := ν) (integrable_const C) (g.integrable ν)
  rw [integral_const,probReal_univ,one_smul] at hi
  rw [← hi]
  have he : (∫ y, (∫ x, f x ∂μ) ∂ν) = ∫ x, f x ∂μ := by
    rw [integral_const,probReal_univ,one_smul]
  refine he.ge.trans (integral_mono_ae (integrable_const _) ((integrable_const C).add
    (g.integrable ν)) ?_)
  filter_upwards [hn] with y hy
  change (∫ x, f x ∂μ) ≤ C + g y
  have hc := integral_const (μ := μ) (C + g y)
  rw [probReal_univ,one_smul] at hc
  exact (integral_mono_ae (f.integrable μ) (integrable_const _)
    (hm.mono fun x hx => sub_le_iff_le_add.mp (h x y hx hy))).trans_eq hc

theorem stationary_comparison (hm : ∀ᵐ x ∂μ, massPartition x)
    (hn : ∀ᵐ y ∂ν, massPartition y) (hp : nextLaw μ = μ) (hq : nextLaw ν = ν)
    (R : RankTest → RankTest → Prop) (h0 : R 0 0) {C : ℝ}
    (hb : ∀ f g, R f g → ∀ x y, massPartition x → massPartition y → f x - g y ≤ C)
    {A B : RankTest} (hstep : ∀ f g, R f g → R (lazyTest f + A) (lazyTest g + B)) :
    (∫ x, A x ∂μ) ≤ ∫ y, B y ∂ν := by
  let S : Set ℝ := {t | ∃ f g, R f g ∧ t = (∫ x, f x ∂μ) - ∫ y, g y ∂ν}
  have hs : S.Nonempty := ⟨_,0,0,h0,rfl⟩
  have hu : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨f,g,hfg,rfl⟩
    exact test_difference_le hm hn (hb f g hfg)
  have h : sSup S ≤ sSup S - ((∫ x, A x ∂μ) - ∫ y, B y ∂ν) := by
    apply csSup_le hs
    rintro _ ⟨f,g,hfg,rfl⟩
    have ht := le_csSup hu (show (∫ x, (lazyTest f + A) x ∂μ) -
      (∫ y, (lazyTest g + B) y ∂ν) ∈ S from ⟨_,_,hstep f g hfg,rfl⟩)
    rw [lazy_integral hm hp,lazy_integral hn hq] at ht
    linarith
  linarith


end
end FerayNonpower

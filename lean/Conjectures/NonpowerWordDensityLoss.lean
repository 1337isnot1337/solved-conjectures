import Conjectures.NonpowerWordMoveCoupling

/-! A direct squared-error identity for a stationary coupling. Equality
of the tilted output laws determines the mixed moment. No regularity
of the densities beyond bounded measurability is used. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

def densityEnergy (ρ : Measure RankSpace) (f : RankSpace → ℝ≥0∞) :=
  ∫ x, (f x).toReal * (f x).toReal ∂ρ

variable {ρ : Measure RankSpace} {J : Measure RankPair}
  {f g : RankSpace → ℝ≥0∞} {r : ℕ}

theorem density_cross (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, f x ≤ r) (bg : ∀ x, g x ≤ r)
    (ht : (J.withDensity (fun z => f z.1)).map Prod.snd = ρ.withDensity g) :
    (∫ z, (f z.1).toReal * (g z.2).toReal ∂J) = densityEnergy ρ g := by
  have hft : ∀ᵐ z ∂J, f z.1 < ⊤ :=
    Eventually.of_forall fun _ => (bf _).trans_lt (ENNReal.natCast_lt_top _)
  have hgt : ∀ᵐ x ∂ρ, g x < ⊤ :=
    Eventually.of_forall fun _ => (bg _).trans_lt (ENNReal.natCast_lt_top _)
  have he := congrArg (fun ν : Measure RankSpace => ∫ x, (g x).toReal ∂ν) ht
  rw [integral_map measurable_snd.aemeasurable hg.ennreal_toReal.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (f := fun z : RankPair => f z.1)
        (hf.comp measurable_fst) hft,
      integral_withDensity_eq_integral_toReal_smul hg hgt] at he
  exact he

theorem density_product [IsProbabilityMeasure J] {a b : RankPair → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (ba : ∀ z, a z ≤ r) (bb : ∀ z, b z ≤ r) :
    Integrable (fun z => (a z).toReal * (b z).toReal) J := by
  refine Integrable.of_bound (ha.ennreal_toReal.mul hb.ennreal_toReal).aestronglyMeasurable
    ((r : ℝ) * r) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  apply mul_le_mul _ _ ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  · simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (ba z)
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (bb z)

theorem density_loss [IsProbabilityMeasure J] (h1 : J.map Prod.fst = ρ)
    (h2 : J.map Prod.snd = ρ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, f x ≤ r) (bg : ∀ x, g x ≤ r)
    (ht : (J.withDensity (fun z => f z.1)).map Prod.snd = ρ.withDensity g) :
    densityEnergy ρ g ≤ densityEnergy ρ f ∧
      (densityEnergy ρ f ≤ densityEnergy ρ g → ∀ᵐ z ∂J, f z.1 = g z.2) := by
  let a := fun z : RankPair => f z.1
  let b := fun z : RankPair => g z.2
  have ha : Measurable a := hf.comp measurable_fst
  have hb : Measurable b := hg.comp measurable_snd
  have ba : ∀ z, a z ≤ r := fun _ => bf _
  have bb : ∀ z, b z ≤ r := fun _ => bg _
  have ia := density_product (J := J) ha ha ba ba
  have ib := density_product (J := J) hb hb bb bb
  have iab := density_product (J := J) ha hb ba bb
  have ea : (∫ z, (a z).toReal * (a z).toReal ∂J) = densityEnergy ρ f := by
    rw [densityEnergy,← h1,integral_map (f := fun x => (f x).toReal * (f x).toReal) measurable_fst.aemeasurable
      (hf.ennreal_toReal.mul hf.ennreal_toReal).aestronglyMeasurable]
  have eb : (∫ z, (b z).toReal * (b z).toReal ∂J) = densityEnergy ρ g := by
    rw [densityEnergy,← h2,integral_map (f := fun x => (g x).toReal * (g x).toReal) measurable_snd.aemeasurable
      (hg.ennreal_toReal.mul hg.ennreal_toReal).aestronglyMeasurable]
  let L := fun z => (a z).toReal * (a z).toReal + (b z).toReal * (b z).toReal -
    2 * ((a z).toReal * (b z).toReal)
  have hn (z) : 0 ≤ L z := by unfold L; nlinarith [sq_nonneg ((a z).toReal - (b z).toReal)]
  have ec : (∫ z, (a z).toReal * (b z).toReal ∂J) = densityEnergy ρ g :=
    density_cross hf hg bf bg ht
  have hi : Integrable L J := (ia.add ib).sub (iab.const_mul 2)
  have he : (∫ z, L z ∂J) = densityEnergy ρ f - densityEnergy ρ g := by
    unfold L
    rw [integral_sub (f := fun z => (a z).toReal * (a z).toReal + (b z).toReal * (b z).toReal)
      (ia.add ib) (iab.const_mul 2),integral_add ia ib,integral_const_mul,
      ea,eb,ec]
    ring
  have hp : 0 ≤ densityEnergy ρ f - densityEnergy ρ g := he ▸ integral_nonneg hn
  refine ⟨sub_nonneg.mp hp,fun hl => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp (he.trans (by linarith))
  filter_upwards [hz] with z hz
  change L z = 0 at hz
  unfold L at hz
  have eq : (a z).toReal = (b z).toReal := by nlinarith
  exact (ENNReal.toReal_eq_toReal_iff' ((ba z).trans_lt (ENNReal.natCast_lt_top _)).ne
    ((bb z).trans_lt (ENNReal.natCast_lt_top _)).ne).mp eq

end
end FerayNonpower

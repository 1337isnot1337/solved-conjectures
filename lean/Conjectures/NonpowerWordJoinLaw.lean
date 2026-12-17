import Conjectures.NonpowerWordJoinedFraction

/-! At any depth the joined sequence is a fresh independent sequence
with the same modified coordinate inserted. This gives a probability
bound independent of the depth and transfers arbitrary measurable tests. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

def joinAt (k : ℕ) (u : RankSpace) (i : ℕ) :=
  if i = k then joinedFraction (u k,u (k+1)) else u (afterSplice k i)

theorem measurable_joinAt (k : ℕ) : Measurable (joinAt k) := by
  apply Measurable.of_eval
  intro i
  unfold joinAt
  by_cases he : i = k
  · simp only [ite_eq_left he]
    exact measurable_joined.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  simp only [ite_eq_right he]
  exact measurable_pi_apply _

theorem joinAt_tendsto (u : RankSpace) : Tendsto (fun k => joinAt k u) atTop (𝓝 u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  rw [joinAt,ite_eq_right hk.ne,afterSplice,ite_eq_left hk]

theorem joinAt_insert (k : ℕ) (a b : ℝ) (u : RankSpace) :
    joinAt k (insertFraction k (a,insertFraction k (b,u))) =
      insertFraction k (joinedFraction (a,b),u) := by
  funext i
  rcases lt_trichotomy i k with h|rfl|h
  · simp [joinAt,insertFraction,afterSplice,beforeSplice,h,h.ne]
  · simp [joinAt,insertFraction,beforeSplice]
  · have hne : i+1 ≠ k := by omega
    simp [joinAt,insertFraction,afterSplice,beforeSplice,h.ne',hne,not_lt.mpr h.le,
      show ¬ i+1 < k by omega]

theorem joinAt_law (k : ℕ) :
    fractionLaw.map (joinAt k) = (joinedLaw.prod fractionLaw).map (insertFraction k) := by
  let τ := unitUniform.prod unitUniform
  let p := fun z : (ℝ × ℝ) × RankSpace =>
    insertFraction k (z.1.1,insertFraction k (z.1.2,z.2))
  have hp : Measurable p := (measurable_splice k).comp
    ((measurable_fst.fst).prodMk ((measurable_splice k).comp
      (measurable_fst.snd.prodMk measurable_snd)))
  have he : (τ.prod fractionLaw).map p = fractionLaw := by
    have h1 := Measure.map_prod_map unitUniform (unitUniform.prod fractionLaw)
      measurable_id (measurable_splice k)
    rw [Measure.map_id,splice_law,← Measure.prodAssoc_prod,
      Measure.map_map (measurable_id.prodMap (measurable_splice k))
        MeasurableEquiv.prodAssoc.measurable] at h1
    have h2 := splice_law k
    rw [h1,Measure.map_map (measurable_splice k)
      ((measurable_id.prodMap (measurable_splice k)).comp
        MeasurableEquiv.prodAssoc.measurable)] at h2
    exact h2
  have h3 := Measure.map_prod_map τ fractionLaw measurable_joined measurable_id
  rw [Measure.map_id] at h3
  conv_lhs => rw [← he]
  rw [Measure.map_map (measurable_joinAt k) hp,show joinedLaw.prod fractionLaw = _ from h3,
    Measure.map_map (measurable_splice k) (measurable_joined.prodMap measurable_id)]
  apply congrArg (fun f => (τ.prod fractionLaw).map f)
  funext z
  exact joinAt_insert k _ _ _

theorem joinAt_small : SmallPreimages fractionLaw joinAt := by
  intro ε he
  obtain ⟨δ,hδ,h⟩ := joined_small he
  refine ⟨δ,hδ,fun s hs hμ k => ?_⟩
  rw [← Measure.map_apply (measurable_joinAt k) hs,joinAt_law,
    Measure.map_apply (measurable_splice k) hs]
  apply h
  rwa [← Measure.map_apply (measurable_splice k) hs,splice_law]

theorem joinAt_transfer {a b : RankSpace → ℝ≥0∞} (hb : Measurable b)
    (h : ∀ᵐ u ∂fractionLaw, ∀ k, a u = b (joinAt k u)) : a =ᵐ[fractionLaw] b :=
  tail_transfer joinAt_small (Eventually.of_forall joinAt_tendsto) hb h

end
end FerayNonpower

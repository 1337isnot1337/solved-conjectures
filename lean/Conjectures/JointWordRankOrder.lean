import Conjectures.JointWordRankSum

/-! The ranking map on countable probability weights is measurable
and produces a full unit partition. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

theorem sorted_unit (hx : GoodMass x) : massPartition (rankAt x) := by
  have hn := rankAt_nonneg hx.2.summable hx.1
  refine ⟨hn,?_,rank_sum hx.2.summable hx.1 (f := id) rfl hx.2⟩
  intro i j hij
  rcases (hn j).eq_or_lt with he | he
  · exact he.ge.trans (hn i)
  obtain ⟨n,_,hr⟩ := rankAt_view hx.2.summable hx.1 _ he
  exact (hr i).mpr (hij.trans_lt ((hr j).mp le_rfl))

theorem measurable_order {T : Type} [MeasurableSpace T] {X : T → RankSpace}
    (hm : ∀ i, Measurable (fun t => X t i)) (hx : ∀ t, GoodMass (X t)) :
    Measurable (fun t => rankAt (X t)) := by
  refine measurable_pi_iff.mpr fun k => measurable_of_Ici fun u => ?_
  by_cases hu : 0 < u
  · have he : (fun t => rankAt (X t) k) ⁻¹' Set.Ici u =
        {t | (k : ℝ) < levelProfile (X t) u} := by
      ext t
      obtain ⟨n,hn,hr⟩ := rankAt_view (hx t).2.summable (hx t).1 u hu
      exact (hr k).trans (by rw [Set.mem_ofPred_eq,hn,Nat.cast_lt])
    rw [he]
    refine measurableSet_lt measurable_const (Measurable.tsum fun i => ?_)
    exact Measurable.ite (measurableSet_le measurable_const (hm i)) measurable_const measurable_const
  have he : (fun t => rankAt (X t) k) ⁻¹' Set.Ici u = Set.univ := by
    exact Set.eq_univ_of_forall fun t => (le_of_not_gt hu).trans ((sorted_unit (hx t)).1 k)
  rw [he]
  exact MeasurableSet.univ

end
end FerayNonpower.Joint

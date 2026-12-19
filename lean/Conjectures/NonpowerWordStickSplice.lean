import Conjectures.NonpowerWordTailEvents

/-! Inserting a fresh uniform fraction at a deterministic location
preserves the infinite product law. Check arbitrary finite cylinders. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

abbrev fractionLaw := Measure.infinitePi (fun _ : ℕ => unitUniform)

def beforeSplice (k i : ℕ) := if i < k then i else i-1

def afterSplice (k j : ℕ) := if j < k then j else j+1

def insertFraction (k : ℕ) (z : ℝ × RankSpace) (i : ℕ) :=
  if i = k then z.1 else z.2 (beforeSplice k i)

theorem after_before {i k : ℕ} (hi : i ≠ k) : afterSplice k (beforeSplice k i) = i := by
  unfold afterSplice beforeSplice
  split_ifs <;> omega

theorem measurable_splice (k : ℕ) : Measurable (insertFraction k) := by
  apply Measurable.of_eval
  intro i
  unfold insertFraction
  by_cases he : i = k
  · simp only [ite_eq_left he]
    exact measurable_fst
  simp only [ite_eq_right he]
  exact (measurable_pi_apply _).comp measurable_snd

theorem splice_box (k : ℕ) (s : Finset ℕ) (t : ℕ → Set ℝ) :
    insertFraction k ⁻¹' Set.pi (s : Set ℕ) t =
      (if k ∈ s then t k else Set.univ) ×ˢ
        Set.pi (↑((s.erase k).image (beforeSplice k)) : Set ℕ) (fun j => t (afterSplice k j)) := by
  ext z
  simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,mem_coe]
  constructor
  · intro h
    constructor
    · split
      · rename_i hk
        simpa [insertFraction] using h k hk
      exact Set.mem_univ _
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hne,hs⟩ := mem_erase.mp hi
    rw [after_before hne]
    simpa only [insertFraction,ite_eq_right hne] using h i hs
  · rintro ⟨ha,hb⟩ i hi
    by_cases h : i = k
    · subst i
      rw [ite_eq_left hi] at ha
      rw [insertFraction,ite_eq_left rfl]
      exact ha
    rw [insertFraction,ite_eq_right h]
    simpa only [after_before h] using hb _ (mem_image_of_mem (beforeSplice k)
      (mem_erase.mpr ⟨h,hi⟩))

theorem splice_law (k : ℕ) :
    (unitUniform.prod fractionLaw).map (insertFraction k) = fractionLaw := by
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_splice _) (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i)),splice_box,Measure.prod_prod]
  have hin : Set.InjOn (beforeSplice k) ↑(s.erase k) := by
    intro i hi j hj he
    rw [← after_before (mem_erase.mp hi).1,← after_before (mem_erase.mp hj).1,he]
  rw [fractionLaw,Measure.infinitePi_pi _ (fun j _ => ht _),prod_image hin]
  have hh : (∏ i ∈ s.erase k, unitUniform (t (afterSplice k (beforeSplice k i)))) =
      ∏ i ∈ s.erase k, unitUniform (t i) := by
    exact prod_congr rfl fun i hi => by rw [after_before (mem_erase.mp hi).1]
  rw [hh]
  split
  · rename_i hk
    exact mul_prod_erase _ (fun i => unitUniform (t i)) hk
  rename_i hk
  rw [measure_univ,one_mul,erase_eq_of_notMem hk]

end
end FerayNonpower

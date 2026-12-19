import Conjectures.JointWordTrace

/-! For an ordered pair of slots use the usual merger, or split on a
repeat hit using an independent real fraction and residue. A bijection
puts the new slot back in the common space. Vacant slots have mass zero. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P G : Type} [Fintype G] [AddCommGroup G]

abbrev SlotState (P G : Type) := (P → ℝ) × (P → G)
abbrev SlotTest (P G : Type) := SlotState P G → ℝ

def GoodMass (x : P → ℝ) := (∀ i, 0 ≤ x i) ∧ HasSum x 1

variable (e : Option P ≃ P) (p : P × P)

def play (z : SlotState P G) (u : ℝ) (a : G) : SlotState P G :=
  if p.1 = p.2 then (branch p.1 (u * z.1 p.1) z.1 ∘ e.symm,branch p.1 a z.2 ∘ e.symm)
  else (pool p.1 p.2 z.1,pool p.1 p.2 z.2)

def afterPlay (F : SlotTest P G) (z : SlotState P G) (u : ℝ) : ℝ :=
  uniformMean fun a => F (play e p z u a)

theorem fraction_mass {x : P → ℝ} (hx : ∀ i, 0 ≤ x i) (i : P) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : u * x i ∈ Set.Icc 0 (x i) :=
  ⟨mul_nonneg hu.1 (hx _),mul_le_of_le_one_left (hx _) hu.2⟩

omit [Fintype G] in
theorem good_play (z : SlotState P G) (hz : GoodMass z.1) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (a : G) :
    GoodMass (play e p z u a).1 := by
  unfold play
  split
  · have ht := fraction_mass hz.1 p.1 hu
    refine ⟨fun i => ?_,e.symm.hasSum_iff.mpr (branch_total hz.2 _ _)⟩
    change 0 ≤ branch p.1 (u * z.1 p.1) z.1 (e.symm i)
    cases e.symm i with
    | none => exact ht.1
    | some t =>
      by_cases h : t = p.1
      · simpa [h,branch,spike] using ht.2
      simpa [h,branch,spike] using hz.1 t
  · next h =>
    refine ⟨fun i => ?_,pool_total hz.2 h⟩
    change 0 ≤ pool p.1 p.2 z.1 i
    unfold pool
    split
    · exact add_nonneg (hz.1 _) (hz.1 _)
    split
    · exact le_rfl
    exact hz.1 _

variable {Ω : Type} [Fintype Ω] (T : Trace P Ω G)

def Trace.eval (F : SlotTest P G) := uniformMean fun w => F (T.x,T.X w)

def PotentialBound (F : SlotTest P G) (b : ℝ → ℝ) (C : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (R : Trace P A G),
    R.eval F ≤ b R.seed + C * (1 - R.mass)

variable [Nonempty Ω] {F : SlotTest P G} {b : ℝ → ℝ} {C : ℝ}

theorem PotentialBound.after (h : PotentialBound F b C) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    T.eval (fun z => afterPlay e p F z u) ≤
      b T.seed + C * (1 - (T.mass + gain T.x T.S p.1 p.2)) := by
  by_cases he : p.1 = p.2
  · have ha := fraction_mass T.nonneg p.1 hu
    have hh := h ((T.split p.1 _ ha).relabel e)
    rw [Trace.relabel_mass,Trace.split_mass,Trace.eval,mean_product] at hh
    have hz : gain T.x T.S p.1 p.2 = 0 := by
      rw [he,gain]
      by_cases ht : p.2 ∈ T.S <;> simp [ht]
    rw [hz,add_zero,Trace.eval]
    simp only [afterPlay,play,ite_eq_left he]
    exact hh
  · have hh := h (T.merge he)
    rw [Trace.merge_mass] at hh
    simp only [Trace.eval,afterPlay,play,ite_eq_right he,mean_const]
    exact hh

end
end FerayNonpower.Joint

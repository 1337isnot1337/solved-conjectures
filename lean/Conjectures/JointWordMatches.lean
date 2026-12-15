import Conjectures.JointWordWeightLimits

/-! Matching the labelled slots. Only a slot of positive limiting mass
needs an eventual residue. The countable sums will be weighted by both
hit masses, so an endpoint of limiting mass zero needs no transition
comparison. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P G : Type} {Z : ℕ → SlotState P G} {z : SlotState P G}

structure Matches (Z : ℕ → SlotState P G) (z : SlotState P G) : Prop where
  good : ∀ n, GoodMass (Z n).1
  limit : GoodMass z.1
  masses : ∀ i, Tendsto (fun n => (Z n).1 i) atTop (𝓝 (z.1 i))
  marks : ∀ i, 0 < z.1 i → ∀ᶠ n in atTop, (Z n).2 i = z.2 i

theorem static_match (hz : GoodMass z.1) : Matches (fun _ => z) z :=
  ⟨fun _ => hz,hz,fun _ => tendsto_const_nhds,fun _ _ => Eventually.of_forall fun _ => rfl⟩

theorem Matches.along (h : Matches Z z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Matches (Z ∘ φ) z :=
  ⟨fun _ => h.good _,h.limit,fun i => (h.masses i).comp hφ,
    fun i hi => hφ.eventually (h.marks i hi)⟩

variable [AddCommGroup G] (e : Option P ≃ P) (p : P × P)
    {u : ℝ} {v : ℕ → ℝ} (a : G)

theorem Matches.play (h : Matches Z z) (h₁ : 0 < z.1 p.1) (h₂ : 0 < z.1 p.2)
    (hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hc : Tendsto v atTop (𝓝 u)) :
    Matches (fun n => Joint.play e p (Z n) (v n) a) (Joint.play e p z u a) := by
  refine ⟨fun n => good_play e p _ (h.good n) (hv n) a,good_play e p _ h.limit hu a,?_,?_⟩
  · intro t
    by_cases hh : p.1 = p.2
    · simp only [Joint.play,ite_eq_left hh,Function.comp_apply]
      cases e.symm t with
      | none => exact hc.mul (h.masses _)
      | some i =>
        by_cases hi : i = p.1
        · simp only [branch,spike,ite_eq_left hi]
          exact (h.masses _).sub (hc.mul (h.masses _))
        simp only [branch,spike,ite_eq_right hi,sub_zero]
        exact h.masses _
    simp only [Joint.play,ite_eq_right hh]
    by_cases hi : t = p.1
    · simp only [pool,ite_eq_left hi]
      exact (h.masses _).add (h.masses _)
    by_cases hj : t = p.2
    · simp only [pool,ite_eq_right hi,ite_eq_left hj]
      exact tendsto_const_nhds
    simp only [pool,ite_eq_right hi,ite_eq_right hj]
    exact h.masses _
  · intro t ht
    by_cases hh : p.1 = p.2
    · simp only [Joint.play,ite_eq_left hh,Function.comp_apply] at ht ⊢
      cases hj : e.symm t with
      | none => exact Eventually.of_forall fun _ => rfl
      | some i =>
        rw [hj] at ht
        by_cases hi : i = p.1
        · subst i
          filter_upwards [h.marks _ h₁] with n hn
          simp only [branch,hn]
        simp only [branch,spike,ite_eq_right hi,sub_zero] at ht ⊢
        exact h.marks _ ht
    simp only [Joint.play,ite_eq_right hh] at ht ⊢
    by_cases hi : t = p.1
    · filter_upwards [h.marks _ h₁,h.marks _ h₂] with n hn hm
      simp only [pool,ite_eq_left hi,hn,hm]
    by_cases hj : t = p.2
    · simp only [pool,ite_eq_right hi,ite_eq_left hj,lt_self_iff_false] at ht
    simp only [pool,ite_eq_right hi,ite_eq_right hj] at ht ⊢
    exact h.marks _ ht

end
end FerayNonpower.Joint

import Conjectures.JointWordActualSteps

/-! Move one endpoint of a transposition within a connected region.
Two outside vertices still lie on the same resulting cycle exactly in
the same cases, even if one is the other endpoint. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {m N : ℕ} {R : Perm (Fin (N+1))} {x u y p t : Fin (N+1)}

def LinkedOn (R : Perm (Fin (N+1))) (S : Set (Fin (N+1))) : Prop :=
  ∀ A : Perm (Fin (N+1)), (∀ z ∈ S, A z = R z) →
    ∀ a ∈ S, ∀ b ∈ S, A.SameCycle a b

variable {S : Set (Fin (N+1))}

theorem moving_count (hr : LinkedOn R S) (hx : x ∈ S) (hu : u ∈ S) (hy : y ∉ S) :
    cycleCount (R * swap x y) = cycleCount (R * swap u y) := by
  have e := hr R (fun _ _ => rfl) x hx u hu
  have hxy : x ≠ y := ne_of_mem_of_not_mem hx hy
  have huy : u ≠ y := ne_of_mem_of_not_mem hu hy
  by_cases h : R.SameCycle x y
  · rw [cycle_split hxy h, cycle_split huy (e.symm.trans h)]
  · exact Nat.add_right_cancel ((cycle_merge h).trans (cycle_merge (fun a => h (e.trans a))).symm)

theorem moving_probe (hr : LinkedOn R S) (hx : x ∈ S) (hu : u ∈ S)
    (hy : y ∉ S) (hp : p ∉ S) (ht : t ∉ S) :
    (R * swap x y).SameCycle p t ↔ (R * swap u y).SameCycle p t := by
  have fix (a) (ha : a ∈ S) : swap p t a = a :=
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hp) (ne_of_mem_of_not_mem ha ht)
  have hsy : swap p t y ∉ S := by
    intro h
    have he := fix _ h
    rw [swap_apply_self] at he
    exact hy (he.symm ▸ h)
  have hl : LinkedOn (R * swap p t) S := by
    intro A ha
    apply hr A
    intro z hz
    rw [ha z hz,mul_apply,fix z hz]
  have back (a) (ha : a ∈ S) :
      R * swap p t * swap a (swap p t y) = R * swap a y * swap p t := by
    rw [mul_assoc,Equiv.mul_swap_eq_swap_mul,fix a ha,swap_apply_self,← mul_assoc]
  apply same_of_counts (moving_count hr hx hu hy)
  rw [← back x hx,← back u hu]
  exact moving_count hl hx hu hsy

theorem cut_side (hxy : x ≠ y) (h : R.SameCycle x y) :
    (R * swap x y).SameCycle p x ↔
      R.SameCycle p x ∧ ¬ (R * swap x y).SameCycle p y := by
  have hs := split_separation hxy h
  have he := merged_union hs p
  rw [mul_assoc,swap_mul_self,mul_one] at he
  constructor
  · intro a
    exact ⟨(he.mpr (Or.inl a.symm)).symm,fun b => hs (a.symm.trans b)⟩
  · rintro ⟨ha,hb⟩
    exact ((he.mp ha.symm).resolve_right (fun e => hb e.symm)).symm

theorem moving_incoming (hr : LinkedOn R S) (hx : x ∈ S) (hu : u ∈ S)
    (hy : y ∉ S) (hp : p ∉ S) :
    (R * swap x y).SameCycle p (R y) ↔ (R * swap u y).SameCycle p (R y) := by
  have atStart (a) : (R * swap a y).SameCycle p (R y) ↔ (R * swap a y).SameCycle p a := by
    simpa only [mul_apply,swap_apply_left] using
      (sameCycle_apply_right (f := R * swap a y) (x := p) (y := a))
  rw [atStart x,atStart u]
  have e := hr R (fun _ _ => rfl) x hx u hu
  have he := moving_probe hr hx hu hy hp hy
  by_cases h : R.SameCycle x y
  · rw [cut_side (ne_of_mem_of_not_mem hx hy) h,
      cut_side (ne_of_mem_of_not_mem hu hy) (e.symm.trans h),he]
    exact and_congr_left' ⟨fun a => a.trans e, fun a => a.trans e.symm⟩
  · have h1 := merged_pair h
    have h2 := merged_pair (show ¬ R.SameCycle u y from fun a => h (e.trans a))
    exact ⟨fun a => (he.mp (a.trans h1)).trans h2.symm,
      fun a => (he.mpr (a.trans h2)).trans h1.symm⟩


end
end FerayNonpower.Joint

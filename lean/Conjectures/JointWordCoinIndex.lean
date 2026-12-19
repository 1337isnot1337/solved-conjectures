import Conjectures.JointWordPairDraw

/-! Sampling after a split can be performed by independently choosing
the child for each probe on the parent. A merger only moves an index. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P Q : Type} {k : ℕ} {x : P → ℝ} {y : Q → ℝ} {M : ℝ}

def toss (u : ℝ) (b : Bool) := if b then u else 1-u

theorem good_toss {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : GoodMass (toss u) := by
  constructor
  · rintro (_|_)
    · exact sub_nonneg.mpr hu.2
    · exact hu.1
  · have h := hasSum_fintype (toss u)
    rw [Fintype.sum_bool] at h
    simpa [toss] using h

theorem move_merge (hx : GoodMass x) {i j : P} (h : i ≠ j) :
    DrawMap x (pool i j x) (joinedSlot i j) := by
  intro F B hf
  let A := x j * F i
  have h₁ : HasSum (spike i A) A := hasSum_ite_eq _ _
  have h₂ : HasSum (spike j A) A := hasSum_ite_eq _ _
  have hs := ((weight_sum hx (H := fun t => F (joinedSlot i j t)) (fun _ => hf _)).add h₁).sub h₂
  rw [add_sub_cancel_right] at hs
  symm
  apply HasSum.tsum_eq
  refine hs.congr_fun fun t => ?_
  by_cases hi : t = i
  · simp [hi,joinedSlot,pool,spike,h,A,add_mul]
  by_cases hj : t = j
  · simp [hj,joinedSlot,pool,spike,h.symm,A]
  simp [hi,hj,joinedSlot,pool,spike]

def coinIndex (i : P) (v : P × Bool) : Option P :=
  if v.1 = i ∧ v.2 then none else some v.1

theorem move_split (hx : GoodMass x) (i : P) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    DrawMap (paired x (toss u)) (branch i (u * x i) x) (coinIndex i) := by
  intro F B hf
  rw [weight_pair hx (good_toss hu) (fun _ => hf _)]
  let g := fun k => weightMean (toss u) fun b => F (coinIndex i (k,b))
  let A := u * x i * F none
  let D := fun t => branch i (u * x i) x t * F t - spike none A t
  have dg (k) : D (some k) = x k * g k - spike i A k := by
    by_cases h : k = i
    · simp [h,D,A,g,branch,spike,weightMean,coinIndex,toss]
      ring
    simp [h,D,g,branch,spike,weightMean,coinIndex,toss]
    left
    ring
  have hs : HasSum (spike i A) A := hasSum_ite_eq _ _
  have ht : HasSum D (weightMean x g - A) := by
    have hz (v : Option P) (hv : v ∉ Set.range some) : D v = 0 := by
      cases v with
      | none => simp [D,branch,spike,A]
      | some t => exact (hv ⟨t,rfl⟩).elim
    apply (Option.some_injective P).hasSum_iff hz |>.mp
    exact ((weight_sum hx (H := g) (fun k => weight_bound (good_toss hu)
      (H := fun b => F (coinIndex i (k,b))) (fun _ => hf _))).sub hs).congr_fun dg
  have h₀ : HasSum (spike (none : Option P) A) A := by
    have he : spike (none : Option P) A = fun t => if t = none then A else 0 := by
      funext t
      cases t <;> simp [spike]
    rw [he]
    exact hasSum_ite_eq _ _
  have he := ht.add h₀
  simp only [D,sub_add_cancel] at he
  exact he.tsum_eq.symm


end
end FerayNonpower.Joint

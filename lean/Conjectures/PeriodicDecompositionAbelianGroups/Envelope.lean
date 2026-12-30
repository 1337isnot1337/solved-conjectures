import Conjectures.PeriodicDecompositionAbelianGroups.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Upper envelopes

`up h` is the upper envelope `h^*` of a bounded function `h`, and `-up (-h)` is the lower envelope.
`up_solution` is the argument of part (iv) of Lemma 4 of the written proof, in the form that is
also used for the theorem of Gottschalk and Hedlund in Proposition 11.
-/

open Filter Topology Set

namespace PeriodicDecompositionAbelianGroups

universe u

variable {X : Type*} [TopologicalSpace X]

/-- The upper envelope `x ↦ inf_W sup_W h`, where `W` runs over the neighbourhoods of `x`. -/
noncomputable def up (h : X → ℝ) (x : X) : ℝ := sInf {c | ∀ᶠ y in 𝓝 x, h y ≤ c}

section

variable {h : X → ℝ}

lemma up_bddBelow (hb : Bdd h) (x : X) : BddBelow {c | ∀ᶠ y in 𝓝 x, h y ≤ c} := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨-C, fun c hc => ?_⟩
  exact (abs_le.1 (hC x)).1.trans hc.self_of_nhds

lemma up_nonempty (hb : Bdd h) (x : X) : {c | ∀ᶠ y in 𝓝 x, h y ≤ c}.Nonempty := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, Eventually.of_forall fun y => (abs_le.1 (hC y)).2⟩

lemma up_le (hb : Bdd h) {x : X} {c : ℝ} (hc : ∀ᶠ y in 𝓝 x, h y ≤ c) : up h x ≤ c :=
  csInf_le (up_bddBelow hb x) hc

lemma le_up (hb : Bdd h) (x : X) : h x ≤ up h x :=
  le_csInf (up_nonempty hb x) fun _ hc => hc.self_of_nhds

lemma eventually_le_of_up_lt (hb : Bdd h) {x : X} {c : ℝ} (hc : up h x < c) :
    ∀ᶠ y in 𝓝 x, h y ≤ c := by
  obtain ⟨d, hd, hdc⟩ := exists_lt_of_csInf_lt (up_nonempty hb x) hc
  exact hd.mono fun y hy => hy.trans hdc.le

lemma up_usc (hb : Bdd h) : UpperSemicontinuous (up h) := by
  intro x c hc
  obtain ⟨d, hd, hdc⟩ := exists_lt_of_csInf_lt (up_nonempty hb x) hc
  exact (eventually_eventually_nhds.2 hd).mono fun y hy => (up_le hb hy).trans_lt hdc

lemma up_bdd (hb : Bdd h) : Bdd (up h) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun x => abs_le.2 ⟨(abs_le.1 (hC x)).1.trans (le_up ⟨C, hC⟩ x), ?_⟩⟩
  exact up_le ⟨C, hC⟩ (Eventually.of_forall fun y => (abs_le.1 (hC y)).2)

/-- The oscillation `h^* - h_*`. -/
noncomputable def osc (h : X → ℝ) (x : X) : ℝ := up h x + up (-h) x

lemma osc_usc (hb : Bdd h) : UpperSemicontinuous (osc h) := (up_usc hb).add (up_usc hb.neg)

lemma continuousAt_up (hb : Bdd h) {x : X} (hx : ∀ᶠ y in 𝓝 x, osc h y = osc h x) :
    ContinuousAt (up h) x := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.2 ⟨fun c hc => ?_, up_usc hb x⟩
  have h1 : up (-h) x < osc h x - c := by unfold osc; linarith
  filter_upwards [hx, up_usc hb.neg x _ h1] with y h2 h3
  have h4 : up h y + up (-h) y = osc h x := h2
  linarith

end

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

lemma tendsto_add_right (x b : A) : Tendsto (fun y => y + b) (𝓝 x) (𝓝 (x + b)) :=
  (continuous_id.add continuous_const).tendsto x

lemma up_shift_le {h v : A → ℝ} (hb : Bdd h) {x b : A} (hv : ContinuousAt v x)
    (hs : ∀ᶠ y in 𝓝 x, h (y + b) = h y + v y) : up h (x + b) ≤ up h x + v x := by
  refine le_of_forall_pos_le_add fun ε hε => up_le hb ?_
  have h1 := eventually_le_of_up_lt hb (show up h x < up h x + ε / 2 by linarith)
  have h2 : ∀ᶠ y in 𝓝 x, v y < v x + ε / 2 := hv.eventually_lt_const (by linarith)
  have h3 : ∀ᶠ y in 𝓝 x, h (y + b) ≤ up h x + v x + ε := by
    filter_upwards [hs, h1, h2] with y a1 a2 a3; linarith
  have h4 : Tendsto (fun y => y + -b) (𝓝 (x + b)) (𝓝 x) := by
    simpa using tendsto_add_right (x + b) (-b)
  filter_upwards [h4.eventually h3] with y hy
  simpa using hy

/-- The upper envelope commutes with translations and with the addition of functions that are
continuous at the point. -/
lemma up_shift {h v : A → ℝ} (hb : Bdd h) {x b : A} (hv : ContinuousAt v x)
    (hs : ∀ᶠ y in 𝓝 x, h (y + b) = h y + v y) : up h (x + b) = up h x + v x := by
  refine le_antisymm (up_shift_le hb hv hs) ?_
  have h4 : Tendsto (fun y => y + -b) (𝓝 (x + b)) (𝓝 x) := by
    simpa using tendsto_add_right (x + b) (-b)
  have := up_shift_le (h := h) (v := fun y => -v (y + -b)) (x := x + b) (b := -b) hb
    (by
      have h5 : ContinuousAt v (x + b + -b) := by simpa using hv
      exact (ContinuousAt.comp (f := fun y => y + -b) (g := v) h5
        (continuous_id.add continuous_const).continuousAt).neg)
    (by
      filter_upwards [h4.eventually hs] with y hy
      rw [neg_add_cancel_right] at hy
      rw [hy]; ring)
  simp only [add_neg_cancel_right] at this
  linarith

lemma osc_shift {h v : A → ℝ} (hb : Bdd h) {x b : A} (hv : ContinuousAt v x)
    (hs : ∀ᶠ y in 𝓝 x, h (y + b) = h y + v y) : osc h (x + b) = osc h x := by
  have h1 := up_shift hb hv hs
  have h2 := up_shift (h := -h) (v := -v) hb.neg hv.neg
    (hs.mono fun y hy => by simp only [Pi.neg_apply]; rw [hy]; ring)
  unfold osc
  rw [h1, h2, Pi.neg_apply]; ring

/-- A function that is upper semicontinuous and has all periods in `L` has all periods in the
closure of `L`. -/
lemma periods_closure_of_usc {ω : A → ℝ} (hω : UpperSemicontinuous ω) (L : AddSubgroup A)
    (hL : L ≤ periods ω) : L.topologicalClosure ≤ periods ω := by
  have key : ∀ d ∈ L.topologicalClosure, ∀ x, ω x ≤ ω (x + d) := by
    intro d hd x
    have hcl : IsClosed {d | ω x ≤ ω (x + d)} :=
      (upperSemicontinuous_iff_isClosed_preimage.1 hω (ω x)).preimage
        (continuous_const.add continuous_id)
    exact closure_minimal (fun e he => (hL he x).ge) hcl hd
  intro d hd x
  refine le_antisymm ?_ (key d hd x)
  simpa using key (-d) (neg_mem hd) (x + d)

/-- Continuous functions have closed period groups. -/
lemma periods_closure {f : A → ℝ} (hf : Continuous f) (L : AddSubgroup A) (hL : L ≤ periods f) :
    L.topologicalClosure ≤ periods f := periods_closure_of_usc hf.upperSemicontinuous L hL

/-- If `h` is a bounded `a`-periodic solution of `h (x + b) - h x = v x` with a continuous `v`, and
the closure of the group generated by `a` and `b` is open, then the upper envelope of `h` is a
bounded continuous solution with period `a`. -/
theorem up_solution {h v : A → ℝ} (hb : Bdd h) {a b : A} (ha : Per a h) (hv : Continuous v)
    (hs : ∀ x, h (x + b) = h x + v x)
    (ho : IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A)) :
    BC (up h) ∧ Per a (up h) ∧ ∀ x, up h (x + b) = up h x + v x := by
  have hL : (AddSubgroup.closure {a, b}) ≤ periods (osc h) := by
    rw [AddSubgroup.closure_le]
    rintro d (rfl | rfl)
    · intro x
      exact osc_shift (v := 0) hb continuousAt_const (Eventually.of_forall fun y => by simp [ha y])
    · intro x
      exact osc_shift hb hv.continuousAt (Eventually.of_forall hs)
  have hH := periods_closure_of_usc (osc_usc hb) _ hL
  refine ⟨⟨continuous_iff_continuousAt.2 fun x => continuousAt_up hb ?_, up_bdd hb⟩, fun x => ?_,
    fun x => up_shift hb hv.continuousAt (Eventually.of_forall hs)⟩
  · have h1 : Tendsto (fun y => -x + y) (𝓝 x) (𝓝 0) := by
      have h2 : Continuous fun y : A => -x + y := by fun_prop
      simpa using h2.tendsto x
    filter_upwards [h1.eventually (ho.mem_nhds (zero_mem _))] with y hy
    simpa using hH hy x
  · simpa using up_shift (v := 0) hb continuousAt_const
      (Eventually.of_forall fun y => by simp [ha y])

end PeriodicDecompositionAbelianGroups

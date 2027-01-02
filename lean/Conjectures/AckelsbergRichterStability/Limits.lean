import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.UnitInterval
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith

/-!
# Two-index limits

The proof uses limits in an inner index followed by limits in an outer index.  Both are taken
along ultrafilters: `bilim` is the ultrafilter on pairs `(i, s)` for which a property holds if it
holds for most `i` and, given `i`, for most `s`.  Every bounded quantity then converges, and every
finite choice stabilizes.
-/

namespace AckelsbergRichterStability

open Filter Topology

/-- A nonprincipal ultrafilter on the natural numbers. -/
noncomputable abbrev nu : Ultrafilter ℕ := hyperfilter ℕ

theorem nu_le : (nu : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

/-- The iterated limit: first along the second index, then along the first. -/
noncomputable def bilim : Ultrafilter (ℕ × ℕ) := nu.bind fun i => nu.map (Prod.mk i)

theorem eventually_bilim {p : ℕ × ℕ → Prop} :
    (∀ᶠ w in (bilim : Filter (ℕ × ℕ)), p w) ↔
      ∀ᶠ i in (nu : Filter ℕ), ∀ᶠ s in (nu : Filter ℕ), p (i, s) := Iff.rfl

theorem tendsto_bilim_of_rows {X : Type*} {l : Filter X} {f : ℕ × ℕ → X}
    (h : ∀ i, Tendsto (fun s => f (i, s)) nu l) : Tendsto f bilim l := fun _ hS =>
  eventually_bilim.2 (Eventually.of_forall fun i => h i hS)

theorem tendsto_fst_bilim : Tendsto Prod.fst (bilim : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.2 fun k => eventually_bilim.2
    (((eventually_ge_atTop k).filter_mono nu_le).mono fun _ hi => Eventually.of_forall fun _ => hi)

section

variable {ι : Type*}

/-- Along an ultrafilter every map into a compact space converges. -/
theorem exists_lim {X : Type*} [TopologicalSpace X] [CompactSpace X] (W : Ultrafilter ι)
    (f : ι → X) : ∃ x, Tendsto f W (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (W.map f) (by simp)
  exact ⟨x, hx⟩

/-- Along an ultrafilter every bounded real function converges. -/
theorem exists_lim_Icc (W : Ultrafilter ι) {f : ι → ℝ} {a b : ℝ}
    (h : ∀ᶠ w in (W : Filter ι), a ≤ f w ∧ f w ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f W (𝓝 x) := by
  obtain ⟨x, hx, hx'⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds (W.map f)
    (le_principal_iff.2 h)
  exact ⟨x, hx, hx'⟩

/-- A function with finitely many values is constant along an ultrafilter. -/
theorem exists_const {X : Type*} (W : Ultrafilter ι) {f : ι → X} {S : Set X} (hS : S.Finite)
    (h : ∀ᶠ w in (W : Filter ι), f w ∈ S) : ∃ x ∈ S, ∀ᶠ w in (W : Filter ι), f w = x := by
  have h1 : ⋃ x ∈ S, {w | f w = x} ∈ W := by
    filter_upwards [h] with w hw
    simpa using hw
  obtain ⟨x, hx, h2⟩ := (Ultrafilter.finite_biUnion_mem_iff hS).1 h1
  exact ⟨x, hx, h2⟩

/-- Selecting an increasing accuracy. -/
theorem diag (W : Filter ι) {P : ℕ → ι → Prop} {idx : ι → ℕ} (hidx : Tendsto idx W atTop)
    (h : ∀ k, ∀ᶠ w in W, P k w) :
    ∃ k : ι → ℕ, Tendsto k W atTop ∧ (∀ w, k w ≤ idx w) ∧ ∀ᶠ w in W, P (k w) w := by
  classical
  refine ⟨fun w => Nat.findGreatest (fun k => P k w) (idx w), ?_,
    fun w => Nat.findGreatest_le _, ?_⟩
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [h k, hidx.eventually_ge_atTop k] with w h1 h2
    exact Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with w h0
    exact Nat.findGreatest_spec (P := fun k => P k w) (Nat.zero_le _) h0

/-- Selecting points that satisfy every condition of a decreasing sequence eventually. -/
theorem diag_exists (W : Filter ι) {X : Type*} [Nonempty X] {R : ℕ → ι → X → Prop} {idx : ι → ℕ}
    (hidx : Tendsto idx W atTop) (hR : ∀ k l w x, k ≤ l → R l w x → R k w x)
    (h : ∀ k, ∀ᶠ w in W, ∃ x, R k w x) : ∃ x : ι → X, ∀ k, ∀ᶠ w in W, R k w (x w) := by
  classical
  obtain ⟨k, h1, -, h3⟩ := diag W hidx h
  choose! x hx using fun w (hw : ∃ x, R (k w) w x) => hw
  refine ⟨x, fun l => ?_⟩
  filter_upwards [h1.eventually_ge_atTop l, h3] with w h4 h5
  exact hR _ _ _ _ h4 (hx w h5)

/-- A property holds uniformly on sets if it holds along every choice of points. -/
theorem eventually_forall_of_choice (W : Ultrafilter ι) {X : Type*} [Nonempty X] {S : ι → Set X}
    {p : ι → X → Prop}
    (h : ∀ x : ι → X, (∀ᶠ w in (W : Filter ι), x w ∈ S w) → ∀ᶠ w in (W : Filter ι), p w (x w)) :
    ∀ᶠ w in (W : Filter ι), ∀ x ∈ S w, p w x := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  push Not at hcon
  choose! x hx using fun w (hw : ∃ x ∈ S w, ¬ p w x) => hw
  obtain ⟨w, h1, h2⟩ := ((h x (hcon.mono fun w hw => (hx w hw).1)).and hcon).exists
  exact (hx w h2).2 h1

end

end AckelsbergRichterStability

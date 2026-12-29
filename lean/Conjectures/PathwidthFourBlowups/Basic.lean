import Conjectures.KrillMinorClass.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted paths, connected sets and levels

All sets of vertices live in one fixed graph `G`.  A weight `ω` on the vertices gives the edge `uv`
the length `(ω u + ω v) / 2`.

* `WPath G ω S x y r`: there is a walk of length `r` from `x` to `y` in `G[S]`.
* `comp G S x`: the component of `x` in `G[S]`.
* `level G ω S x y`: the distance from `x` to `y` in `G[S]`.
* `exists_level_le`: some level in an interval meets a family of intervals of small total weight.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

variable {V : Type u} {G : SimpleGraph V} {ω : V → ℝ} {S T : Set V} {x y z : V} {r s : ℝ}

/-- There is a walk of length `r` from `x` to `y` inside `S`, where an edge `uv` has length
`(ω u + ω v) / 2`. -/
inductive WPath (G : SimpleGraph V) (ω : V → ℝ) (S : Set V) (x : V) : V → ℝ → Prop
  | refl : x ∈ S → WPath G ω S x x 0
  | step {u v : V} {r : ℝ} : WPath G ω S x u r → G.Adj u v → v ∈ S →
      WPath G ω S x v (r + (ω u + ω v) / 2)

namespace WPath

lemma left_mem (h : WPath G ω S x y r) : x ∈ S := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

lemma right_mem (h : WPath G ω S x y r) : y ∈ S := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h

lemma nonneg (hω : ∀ v, 0 ≤ ω v) (h : WPath G ω S x y r) : 0 ≤ r := by
  induction h with
  | refl h => exact le_rfl
  | @step u v r _ _ _ ih => have := hω u; have := hω v; linarith

lemma mono (hST : S ⊆ T) (h : WPath G ω S x y r) : WPath G ω T x y r := by
  induction h with
  | refl h => exact .refl (hST h)
  | step _ h1 h2 ih => exact .step ih h1 (hST h2)

lemma trans (h : WPath G ω S x y r) (h' : WPath G ω S y z s) : WPath G ω S x z (r + s) := by
  induction h' with
  | refl => simpa using h
  | step _ h1 h2 ih => rw [← add_assoc]; exact .step ih h1 h2

lemma symm (h : WPath G ω S x y r) : WPath G ω S y x r := by
  induction h with
  | refl h => exact .refl h
  | @step u v r _ h1 h2 ih =>
    have h3 := (WPath.step (ω := ω) (.refl h2) h1.symm ih.left_mem).trans ih
    convert h3 using 1; ring

lemma change (ω' : V → ℝ) (h : WPath G ω S x y r) : ∃ r', WPath G ω' S x y r' := by
  induction h with
  | refl h => exact ⟨_, .refl h⟩
  | step _ h1 h2 ih => obtain ⟨r', h⟩ := ih; exact ⟨_, .step h h1 h2⟩

end WPath

/-- The component of `x` in `G[S]`. -/
def comp (G : SimpleGraph V) (S : Set V) (x : V) : Set V := {y | ∃ r, WPath G 0 S x y r}

lemma mem_comp (ω : V → ℝ) : y ∈ comp G S x ↔ ∃ r, WPath G ω S x y r :=
  ⟨fun ⟨_, h⟩ => h.change ω, fun ⟨_, h⟩ => h.change 0⟩

lemma self_mem_comp (h : x ∈ S) : x ∈ comp G S x := ⟨0, .refl h⟩

lemma comp_subset : comp G S x ⊆ S := fun _ ⟨_, h⟩ => h.right_mem

lemma comp_closed (h : y ∈ comp G S x) (hyz : G.Adj y z) (hz : z ∈ S) : z ∈ comp G S x := by
  obtain ⟨r, h⟩ := h
  exact ⟨_, h.step hyz hz⟩

lemma comp_eq (h : y ∈ comp G S x) : comp G S y = comp G S x := by
  obtain ⟨r, h⟩ := h
  ext z
  exact ⟨fun ⟨s, hs⟩ => ⟨_, h.trans hs⟩, fun ⟨s, hs⟩ => ⟨_, h.symm.trans hs⟩⟩

/-- The walk inside `S` stays inside the component. -/
lemma WPath.in_comp (h : WPath G ω S x y r) : WPath G ω (comp G S x) x y r := by
  induction h with
  | refl h => exact .refl (self_mem_comp h)
  | step h h1 h2 ih => exact .step ih h1 (comp_closed ih.right_mem h1 h2)

/-- `G[S]` is connected (and `S` is not empty). -/
abbrev Conn (G : SimpleGraph V) (S : Set V) : Prop := (G.induce S).Connected

lemma Conn.nonempty (h : Conn G S) : S.Nonempty := Set.nonempty_coe_sort.1 (SimpleGraph.Connected.nonempty h)

lemma Conn.exists_adj (h : Conn G S) {A : Set V} (ha : ∃ a ∈ S, a ∈ A) (hb : ∃ b ∈ S, b ∉ A) :
    ∃ a ∈ S, a ∈ A ∧ ∃ b ∈ S, b ∉ A ∧ G.Adj a b :=
  ((KrillMinorClass.connected_iff_cut G S).1 h).2 A ha hb

lemma conn_of_reach (hx : x ∈ S) (h : ∀ y ∈ S, ∃ r, WPath G ω S x y r) : Conn G S := by
  refine (KrillMinorClass.connected_iff_cut G S).2 ⟨⟨x, hx⟩, ?_⟩
  -- a walk between two points on different sides has an edge that crosses
  have key : ∀ (A : Set V) {a b r}, WPath G ω S a b r → a ∈ A → b ∉ A →
      ∃ a ∈ S, a ∈ A ∧ ∃ b ∈ S, b ∉ A ∧ G.Adj a b := by
    intro A a b r hp ha
    induction hp with
    | refl => exact fun hb => absurd ha hb
    | @step u v r hu h1 h2 ih =>
      intro hv
      by_cases hu' : u ∈ A
      · exact ⟨u, hu.right_mem, hu', v, h2, hv, h1⟩
      · exact ih hu'
  rintro A ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
  obtain ⟨r, hr⟩ := h a ha
  obtain ⟨s, hs⟩ := h b hb
  exact key A (hr.symm.trans hs) haA hbA

lemma conn_comp (h : x ∈ S) : Conn G (comp G S x) :=
  conn_of_reach (ω := 0) (self_mem_comp h) fun _ ⟨r, hr⟩ => ⟨r, hr.in_comp⟩

lemma Conn.subset_comp (h : Conn G T) (hTS : T ⊆ S) (hx : x ∈ T) : T ⊆ comp G S x :=
  KrillMinorClass.subset_of_no_cut h ⟨x, hx, self_mem_comp (hTS hx)⟩
    fun _ _ ha _ hb hab => comp_closed ha hab (hTS hb)

lemma Conn.reach (h : Conn G S) (ω : V → ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ r, WPath G ω S x y r := (mem_comp ω).1 (h.subset_comp subset_rfl hx hy)

lemma Conn.union (hS : Conn G S) (hT : Conn G T)
    (h : ∃ a ∈ S, ∃ b ∈ T, a = b ∨ G.Adj a b) : Conn G (S ∪ T) := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  have hST : S ⊆ S ∪ T := Set.subset_union_left
  have hTS : T ⊆ S ∪ T := Set.subset_union_right
  refine conn_of_reach (ω := 0) (x := a) (.inl ha) ?_
  rintro y (hy | hy)
  · obtain ⟨r, hr⟩ := hS.reach 0 ha hy
    exact ⟨r, hr.mono hST⟩
  · obtain ⟨r, hr⟩ := hT.reach 0 hb hy
    rcases h with rfl | h
    · exact ⟨r, hr.mono hTS⟩
    · exact ⟨_, (WPath.step (.refl (hST ha)) h (hTS hb)).trans (hr.mono hTS)⟩

lemma conn_singleton (x : V) : Conn G {x} :=
  conn_of_reach (ω := 0) (Set.mem_singleton x) fun y hy => by
    rw [Set.mem_singleton_iff.1 hy]; exact ⟨0, .refl rfl⟩

/-! ## Levels -/

/-- The distance from `x` to `y` in `G[S]`. -/
noncomputable def level (G : SimpleGraph V) (ω : V → ℝ) (S : Set V) (x y : V) : ℝ :=
  sInf {r | WPath G ω S x y r}

section level

variable (hω : ∀ v, 0 ≤ ω v)
include hω

lemma bddBelow_wpath : BddBelow {r | WPath G ω S x y r} := ⟨0, fun _ h => WPath.nonneg hω h⟩

lemma level_nonneg : 0 ≤ level G ω S x y := Real.sInf_nonneg fun _ h => WPath.nonneg hω h

lemma level_le (h : WPath G ω S x y r) : level G ω S x y ≤ r := csInf_le (bddBelow_wpath hω) h

lemma level_self (h : x ∈ S) : level G ω S x x = 0 :=
  le_antisymm (level_le hω (.refl h)) (level_nonneg hω)

omit hω in
lemma exists_wpath_lt (h : ∃ r, WPath G ω S x y r) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, WPath G ω S x y r ∧ r < level G ω S x y + ε := by
  obtain ⟨r, h1, h2⟩ := exists_lt_of_csInf_lt (s := {r | WPath G ω S x y r}) h
    (lt_add_of_pos_right _ hε)
  exact ⟨r, h1, h2⟩

lemma level_le_add (hy : ∃ r, WPath G ω S x y r) (h : WPath G ω S y z r) :
    level G ω S x z ≤ level G ω S x y + r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, hs'⟩ := exists_wpath_lt hy hε
  have := level_le hω (hs.trans h)
  linarith

lemma abs_level_sub_le (hy : ∃ r, WPath G ω S x y r) (h : WPath G ω S y z r) :
    |level G ω S x z - level G ω S x y| ≤ r := by
  have h1 := level_le_add hω hy h
  obtain ⟨s, hs⟩ := hy
  have h2 := level_le_add hω ⟨_, hs.trans h⟩ h.symm
  rw [abs_le]; constructor <;> linarith

end level

/-! ## Levels that meet few intervals -/

/-- The integral of a weighted count of intervals is at most the sum of weighted lengths. -/
lemma integral_count_le {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i) {p q : ℝ} (hpq : p ≤ q) :
    IntervalIntegrable (fun θ => ∑ i ∈ s with θ ∈ Set.Icc (a i) (b i), c i) MeasureTheory.volume
      p q ∧ ∫ θ in p..q, (∑ i ∈ s with θ ∈ Set.Icc (a i) (b i), c i) ≤
        ∑ i ∈ s, c i * (b i - a i) := by
  have hf : (fun θ => ∑ i ∈ s with θ ∈ Set.Icc (a i) (b i), c i) =
      fun θ => ∑ i ∈ s, (Set.Icc (a i) (b i)).indicator (fun _ => c i) θ := by
    funext θ
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by rw [Set.indicator_apply]
  have hint : ∀ i ∈ s, IntervalIntegrable ((Set.Icc (a i) (b i)).indicator (fun _ => c i))
      MeasureTheory.volume p q := fun i _ => by
    rw [intervalIntegrable_iff]
    exact (MeasureTheory.integrableOn_const (by simp)).indicator measurableSet_Icc
  rw [hf]
  constructor
  · have := IntervalIntegrable.sum s hint
    simpa only [Finset.sum_fn] using this
  rw [intervalIntegral.integral_finsetSum hint]
  refine sum_le_sum fun i hi => ?_
  rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hc i hi)
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply measurableSet_Icc]
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (hab i hi)) ?_
  exact (MeasureTheory.measure_mono Set.inter_subset_left).trans (by simp)

/-- Some level in `(p, q)` meets intervals of total weight at most `∑ c i (b i - a i) / (q - p)`. -/
lemma exists_level_le {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i) {p q : ℝ} (hpq : p < q) :
    ∃ θ, p < θ ∧ θ ≤ q ∧ (∑ i ∈ s with θ ∈ Set.Icc (a i) (b i), c i) * (q - p) ≤
      ∑ i ∈ s, c i * (b i - a i) := by
  obtain ⟨h1, h2⟩ := integral_count_le s a b c hab hc hpq.le
  rw [intervalIntegrable_iff, Set.uIoc_of_le hpq.le] at h1
  obtain ⟨θ, hθ, h⟩ := MeasureTheory.exists_le_setAverage (by simp [hpq]) (by simp) h1
  refine ⟨θ, hθ.1, hθ.2, ?_⟩
  rw [MeasureTheory.setAverage_eq, ← intervalIntegral.integral_of_le hpq.le] at h
  have hv : MeasureTheory.volume.real (Set.Ioc p q) = q - p := by
    simp [MeasureTheory.Measure.real, hpq.le]
  rw [hv, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hpq)] at h
  exact h.trans h2

end PathwidthFourBlowups

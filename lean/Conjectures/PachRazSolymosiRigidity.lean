import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Dense planar frameworks with no rigid part on three or more vertices

Formalization of `results/pach-raz-solymosi-rigidity/PROOF.md`, which disproves Conjecture 7 of
Pach, Raz and Solymosi (SoCG 2026, article 83) and Theorem 5 as stated there.

A framework is a simple graph `G` on `V` with a placement `p : V → Plane`. `Rigid G p` is
rigidity of that particular placement: all sufficiently close placements with the same bar
lengths have the same distances between all pairs of vertices. `Flexible G p` is its negation.
A subframework is an arbitrary subgraph (not necessarily induced) with the inherited placement.

Main results:

* `dense_flexible_frameworks`: two copies of a Dixon mechanism joined by a matching.
* `not_conjecture7`, `not_theorem5`: the negations of the two statements of the source.
* `product_frameworks`, `product_six`: the Cartesian product construction.
-/

open scoped Topology
open Filter

namespace PachRazSolymosiRigidity

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## Rigidity of a placement -/

/-- The two placements give every bar of `G` the same length. -/
def SameBars {V : Type*} (G : SimpleGraph V) (p q : V → Plane) : Prop :=
  ∀ u v, G.Adj u v → dist (q u) (q v) = dist (p u) (p v)

/-- Every neighbourhood of `p` contains a placement with the same bar lengths that changes the
distance between some pair of vertices. -/
def Flexible {V : Type*} (G : SimpleGraph V) (p : V → Plane) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ q ∈ U, SameBars G p q ∧
    ∃ u v, u ≠ v ∧ dist (q u) (q v) ≠ dist (p u) (p v)

/-- Every placement close enough to `p` with the same bar lengths is congruent to `p`. -/
def Rigid {V : Type*} (G : SimpleGraph V) (p : V → Plane) : Prop :=
  ∃ U ∈ 𝓝 p, ∀ q ∈ U, SameBars G p q → ∀ u v, dist (q u) (q v) = dist (p u) (p v)

theorem rigid_iff_not_flexible {V : Type*} (G : SimpleGraph V) (p : V → Plane) :
    Rigid G p ↔ ¬ Flexible G p := by
  constructor
  · rintro ⟨U, hU, h⟩ hf
    obtain ⟨q, hq, hb, u, v, -, hne⟩ := hf U hU
    exact hne (h q hq hb u v)
  · intro h
    unfold Flexible at h
    push Not at h
    obtain ⟨U, hU, h⟩ := h
    refine ⟨U, hU, fun q hq hb u v => ?_⟩
    by_cases huv : u = v
    · simp [huv]
    · exact h q hq hb u v huv

/-- Adding bars on the same vertices preserves rigidity. -/
theorem Rigid.mono {V : Type*} {G G' : SimpleGraph V} {p : V → Plane} (h : G ≤ G')
    (hr : Rigid G p) : Rigid G' p := by
  obtain ⟨U, hU, hr⟩ := hr
  exact ⟨U, hU, fun q hq hb => hr q hq fun u v huv => hb u v (h huv)⟩

/-- Placements close to an injective placement of a finite vertex set are injective. -/
theorem eventually_injective {V : Type*} [Finite V] {p : V → Plane} (hp : Function.Injective p) :
    ∀ᶠ q in 𝓝 p, Function.Injective q := by
  have h : ∀ᶠ q in 𝓝 p, ∀ x : V × V, x.1 ≠ x.2 → q x.1 ≠ q x.2 := by
    rw [eventually_all]
    intro x
    by_cases hx : x.1 = x.2
    · exact Eventually.of_forall fun q h => absurd hx h
    have hc : Continuous fun q : V → Plane => q x.1 - q x.2 := by fun_prop
    have h0 : p x.1 - p x.2 ≠ 0 := sub_ne_zero.2 fun h => hx (hp h)
    filter_upwards [hc.continuousAt.eventually_ne h0] with q hq _
    exact sub_ne_zero.1 hq
  filter_upwards [h] with q hq u v huv
  by_contra hne
  exact hq (u, v) hne huv

/-- For every neighbourhood of `p` there is a placement in it with the same bar lengths that
changes the distance between `u` and `v`. -/
def Moves {V : Type*} (G : SimpleGraph V) (p : V → Plane) (u v : V) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ q ∈ U, SameBars G p q ∧ dist (q u) (q v) ≠ dist (p u) (p v)

theorem moves_of_curve {V : Type*} {G : SimpleGraph V} {p : V → Plane} {u v : V}
    (γ : ℝ → V → Plane) (hγ : Continuous γ) (h0 : γ 0 = p)
    (hb : ∀ᶠ s in 𝓝 0, SameBars G p (γ s))
    (hne : ∃ᶠ s in 𝓝 0, dist (γ s u) (γ s v) ≠ dist (p u) (p v)) : Moves G p u v := by
  intro U hU
  have hU' : ∀ᶠ s in 𝓝 0, γ s ∈ U := by
    have := hγ.tendsto 0
    rw [h0] at this
    exact this hU
  obtain ⟨s, h1, h2, h3⟩ := (hne.and_eventually (hb.and hU')).exists
  exact ⟨γ s, h3, h2, h1⟩

/-- **The criterion.** In a triangle-free framework in which every non-edge of the whole graph
can be moved, every subframework on at least three vertices is flexible. -/
theorem flexible_of_moves {V : Type*} {G : SimpleGraph V} {p : V → Plane} (h3 : G.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ G.Adj u v → Moves G p u v) (H : G.Subgraph)
    (hH : 3 ≤ H.verts.ncard) : Flexible H.coe (fun v => p v.val) := by
  classical
  have hfin : H.verts.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin).1 (by omega)
  obtain ⟨u, v, hu, hv, huv, hnadj⟩ :
      ∃ u v, u ∈ H.verts ∧ v ∈ H.verts ∧ u ≠ v ∧ ¬ G.Adj u v := by
    by_cases h1 : G.Adj a b
    swap
    · exact ⟨a, b, ha, hb, hab, h1⟩
    by_cases h2 : G.Adj a c
    swap
    · exact ⟨a, c, ha, hc, hac, h2⟩
    by_cases h4 : G.Adj b c
    swap
    · exact ⟨b, c, hb, hc, hbc, h4⟩
    exact absurd (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h4⟩) (h3 {a, b, c})
  intro U hU
  have hr : Continuous fun q : V → Plane => fun w : H.verts => q w.val := by fun_prop
  obtain ⟨q, hq, hbars, hne⟩ := hm u v huv hnadj _ (hr.continuousAt.preimage_mem_nhds hU)
  exact ⟨fun w => q w.val, hq, fun x y hxy => hbars _ _ (H.adj_sub hxy),
    ⟨u, hu⟩, ⟨v, hv⟩, fun h => huv (congrArg Subtype.val h), hne⟩

/-! ## Rotations and cross products -/

/-- The point with coordinates `(x, y)`. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

/-- Rotation about the origin through the angle `θ`. -/
noncomputable def rot (θ : ℝ) (v : Plane) : Plane :=
  pt (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1)

/-- The determinant of two plane vectors. -/
def cross (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

theorem norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem rot_zero (v : Plane) : rot 0 v = v := by
  ext i
  fin_cases i <;> simp [rot]

@[simp] theorem norm_rot (θ : ℝ) (v : Plane) : ‖rot θ v‖ = ‖v‖ := by
  have h : ‖rot θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [norm_sq_plane, rot, pt_zero, pt_one]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem rot_sub (θ : ℝ) (v w : Plane) : rot θ (v - w) = rot θ v - rot θ w := by
  ext i
  fin_cases i <;> simp [rot] <;> ring

theorem rot_smul (θ a : ℝ) (v : Plane) : rot θ (a • v) = a • rot θ v := by
  ext i
  fin_cases i <;> simp [rot] <;> ring

theorem rot_add (θ φ : ℝ) (v : Plane) : rot (θ + φ) v = rot θ (rot φ v) := by
  ext i
  fin_cases i <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring

@[fun_prop]
theorem continuous_pt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => pt (f x) (g x) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [hf, hg]

@[fun_prop]
theorem continuous_rot {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Plane}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => rot (f x) (g x) := by
  have h : ∀ i : Fin 2, Continuous fun x => g x i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp hg
  have h0 := h 0
  have h1 := h 1
  unfold rot
  fun_prop

theorem cross_rot (θ : ℝ) (v w : Plane) : cross (rot θ v) (rot θ w) = cross v w := by
  simp only [cross, rot, pt_zero, pt_one]
  linear_combination (v 0 * w 1 - v 1 * w 0) * Real.sin_sq_add_cos_sq θ

theorem cross_smul (a b : ℝ) (v w : Plane) : cross (a • v) (b • w) = a * b * cross v w := by
  simp [cross]
  ring

/-- A squared distance to a rotating point is a sinusoid with non-zero amplitude, so it changes
at angles arbitrarily close to zero. -/
theorem norm_add_rot_frequently_ne {c d : Plane} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ᶠ s in 𝓝 (0 : ℝ), ‖c + rot s d‖ ≠ ‖c + d‖ := by
  intro h
  simp only [not_not] at h
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), ‖c + rot (-s) d‖ = ‖c + d‖ := by
    have : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    exact this.eventually h
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, ⟨h1, h2⟩, h3, h4⟩ :=
    (hsm.and ((h.and hn).filter_mono nhdsWithin_le_nhds)).exists
  have hs : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.two_le_pi])
  have hcos : Real.cos s < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (by linarith [Real.two_le_pi] : s ≤ Real.pi) h1
    simpa using this
  have key : ∀ θ : ℝ, ‖c + rot θ d‖ = ‖c + d‖ →
      Real.cos θ * (c 0 * d 0 + c 1 * d 1) + Real.sin θ * (c 1 * d 0 - c 0 * d 1)
        = c 0 * d 0 + c 1 * d 1 := by
    intro θ hθ
    have := congrArg (· ^ 2) hθ
    simp only [norm_sq_plane, PiLp.add_apply, rot, pt_zero, pt_one] at this
    linear_combination this / 2 - (d 0 ^ 2 + d 1 ^ 2) / 2 * Real.sin_sq_add_cos_sq θ
  have k1 := key s h3
  have k2 := key (-s) h4
  rw [Real.cos_neg, Real.sin_neg] at k2
  have hβ : c 1 * d 0 - c 0 * d 1 = 0 := by
    have : Real.sin s * (c 1 * d 0 - c 0 * d 1) = 0 := by linear_combination (k1 - k2) / 2
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have hα : c 0 * d 0 + c 1 * d 1 = 0 := by
    have : (1 - Real.cos s) * (c 0 * d 0 + c 1 * d 1) = 0 := by
      linear_combination Real.sin s * hβ - k1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have : ‖c‖ ^ 2 * ‖d‖ ^ 2 = 0 := by
    rw [norm_sq_plane, norm_sq_plane]
    linear_combination (c 0 * d 0 + c 1 * d 1) * hα + (c 1 * d 0 - c 0 * d 1) * hβ
  rcases mul_eq_zero.1 this with h | h
  · exact hc (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
  · exact hd (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))

/-- Two differences of points on one line have zero determinant. -/
theorem cross_eq_zero_of_collinear {s : Set Plane} (hs : Collinear ℝ s) {a b c d : Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) : cross (b - a) (d - c) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).1 hs
  obtain ⟨rb, rfl⟩ := hv b hb
  obtain ⟨rc, rfl⟩ := hv c hc
  obtain ⟨rd, rfl⟩ := hv d hd
  simp [cross]
  ring

theorem not_collinear_of_cross {a b c : Plane} (h : cross (b - a) (c - a) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) := fun hs =>
  h (cross_eq_zero_of_collinear hs (by simp) (by simp) (by simp) (by simp))

/-! ## The Dixon mechanism on `K_{m,m}` -/

/-- Labels of the vertices of `K_{m,m}`: `inl i` is `a_{i+1}` and `inr j` is `b_{j+1}`. -/
abbrev Label (m : ℕ) := Fin m ⊕ Fin m

/-- The number `1, …, m` carried by a label. -/
def idx {m : ℕ} (i : Fin m) : ℝ := (i : ℕ) + 1

/-- The Dixon motion: `a_i` at `(√(i² + t), 0)` and `b_j` at `(0, √(j² - t))`. -/
noncomputable def q {m : ℕ} (u : Label m) (t : ℝ) : Plane :=
  Sum.elim (fun i => pt (√(idx i ^ 2 + t)) 0) (fun j => pt 0 (√(idx j ^ 2 - t))) u

theorem one_le_idx {m : ℕ} (i : Fin m) : 1 ≤ idx i := by
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold idx
  linarith

theorem idx_le {m : ℕ} (i : Fin m) : idx i ≤ m := by
  unfold idx
  exact_mod_cast i.isLt

theorem idx_inj {m : ℕ} {i j : Fin m} (h : idx i = idx j) : i = j := by
  unfold idx at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

theorem q_zero_inl {m : ℕ} (i : Fin m) : q (.inl i) 0 = pt (idx i) 0 := by
  simp [q, Real.sqrt_sq (zero_le_one.trans (one_le_idx i))]

theorem q_zero_inr {m : ℕ} (i : Fin m) : q (.inr i) 0 = pt 0 (idx i) := by
  simp [q, Real.sqrt_sq (zero_le_one.trans (one_le_idx i))]

theorem continuous_q {m : ℕ} (u : Label m) : Continuous (q u) := by
  rcases u with i | j
  · change Continuous fun t => pt (√(idx i ^ 2 + t)) 0
    fun_prop
  · change Continuous fun t => pt 0 (√(idx j ^ 2 - t))
    fun_prop

/-- Every bar of `K_{m,m}` keeps the squared length `i² + j²`. -/
theorem norm_sq_bar {m : ℕ} (i j : Fin m) {t : ℝ} (ht : |t| < 1) :
    ‖q (.inl i) t - q (.inr j) t‖ ^ 2 = idx i ^ 2 + idx j ^ 2 := by
  have h1 := one_le_idx i
  have h2 := one_le_idx j
  obtain ⟨h3, h4⟩ := abs_lt.1 ht
  rw [norm_sq_plane]
  simp only [q, Sum.elim_inl, Sum.elim_inr, PiLp.sub_apply, pt_zero, pt_one, sub_zero, zero_sub,
    neg_sq]
  rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
  ring

theorem norm_bar_const {m : ℕ} {u v : Label m} (huv : u.isLeft ≠ v.isLeft) {t : ℝ}
    (ht : |t| < 1) : ‖q u t - q v t‖ = ‖q u 0 - q v 0‖ := by
  have key : ∀ i j : Fin m, ‖q (.inl i) t - q (.inr j) t‖ = ‖q (.inl i) 0 - q (.inr j) 0‖ := by
    intro i j
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_bar i j ht, norm_sq_bar i j (by simp)]
  rcases u with i | i <;> rcases v with j | j <;> simp at huv
  · exact key i j
  · rw [norm_sub_rev, norm_sub_rev (q _ 0)]
    exact key j i

theorem sqrt_sub_sqrt_ne {x y s : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≠ y) (hs : |s| < 1)
    (hs0 : s ≠ 0) : |√(x + s) - √(y + s)| ≠ |√x - √y| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  intro h
  have e1 := Real.sq_sqrt (show 0 ≤ x + s by linarith)
  have e2 := Real.sq_sqrt (show 0 ≤ y + s by linarith)
  have e3 := Real.sq_sqrt (show 0 ≤ x by linarith)
  have e4 := Real.sq_sqrt (show 0 ≤ y by linarith)
  have hd : √(x + s) - √(y + s) = √x - √y := by
    rcases abs_eq_abs.1 h with h | h
    · exact h
    exfalso
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · have a := Real.sqrt_lt_sqrt (show 0 ≤ x + s by linarith) (show x + s < y + s by linarith)
      have b := Real.sqrt_lt_sqrt (show 0 ≤ x by linarith) hlt
      linarith
    · have a := Real.sqrt_lt_sqrt (show 0 ≤ y + s by linarith) (show y + s < x + s by linarith)
      have b := Real.sqrt_lt_sqrt (show 0 ≤ y by linarith) hlt
      linarith
  have hne : √x - √y ≠ 0 := by
    intro h0
    apply hxy
    rw [← e3, ← e4, sub_eq_zero.1 h0]
  have hsum : √(x + s) + √(y + s) = √x + √y := by
    apply mul_left_cancel₀ hne
    calc (√x - √y) * (√(x + s) + √(y + s))
        = (√(x + s) - √(y + s)) * (√(x + s) + √(y + s)) := by rw [hd]
      _ = (√x - √y) * (√x + √y) := by linear_combination e1 - e2 - e3 + e4
  rcases lt_or_gt_of_ne hs0 with hlt | hlt
  · have a := Real.sqrt_lt_sqrt (show 0 ≤ x + s by linarith) (show x + s < x by linarith)
    have b := Real.sqrt_lt_sqrt (show 0 ≤ y + s by linarith) (show y + s < y by linarith)
    linarith
  · have a := Real.sqrt_lt_sqrt (show 0 ≤ x by linarith) (show x < x + s by linarith)
    have b := Real.sqrt_lt_sqrt (show 0 ≤ y by linarith) (show y < y + s by linarith)
    linarith

theorem norm_pt_left (x y : ℝ) : ‖pt x 0 - pt y 0‖ = |x - y| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_plane]
  simp [Real.sqrt_sq_eq_abs]

theorem norm_pt_right (x y : ℝ) : ‖pt 0 x - pt 0 y‖ = |x - y| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_plane]
  simp [Real.sqrt_sq_eq_abs]

/-- The Dixon motion changes every distance within a class. -/
theorem norm_class_ne {m : ℕ} {u v : Label m} (huv : u.isLeft = v.isLeft) (hne : u ≠ v) {t : ℝ}
    (ht : |t| < 1) (ht0 : t ≠ 0) : ‖q u t - q v t‖ ≠ ‖q u 0 - q v 0‖ := by
  have sq : ∀ i j : Fin m, i ≠ j → 1 ≤ idx i ^ 2 ∧ 1 ≤ idx j ^ 2 ∧ idx i ^ 2 ≠ idx j ^ 2 := by
    intro i j h
    have h1 := one_le_idx i
    have h2 := one_le_idx j
    refine ⟨one_le_pow₀ h1, one_le_pow₀ h2, fun he => h (idx_inj ?_)⟩
    exact (sq_eq_sq₀ (by linarith) (by linarith)).1 he
  rcases u with i | i <;> rcases v with j | j <;> simp at huv
  · obtain ⟨h1, h2, h3⟩ := sq i j (by simpa using hne)
    simp only [q, Sum.elim_inl, norm_pt_left, add_zero]
    exact sqrt_sub_sqrt_ne h1 h2 h3 ht ht0
  · obtain ⟨h1, h2, h3⟩ := sq i j (by simpa using hne)
    simp only [q, Sum.elim_inr, norm_pt_right, sub_zero, sub_eq_add_neg (idx _ ^ 2) t]
    exact sqrt_sub_sqrt_ne h1 h2 h3 (by rwa [abs_neg]) (neg_ne_zero.2 ht0)

/-- At time zero distinct labels are at distance at least one. -/
theorem one_le_norm_q {m : ℕ} {u v : Label m} (h : u ≠ v) : 1 ≤ ‖q u 0 - q v 0‖ := by
  have sep : ∀ i j : Fin m, i ≠ j → 1 ≤ |idx i - idx j| := by
    intro i j hij
    have : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hij
      omega
    have h1 := Int.one_le_abs this
    have h2 : idx i - idx j = ((((i : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℝ) := by
      simp [idx]
    rw [h2, ← Int.cast_abs]
    exact_mod_cast h1
  have mix : ∀ i j : Fin m, 1 ≤ ‖q (.inl i) 0 - q (.inr j) 0‖ := by
    intro i j
    refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_sq_bar i j (by simp)]
    have h1 := one_le_idx i
    have h2 := one_le_idx j
    nlinarith
  rcases u with i | i <;> rcases v with j | j
  · rw [q_zero_inl, q_zero_inl, norm_pt_left]
    exact sep i j (by simpa using h)
  · exact mix i j
  · rw [norm_sub_rev]
    exact mix j i
  · rw [q_zero_inr, q_zero_inr, norm_pt_right]
    exact sep i j (by simpa using h)

theorem q_zero_injective (m : ℕ) : Function.Injective fun u : Label m => q u 0 := by
  intro u v h
  by_contra hne
  have := one_le_norm_q hne
  simp only at h
  rw [h] at this
  norm_num at this

/-- The displacement of `a_i` along its axis, written as in the source comparison. -/
theorem displacement_a (i t : ℝ) (hi : 0 < i) (ht : 0 ≤ i ^ 2 + t) :
    √(i ^ 2 + t) - i = t / (2 * ((i + √(i ^ 2 + t)) / 2)) := by
  have h := Real.sq_sqrt ht
  have hp : 0 < i + √(i ^ 2 + t) := by positivity
  rw [mul_div_cancel₀ _ two_ne_zero, eq_div_iff hp.ne']
  linear_combination h

/-- The displacement of `b_j` along its axis. -/
theorem displacement_b (j t : ℝ) (hj : 0 < j) (ht : 0 ≤ j ^ 2 - t) :
    √(j ^ 2 - t) - j = -t / (2 * ((j + √(j ^ 2 - t)) / 2)) := by
  rw [sub_eq_add_neg (j ^ 2)] at ht ⊢
  exact displacement_a j (-t) hj ht

/-- The two families of lines `(A, tZ / (4A), Z)` and `(tZ / (4B), B, Z)` lie on the quadric
`4XY = tZ`. -/
theorem rulings (A B t Z : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    4 * A * (t * Z / (4 * A)) = t * Z ∧ 4 * (t * Z / (4 * B)) * B = t * Z := by
  constructor <;> field_simp

/-! ## Two copies and a matching -/

/-- Vertices of the two-copy framework: the copy and the label. -/
abbrev Two (m : ℕ) := Fin 2 × Label m

/-- Two copies of `K_{m,m}` joined by a perfect matching. -/
def twoGraph (m : ℕ) : SimpleGraph (Two m) where
  Adj x y := (x.1 = y.1 ∧ x.2.isLeft ≠ y.2.isLeft) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) fun h => h.1 rfl⟩

instance (m : ℕ) : DecidableRel (twoGraph m).Adj := fun x y =>
  inferInstanceAs (Decidable
    ((x.1 = y.1 ∧ x.2.isLeft ≠ y.2.isLeft) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)))

/-- The translation vector `(4m, 4m)`. -/
def shift (m : ℕ) : Plane := pt (4 * m) (4 * m)

/-- The placement with Dixon time `t` and translation angle `θ`. -/
noncomputable def twoPos (m : ℕ) (t θ : ℝ) (x : Two m) : Plane :=
  q x.2 t + if x.1 = 0 then 0 else rot θ (shift m)

/-- The given placement. -/
noncomputable abbrev two (m : ℕ) : Two m → Plane := twoPos m 0 0

/-- The bipartition: the colours are reversed in the second copy. -/
def twoColoring (m : ℕ) : (twoGraph m).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun x => x.2.isLeft ^^ decide (x.1 = 0)) (by
    rintro ⟨c, u⟩ ⟨c', u'⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · dsimp only at h1 h2 ⊢
      subst h1
      have key : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b := by decide
      exact fun h => h2 (key _ _ _ h)
    · dsimp only at h1 h2 ⊢
      subst h2
      intro h
      apply h1
      have key : ∀ a b c : Bool, (c ^^ a) = (c ^^ b) → a = b := by decide
      have := key _ _ _ h
      revert this
      fin_cases c <;> fin_cases c' <;> simp)

theorem twoGraph_colorable (m : ℕ) : (twoGraph m).Colorable 2 := (twoColoring m).colorable

theorem twoGraph_degree (m : ℕ) (x : Two m) : (twoGraph m).degree x = m + 1 := by
  obtain ⟨c, u⟩ := x
  obtain ⟨c', hc'⟩ : ∃ c' : Fin 2, ∀ d, c ≠ d ↔ d = c' := by
    fin_cases c
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hcc : c' ≠ c := fun h => (hc' c').2 rfl h.symm
  let opp : Fin m → Label m := fun j => if u.isLeft then .inr j else .inl j
  have hopp : Function.Injective opp := by
    intro i j h
    cases hu : u.isLeft <;> simpa [opp, hu] using h
  have hmem : ∀ v : Label m, u.isLeft ≠ v.isLeft ↔ ∃ j, opp j = v := by
    intro v
    rcases u with i | i <;> rcases v with j | j <;> simp [opp]
  have h : (twoGraph m).neighborFinset (c, u) =
      insert (c', u) (Finset.univ.image fun j => (c, opp j)) := by
    ext z
    obtain ⟨d, v⟩ := z
    rw [SimpleGraph.mem_neighborFinset]
    simp only [twoGraph, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨j, hj⟩ := (hmem v).1 h2
        exact Or.inr ⟨j, h1, hj⟩
      · exact Or.inl ⟨(hc' d).1 h1, h2.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨j, h1, h2⟩)
      · exact Or.inr ⟨(hc' d).2 h1, h2.symm⟩
      · exact Or.inl ⟨h1, (hmem v).2 ⟨j, h2⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  · intro i j h
    exact hopp (Prod.mk.inj h).2
  · simp [Ne.symm hcc]

theorem twoGraph_edges (m : ℕ) : (twoGraph m).edgeSet.ncard = 2 * m ^ 2 + 2 * m := by
  have h := (twoGraph m).sum_degrees_eq_twice_card_edges
  simp only [twoGraph_degree, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  nlinarith

/-- The offset of each copy at the given placement. -/
def off (m : ℕ) (c : Fin 2) : ℝ := if c = 0 then 0 else 4 * m

theorem two_inl (m : ℕ) (c : Fin 2) (i : Fin m) :
    two m (c, .inl i) = pt (idx i + off m c) (off m c) := by
  ext k
  fin_cases k <;> fin_cases c <;> simp [twoPos, q_zero_inl, off, shift]

theorem two_inr (m : ℕ) (c : Fin 2) (i : Fin m) :
    two m (c, .inr i) = pt (off m c) (idx i + off m c) := by
  ext k
  fin_cases k <;> fin_cases c <;> simp [twoPos, q_zero_inr, off, shift]

theorem two_injective (m : ℕ) : Function.Injective (two m) := by
  rintro ⟨c, u⟩ ⟨c', v⟩ h
  have bounds : ∀ (w : Label m) (k : Fin 2), 0 ≤ q w 0 k ∧ q w 0 k ≤ m := by
    intro w k
    rcases w with i | i <;> [rw [q_zero_inl]; rw [q_zero_inr]] <;>
      fin_cases k <;> simp [idx_le i, zero_le_one.trans (one_le_idx i)]
  have h0 := congrArg (fun z : Plane => z 0) h
  have hm : (1 : ℝ) ≤ m := by
    have : 0 < m := by rcases u with i | i <;> exact i.pos
    exact_mod_cast this
  have hcc : c = c' := by
    have b1 := bounds u 0
    have b2 := bounds v 0
    fin_cases c <;> fin_cases c' <;> simp [twoPos, shift] at h0 <;>
      first | rfl | (exfalso; linarith)
  subst hcc
  have : q u 0 = q v 0 := by
    simpa [two, twoPos] using h
  rw [q_zero_injective m this]

theorem moves_two_same (m : ℕ) (c : Fin 2) {u v : Label m} (huv : u.isLeft = v.isLeft)
    (hne : u ≠ v) : Moves (twoGraph m) (two m) (c, u) (c, v) := by
  refine moves_of_curve (fun t => twoPos m t 0) ?_ rfl ?_ ?_
  · refine continuous_pi fun x => ?_
    exact (continuous_q x.2).add continuous_const
  · filter_upwards [eventually_abs_sub_lt (0 : ℝ) one_pos] with t ht
    rw [sub_zero] at ht
    rintro ⟨d, a⟩ ⟨d', b⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · dsimp only at h1 h2
      subst h1
      simp only [two, twoPos]
      rw [dist_add_right, dist_add_right, dist_eq_norm, dist_eq_norm]
      exact norm_bar_const h2 ht
    · dsimp only at h1 h2
      subst h2
      simp only [two, twoPos, dist_add_left]
  · refine Eventually.frequently (f := 𝓝[≠] (0 : ℝ)) ?_ |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      (eventually_abs_sub_lt (0 : ℝ) one_pos).filter_mono nhdsWithin_le_nhds] with t ht0 ht
    rw [sub_zero] at ht
    simp only [two, twoPos]
    rw [dist_add_right, dist_add_right, dist_eq_norm, dist_eq_norm]
    exact norm_class_ne huv hne ht ht0

theorem moves_two_cross (m : ℕ) (hm : 1 ≤ m) {u v : Label m} (hne : u ≠ v) :
    Moves (twoGraph m) (two m) (1, u) (0, v) := by
  refine moves_of_curve (fun θ => twoPos m 0 θ) ?_ rfl ?_ ?_
  · refine continuous_pi fun x => ?_
    unfold twoPos
    split_ifs <;> fun_prop
  · refine Eventually.of_forall fun θ => ?_
    rintro ⟨d, a⟩ ⟨d', b⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · dsimp only at h1 h2
      subst h1
      simp only [two, twoPos]
      split_ifs <;> simp only [dist_add_right]
    · dsimp only at h1 h2
      subst h2
      simp only [two, twoPos, rot_zero, dist_add_left]
      fin_cases d <;> fin_cases d' <;> simp at h1 ⊢
  · have hc : q u 0 - q v 0 ≠ 0 := sub_ne_zero.2 fun h => hne (q_zero_injective m h)
    have hd : shift m ≠ 0 := by
      intro h
      have := congrArg (fun z : Plane => z 0) h
      simp [shift] at this
      omega
    refine (norm_add_rot_frequently_ne hc hd).mono fun θ hθ => ?_
    have e : ∀ θ, dist (twoPos m 0 θ (1, u)) (twoPos m 0 θ (0, v))
        = ‖q u 0 - q v 0 + rot θ (shift m)‖ := by
      intro θ
      simp only [twoPos, one_ne_zero, ite_false, ite_true, add_zero, dist_eq_norm]
      rw [add_sub_right_comm]
    rw [two, e, e, rot_zero]
    exact hθ

/-- Every non-edge of the two-copy graph can be moved. -/
theorem moves_two (m : ℕ) (hm : 1 ≤ m) (x y : Two m) (hxy : x ≠ y)
    (hn : ¬ (twoGraph m).Adj x y) : Moves (twoGraph m) (two m) x y := by
  have symm : ∀ a b, Moves (twoGraph m) (two m) a b → Moves (twoGraph m) (two m) b a := by
    intro a b h U hU
    obtain ⟨p, h1, h2, h3⟩ := h U hU
    exact ⟨p, h1, h2, by rwa [dist_comm, dist_comm (two m b)]⟩
  obtain ⟨c, u⟩ := x
  obtain ⟨c', v⟩ := y
  by_cases hc : c = c'
  · subst hc
    have huv : u ≠ v := fun h => hxy (h ▸ rfl)
    refine moves_two_same m c ?_ huv
    by_contra h
    exact hn (Or.inl ⟨rfl, h⟩)
  · have huv : u ≠ v := fun h => hn (Or.inr ⟨hc, h⟩)
    have : (c = 1 ∧ c' = 0) ∨ (c = 0 ∧ c' = 1) := by
      revert hc
      fin_cases c <;> fin_cases c' <;> simp
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact moves_two_cross m hm huv
    · exact symm _ _ (moves_two_cross m hm huv.symm)

/-- No two bars at a vertex are parallel. -/
theorem two_bars (m : ℕ) (v x y : Two m) (hx : (twoGraph m).Adj v x) (hy : (twoGraph m).Adj v y)
    (hxy : x ≠ y) : cross (two m x - two m v) (two m y - two m v) ≠ 0 := by
  obtain ⟨c, u⟩ := v
  obtain ⟨d, a⟩ := x
  obtain ⟨e, b⟩ := y
  have off_ne : ∀ c d : Fin 2, c ≠ d → off m d - off m c ≠ 0 := by
    intro c d h
    have : m ≠ 0 := by
      have : 0 < m := by rcases u with i | i <;> exact i.pos
      omega
    fin_cases c <;> fin_cases d <;> simp [off] at h ⊢ <;> exact this
  -- one matching bar and one bar inside the copy
  have mixed : ∀ (d e : Fin 2) (b : Label m), c ≠ d → c = e → u.isLeft ≠ b.isLeft →
      cross (two m (d, u) - two m (c, u)) (two m (e, b) - two m (c, u)) ≠ 0 := by
    intro d e b hd he hb
    subst he
    have h0 := off_ne c d hd
    rcases u with i | i <;> rcases b with j | j <;> simp at hb
    · have e1 : cross (two m (d, .inl i) - two m (c, .inl i))
          (two m (c, .inr j) - two m (c, .inl i)) = (off m d - off m c) * (idx i + idx j) := by
        simp [two_inl, two_inr, cross]
        ring
      rw [e1]
      exact mul_ne_zero h0 (by linarith [one_le_idx i, one_le_idx j])
    · have e1 : cross (two m (d, .inr i) - two m (c, .inr i))
          (two m (c, .inl j) - two m (c, .inr i)) = -((off m d - off m c) * (idx i + idx j)) := by
        simp [two_inl, two_inr, cross]
        ring
      rw [e1]
      exact neg_ne_zero.2 (mul_ne_zero h0 (by linarith [one_le_idx i, one_le_idx j]))
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    dsimp only at h1 h2 h3 h4
  · subst h1 h3
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    have prod : ∀ i j k : Fin m, j ≠ k → idx i * (idx j - idx k) ≠ 0 := by
      intro i j k h
      exact mul_ne_zero (by linarith [one_le_idx i])
        (sub_ne_zero.2 fun h' => h (idx_inj h'))
    rcases u with i | i <;> rcases a with j | j <;> simp at h2 <;>
      rcases b with k | k <;> simp at h4
    · have e1 : cross (two m (c, .inr j) - two m (c, .inl i))
          (two m (c, .inr k) - two m (c, .inl i)) = idx i * (idx j - idx k) := by
        simp [two_inl, two_inr, cross]
        ring
      rw [e1]
      exact prod i j k (by simpa using hab)
    · have e1 : cross (two m (c, .inl j) - two m (c, .inr i))
          (two m (c, .inl k) - two m (c, .inr i)) = -(idx i * (idx j - idx k)) := by
        simp [two_inl, two_inr, cross]
        ring
      rw [e1]
      exact neg_ne_zero.2 (prod i j k (by simpa using hab))
  · subst h4
    have h := mixed e d a h3 h1 h2
    intro h0
    apply h
    simp only [cross] at h0 ⊢
    linear_combination -h0
  · subst h2
    exact mixed d e b h1 h3 h4
  · subst h2 h4
    have : d = e := by
      revert h1 h3
      fin_cases c <;> fin_cases d <;> fin_cases e <;> simp
    exact absurd (by rw [this]) hxy

/-- No vertex has all its neighbours on a line. -/
theorem two_neighbors (m : ℕ) (hm : 2 ≤ m) (v : Two m) :
    ¬ Collinear ℝ (two m '' (twoGraph m).neighborSet v) := by
  obtain ⟨c, u⟩ := v
  obtain ⟨c', hc⟩ : ∃ c' : Fin 2, c ≠ c' := by
    fin_cases c
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  set j : Fin m := ⟨0, by omega⟩
  set k : Fin m := ⟨1, by omega⟩
  have hjk : idx k - idx j = 1 := by simp [idx, j, k]
  have hoff : ∀ i : Fin m, idx i + off m c' - off m c ≠ 0 := by
    intro i
    have h1 := one_le_idx i
    have h2 := idx_le i
    have h3 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    revert hc
    fin_cases c <;> fin_cases c' <;> simp [off] <;> intro h <;> linarith
  intro h
  have key : ∀ w1 w2 w3 : Two m, (twoGraph m).Adj (c, u) w1 → (twoGraph m).Adj (c, u) w2 →
      (twoGraph m).Adj (c, u) w3 → cross (two m w2 - two m w1) (two m w3 - two m w1) = 0 :=
    fun w1 w2 w3 h1 h2 h3 => cross_eq_zero_of_collinear h (Set.mem_image_of_mem _ h1)
      (Set.mem_image_of_mem _ h2) (Set.mem_image_of_mem _ h1) (Set.mem_image_of_mem _ h3)
  rcases u with i | i
  · have := key (c, .inr j) (c, .inr k) (c', .inl i) (Or.inl ⟨rfl, by simp⟩)
      (Or.inl ⟨rfl, by simp⟩) (Or.inr ⟨hc, rfl⟩)
    have e : cross (two m (c, .inr k) - two m (c, .inr j))
        (two m (c', .inl i) - two m (c, .inr j))
          = -((idx k - idx j) * (idx i + off m c' - off m c)) := by
      simp [two_inl, two_inr, cross]
    rw [e, hjk, one_mul, neg_eq_zero] at this
    exact hoff i this
  · have := key (c, .inl j) (c, .inl k) (c', .inr i) (Or.inl ⟨rfl, by simp⟩)
      (Or.inl ⟨rfl, by simp⟩) (Or.inr ⟨hc, rfl⟩)
    have e : cross (two m (c, .inl k) - two m (c, .inl j))
        (two m (c', .inr i) - two m (c, .inl j))
          = (idx k - idx j) * (idx i + off m c' - off m c) := by
      simp [two_inl, two_inr, cross]
    rw [e, hjk, one_mul] at this
    exact hoff i this

/-- **Theorem.** For every `m ≥ 2` there is an injectively placed bipartite framework on `4m`
vertices with `2m² + 2m` bars such that no vertex has all its neighbours on a line, no two bars
at a vertex are collinear, and every subframework on at least three vertices is flexible. -/
theorem dense_flexible_frameworks (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : SimpleGraph (Fin (4 * m))) (p : Fin (4 * m) → Plane),
      Function.Injective p ∧ G.Colorable 2 ∧
      G.edgeSet.ncard = 2 * m ^ 2 + 2 * m ∧
      (∀ v, ¬ Collinear ℝ (p '' G.neighborSet v)) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set Plane)) ∧
      ∀ H : G.Subgraph, 3 ≤ H.verts.ncard →
        Flexible H.coe (fun v => p v.val) := by
  have e : Fin (4 * m) ≃ Two m := Fintype.equivOfCardEq (by
    simp [Fintype.card_prod]
    ring)
  let G : SimpleGraph (Fin (4 * m)) := (twoGraph m).comap e
  have iso : G ≃g twoGraph m := SimpleGraph.Iso.comap e (twoGraph m)
  have hcol : G.Colorable 2 := (twoGraph_colorable m).of_hom (SimpleGraph.Hom.comap e (twoGraph m))
  refine ⟨G, two m ∘ e, (two_injective m).comp e.injective, hcol, ?_, ?_, ?_, ?_⟩
  · rw [← twoGraph_edges m]
    exact Nat.card_congr (SimpleGraph.Iso.comap e (twoGraph m)).mapEdgeSet
  · intro v
    have : (two m ∘ e) '' G.neighborSet v = two m '' (twoGraph m).neighborSet (e v) := by
      have h : G.neighborSet v = e ⁻¹' (twoGraph m).neighborSet (e v) := rfl
      rw [h, Set.image_comp, Set.image_preimage_eq _ e.surjective]
    rw [this]
    exact two_neighbors m hm _
  · intro v x y hx hy hxy
    exact not_collinear_of_cross (two_bars m (e v) (e x) (e y) hx hy (e.injective.ne hxy))
  · refine fun H hH => flexible_of_moves (hcol.cliqueFree (by norm_num)) ?_ H hH
    intro u v huv hn U hU
    have hc : Continuous fun r : Two m → Plane => r ∘ e := by fun_prop
    obtain ⟨r, h1, h2, h3⟩ := moves_two m (by omega) (e u) (e v) (e.injective.ne huv) hn _
      (hc.continuousAt.preimage_mem_nhds (x := two m) hU)
    exact ⟨r ∘ e, h1, fun a b hab => h2 _ _ hab, h3⟩

/-! ## The statements of the source -/

/-- "At least `C n^β` bars and no neighbourhood on a line force a rigid subframework on at least
four vertices, for all large `n`". The placement is moreover assumed injective, which only
weakens the statement. -/
def DenseRigidity (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Plane),
    Function.Injective p → C * (n : ℝ) ^ β ≤ G.edgeSet.ncard →
    (∀ v, ¬ Collinear ℝ (p '' G.neighborSet v)) →
    ∃ H : G.Subgraph, 4 ≤ H.verts.ncard ∧ Rigid H.coe (fun v => p v.val)

/-- `DenseRigidity β` fails for every `β < 2`. -/
theorem not_denseRigidity {β : ℝ} (hβ : β < 2) : ¬ DenseRigidity β := by
  rintro ⟨C, hC, N, h⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have ht4 : Tendsto (fun m : ℕ => 4 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp; omega) tendsto_id
  obtain ⟨m, h1, h2, h3⟩ := (((ht.comp ht4).eventually_ge_atTop (8 * C)).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop N))).exists
  obtain ⟨G, p, hinj, -, hE, hN, -, hF⟩ := dense_flexible_frameworks m h2
  have hn : (0 : ℝ) < (4 * m : ℕ) := by
    have : 0 < 4 * m := by omega
    exact_mod_cast this
  have hle : C * ((4 * m : ℕ) : ℝ) ^ β ≤ G.edgeSet.ncard := by
    have h4 : ((4 * m : ℕ) : ℝ) ^ (2 - β) * ((4 * m : ℕ) : ℝ) ^ β = ((4 * m : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_two]
    have h5 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn.le β)
    simp only [Function.comp] at h5
    rw [h4] at h5
    rw [hE]
    push_cast at h5 ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  obtain ⟨H, hH, hR⟩ := h (4 * m) (by omega) G p hinj hle hN
  exact (rigid_iff_not_flexible _ _).1 hR (hF H (by omega))

/-- **Conjecture 7 of Pach, Raz and Solymosi is false.** -/
theorem not_conjecture7 : ¬ DenseRigidity (7 / 6) := not_denseRigidity (by norm_num)

/-- **Theorem 5 of the same paper, as stated, is false**: it fails at `α = 3/4`. -/
theorem not_theorem5 : ¬ ∀ α : ℝ, 1 / 2 < α → DenseRigidity (1 + α) := fun h =>
  not_denseRigidity (by norm_num) (h (3 / 4) (by norm_num))

/-- The number of bars divided by `n^(7/6)` tends to infinity. -/
theorem edge_ratio_tendsto :
    Tendsto (fun m : ℕ => (2 * (m : ℝ) ^ 2 + 2 * m) / (4 * (m : ℝ)) ^ (7 / 6 : ℝ))
      atTop atTop := by
  have ht : Tendsto (fun m : ℕ => (4 * (m : ℝ)) ^ (5 / 6 : ℝ) / 8) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h0 : (0 : ℝ) < 4 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [le_div_iff₀ (Real.rpow_pos_of_pos h0 _), div_mul_eq_mul_div, ← Real.rpow_add h0]
  norm_num
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

/-! ## Scope of the examples -/

/-- For `m ≥ 3` the placement has three collinear vertices. -/
theorem two_collinear_triple (m : ℕ) (hm : 3 ≤ m) :
    ∃ x y z : Two m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Collinear ℝ ({two m x, two m y, two m z} : Set Plane) := by
  refine ⟨(0, .inl ⟨0, by omega⟩), (0, .inl ⟨1, by omega⟩), (0, .inl ⟨2, by omega⟩),
    by simp, by simp, by simp, ?_⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, pt 1 0, fun z hz => ?_⟩
  have h : ∀ i : Fin m, ∃ r : ℝ, two m (0, .inl i) = r • pt 1 0 +ᵥ (0 : Plane) := by
    intro i
    refine ⟨idx i, ?_⟩
    rw [two_inl]
    ext k
    fin_cases k <;> simp [off]
  rcases hz with rfl | rfl | rfl <;> exact h _

/-- The bars have different lengths, so no rescaling of the placement is a unit embedding. -/
theorem two_bar_lengths (m : ℕ) (hm : 2 ≤ m) :
    ∃ x y x' y' : Two m, (twoGraph m).Adj x y ∧ (twoGraph m).Adj x' y' ∧
      dist (two m x) (two m y) ≠ dist (two m x') (two m y') := by
  set j : Fin m := ⟨0, by omega⟩
  set k : Fin m := ⟨1, by omega⟩
  refine ⟨(0, .inl j), (0, .inr j), (0, .inl j), (0, .inr k), Or.inl ⟨rfl, by simp⟩,
    Or.inl ⟨rfl, by simp⟩, fun h => ?_⟩
  have h' := congrArg (· ^ 2) h
  simp only [two, twoPos, ite_true, add_zero, dist_eq_norm] at h'
  rw [norm_sq_bar _ _ (by simp), norm_sq_bar _ _ (by simp)] at h'
  norm_num [idx, j, k] at h'

/-- In a unit embedding a line contains at most two neighbours of a vertex. -/
theorem unit_neighbors_on_line {V : Type*} {G : SimpleGraph V} {p : V → Plane}
    (hp : Function.Injective p) (hu : ∀ u v, G.Adj u v → dist (p u) (p v) = 1) (v x y z : V)
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ¬ Collinear ℝ ({p x, p y, p z} : Set Plane) := by
  have hs : EuclideanGeometry.Cospherical ({p x, p y, p z} : Set Plane) := by
    refine ⟨p v, 1, fun w hw => ?_⟩
    rcases hw with rfl | rfl | rfl <;> rw [dist_comm] <;> exact hu _ _ ‹_›
  have := hs.affineIndependent_of_ne (hp.ne hxy) (hp.ne hxz) (hp.ne hyz)
  exact affineIndependent_iff_not_collinear_set.1 this

/-! ## Frameworks in general position: from three to four vertices -/

/-- A triangle-free subframework on exactly three vertices of an injective placement is
flexible. -/
theorem flexible_of_three {V : Type*} {G : SimpleGraph V} {p : V → Plane}
    (hp : Function.Injective p) (h3 : G.CliqueFree 3) (hV : Nat.card V = 3) : Flexible G p := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hV
  obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.1 hV
  have hall : ∀ w : V, w = a ∨ w = b ∨ w = c := by
    intro w
    have := Finset.mem_univ w
    rw [huniv] at this
    simpa using this
  -- a vertex `w` with no bar to one of the other two, `u`; `n` is the third
  obtain ⟨w, u, n, hwu, hwn, hun, hn, hall⟩ : ∃ w u n : V, w ≠ u ∧ w ≠ n ∧ u ≠ n ∧
      ¬ G.Adj w u ∧ ∀ z, z = w ∨ z = u ∨ z = n := by
    by_cases h1 : G.Adj a b
    swap
    · exact ⟨a, b, c, hab, hac, hbc, h1, hall⟩
    by_cases h2 : G.Adj a c
    swap
    · exact ⟨a, c, b, hac, hab, hbc.symm, h2, fun z => by
        rcases hall z with h | h | h <;> simp [h]⟩
    by_cases h4 : G.Adj b c
    swap
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, h4, fun z => by
        rcases hall z with h | h | h <;> simp [h]⟩
    exact absurd (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h4⟩) (h3 {a, b, c})
  -- it suffices to move `w` alone
  have move : ∀ γ : ℝ → Plane, Continuous γ → γ 0 = p w →
      (G.Adj w n → ∀ s, dist (γ s) (p n) = dist (p w) (p n)) →
      (∃ᶠ s in 𝓝 0, dist (γ s) (p u) ≠ dist (p w) (p u)) → Flexible G p := by
    intro γ hγ h0 hbar hne U hU
    have hc : Continuous fun s => Function.update p w (γ s) :=
      continuous_const.update w hγ
    have hmv : Moves G p w u := by
      refine moves_of_curve _ hc (by rw [h0, Function.update_eq_self]) ?_ ?_
      · refine Eventually.of_forall fun s x y hxy => ?_
        have key : ∀ y, G.Adj w y → dist (γ s) (p y) = dist (p w) (p y) := by
          intro y hy
          rcases hall y with rfl | rfl | rfl
          · exact absurd hy (G.irrefl)
          · exact absurd hy hn
          · exact hbar hy s
        by_cases hx : x = w
        · subst x
          have hy : y ≠ w := hxy.ne'
          rw [Function.update_self, Function.update_of_ne hy]
          exact key y hxy
        by_cases hy : y = w
        · subst y
          rw [Function.update_self, Function.update_of_ne hx, dist_comm, dist_comm (p x)]
          exact key x hxy.symm
        rw [Function.update_of_ne hx, Function.update_of_ne hy]
      · refine hne.mono fun s hs => ?_
        rwa [Function.update_self, Function.update_of_ne hwu.symm]
    obtain ⟨q', h1, h2, h4⟩ := hmv U hU
    exact ⟨q', h1, h2, w, u, hwu, h4⟩
  have sub_ne : ∀ x y : V, x ≠ y → p x - p y ≠ 0 := fun x y h => sub_ne_zero.2 (hp.ne h)
  by_cases hadj : G.Adj w n
  · refine move (fun s => p n + rot s (p w - p n)) (by fun_prop) (by simp) (fun _ s => ?_) ?_
    · rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_rot]
    · refine (norm_add_rot_frequently_ne (sub_ne n u hun.symm) (sub_ne w n hwn)).mono
        fun s hs => ?_
      rw [dist_eq_norm, dist_eq_norm]
      convert hs using 2 <;> abel
  · refine move (fun s => p w + s • (p w - p u)) (by fun_prop) (by simp)
      (fun h => absurd h hadj) ?_
    refine Eventually.frequently (f := 𝓝[>] (0 : ℝ)) ?_ |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have e : p w + s • (p w - p u) - p u = (1 + s) • (p w - p u) := by
      rw [add_smul, one_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by linarith)]
    have := norm_pos_iff.2 (sub_ne w u hwu)
    intro h
    nlinarith

/-- Hence a rigid triangle-free subframework on at least three vertices of an injective placement
has at least four vertices. -/
theorem four_le_of_rigid {V : Type*} {G : SimpleGraph V} {p : V → Plane}
    (hp : Function.Injective p) (h3 : G.CliqueFree 3) (H : G.Subgraph)
    (hH : 3 ≤ H.verts.ncard) (hr : Rigid H.coe (fun v => p v.val)) : 4 ≤ H.verts.ncard := by
  by_contra h
  have hcf : H.coe.CliqueFree 3 :=
    h3.comap ⟨⟨Subtype.val, fun h => H.adj_sub h⟩, Subtype.val_injective⟩
  refine (rigid_iff_not_flexible _ _).1 hr (flexible_of_three ?_ hcf ?_)
  · exact hp.comp Subtype.val_injective
  · rw [Nat.card_coe_set_eq]
    omega

/-- Every finite graph has a bipartite spanning subgraph with at least half of its edges. -/
theorem exists_bipartite_half {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ H ≤ G, H.Colorable 2 ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let cut : (V → Bool) → SimpleGraph V := fun f =>
    { Adj := fun x y => G.Adj x y ∧ f x ≠ f y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  have hcol : ∀ f, (cut f).Colorable 2 := fun f =>
    (SimpleGraph.Coloring.mk (G := cut f) f fun h => And.right h).colorable
  have count : ∀ e ∈ G.edgeFinset,
      Fintype.card (V → Bool) = 2 * (Finset.univ.filter fun f => e ∈ (cut f).edgeSet).card := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hflip : (Finset.univ.filter fun f : V → Bool => f x ≠ f y).card
          = (Finset.univ.filter fun f : V → Bool => ¬ f x ≠ f y).card := by
        have inv : Function.Involutive fun f : V → Bool => Function.update f x (!f x) := by
          intro f
          simp
        refine Finset.card_equiv (inv.toPerm _) fun f => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Involutive.coe_toPerm,
          Function.update_self, Function.update_of_ne he.ne']
        cases f x <;> cases f y <;> simp
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V → Bool))) (fun f => f x ≠ f y)
      rw [Finset.card_univ] at hsum
      have : (Finset.univ.filter fun f => s(x, y) ∈ (cut f).edgeSet)
          = Finset.univ.filter fun f : V → Bool => f x ≠ f y := by
        ext f
        simp [cut, he]
      rw [this]
      omega
  have total : ∑ _f : V → Bool, G.edgeFinset.card
      = ∑ f : V → Bool, 2 * (cut f).edgeFinset.card := by
    have h1 : ∀ f, (cut f).edgeFinset.card
        = ∑ e ∈ G.edgeFinset, if e ∈ (cut f).edgeSet then 1 else 0 := by
      intro f
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ x y => simp [cut]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    exact count e he
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total.le
  refine ⟨cut f, fun x y h => h.1, hcol f, ?_⟩
  rwa [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    Set.ncard_coe_finset]

/-! ## The Cartesian product -/

section Product

variable (k m : ℕ)

/-- Vertices of the product: `k`-tuples of labels of `K_{m,m}`. -/
abbrev Tup := Fin k → Label m

/-- The `k`-fold Cartesian product of `K_{m,m}`: an edge changes exactly one label, along an edge
of `K_{m,m}`. -/
def prodGraph : SimpleGraph (Tup k m) where
  Adj x y := ∃ h, (x h).isLeft ≠ (y h).isLeft ∧ ∀ j, j ≠ h → x j = y j
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h, h1.symm, fun j hj => (h2 j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h1, _⟩ => h1 rfl⟩

instance : DecidableRel (prodGraph k m).Adj := fun x y =>
  inferInstanceAs (Decidable (∃ h, (x h).isLeft ≠ (y h).isLeft ∧ ∀ j, j ≠ h → x j = y j))

/-- The placement `Σ B^h R_{θ_h} q_{x_h}(t_h)` with `B = 10m`. -/
noncomputable def prodPos (t θ : Fin k → ℝ) (x : Tup k m) : Plane :=
  ∑ h : Fin k, ((10 * m : ℝ) ^ (h : ℕ)) • rot (θ h) (q (x h) (t h))

/-- The parity of the number of entries in the second class is a proper colouring. -/
theorem prodGraph_colorable : (prodGraph k m).Colorable 2 := by
  let col : Tup k m → ZMod 2 := fun x => ∑ h, if (x h).isLeft then 0 else 1
  have : ∀ x y, (prodGraph k m).Adj x y → col x ≠ col y := by
    rintro x y ⟨h, h1, h2⟩ hc
    have hr : ∑ j ∈ Finset.univ.erase h, (if (x j).isLeft then (0 : ZMod 2) else 1)
        = ∑ j ∈ Finset.univ.erase h, (if (y j).isLeft then (0 : ZMod 2) else 1) :=
      Finset.sum_congr rfl fun j hj => by rw [h2 j (Finset.ne_of_mem_erase hj)]
    simp only [col] at hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ h), hr] at hc
    have := add_right_cancel hc
    revert this
    revert h1
    cases (x h).isLeft <;> cases (y h).isLeft <;> simp
  exact (SimpleGraph.Coloring.mk (G := prodGraph k m) col fun h => this _ _ h).colorable

variable {k m}

/-- The `j`-th label of the class opposite to `u`. -/
def opp (u : Label m) (j : Fin m) : Label m := if u.isLeft then .inr j else .inl j

theorem isLeft_opp (u : Label m) (j : Fin m) : (opp u j).isLeft ≠ u.isLeft := by
  unfold opp
  cases hu : u.isLeft <;> simp

theorem exists_opp {u v : Label m} (h : u.isLeft ≠ v.isLeft) : ∃ j, v = opp u j := by
  rcases u with i | i <;> rcases v with j | j <;> simp [opp] at h ⊢

theorem opp_injective (u : Label m) : Function.Injective (opp u) := by
  intro i j h
  unfold opp at h
  cases hu : u.isLeft <;> simpa [hu] using h

/-- The neighbour of `x` obtained by replacing coordinate `h`. -/
def nb (x : Tup k m) (a : Fin k × Fin m) : Tup k m := Function.update x a.1 (opp (x a.1) a.2)

theorem adj_iff_nb (x y : Tup k m) : (prodGraph k m).Adj x y ↔ ∃ a, y = nb x a := by
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨j, hj⟩ := exists_opp h1
    refine ⟨(h, j), funext fun i => ?_⟩
    by_cases hi : i = h
    · subst hi
      simpa [nb] using hj
    · simp [nb, hi, (h2 i hi).symm]
  · rintro ⟨⟨h, j⟩, rfl⟩
    refine ⟨h, ?_, fun i hi => ?_⟩
    · simpa [nb] using (isLeft_opp (x h) j).symm
    · simp [nb, hi]

theorem nb_injective (x : Tup k m) : Function.Injective (nb x) := by
  rintro ⟨h, i⟩ ⟨h', j⟩ e
  have eh : h = h' := by
    by_contra hne
    have := congrFun e h
    simp [nb, hne] at this
    exact isLeft_opp (x h) i (by rw [this])
  subst eh
  have := congrFun e h
  simp [nb] at this
  rw [opp_injective _ this]

theorem prodGraph_degree (x : Tup k m) : (prodGraph k m).degree x = k * m := by
  have : (prodGraph k m).neighborFinset x = Finset.univ.image (nb x) := by
    ext y
    simp [adj_iff_nb, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this,
    Finset.card_image_of_injective _ (nb_injective x)]
  simp

theorem card_tup : Fintype.card (Tup k m) = (2 * m) ^ k := by
  simp [two_mul]

theorem prodGraph_edges :
    2 * (prodGraph k m).edgeSet.ncard = k * m * (2 * m) ^ k := by
  have h := (prodGraph k m).sum_degrees_eq_twice_card_edges
  simp only [prodGraph_degree, Finset.sum_const, Finset.card_univ, card_tup, smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← h, mul_comm]

/-- The sum over any non-empty set of coordinates in which two tuples differ is non-zero: the
largest coordinate dominates all the others together. -/
theorem sum_ne_zero (x y : Tup k m) (θ : Fin k → ℝ) (S : Finset (Fin k)) (hS : S.Nonempty)
    (hd : ∀ h ∈ S, x h ≠ y h) :
    ∑ h ∈ S, ((10 * m : ℝ) ^ (h : ℕ)) • rot (θ h) (q (x h) 0 - q (y h) 0) ≠ 0 := by
  set B : ℝ := 10 * m with hB
  set f : Fin k → Plane := fun h => (B ^ (h : ℕ)) • rot (θ h) (q (x h) 0 - q (y h) 0) with hf
  set M := S.max' hS with hM
  have hMS : M ∈ S := S.max'_mem hS
  have hm : (1 : ℝ) ≤ m := by
    have : 0 < m := by
      rcases hx : x M with i | i <;> exact i.pos
    exact_mod_cast this
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hnorm : ∀ h, ‖f h‖ = B ^ (h : ℕ) * ‖q (x h) 0 - q (y h) 0‖ := by
    intro h
    simp only [hf, norm_smul, norm_rot, Real.norm_of_nonneg (pow_nonneg hB0 _)]
  have htop : B ^ (M : ℕ) ≤ ‖f M‖ := by
    rw [hnorm]
    exact le_mul_of_one_le_right (pow_nonneg hB0 _) (one_le_norm_q (hd M hMS))
  have hle : ∀ u : Label m, ‖q u 0‖ ≤ m := by
    intro u
    have key : ∀ i : Fin m, ‖q (.inl i) 0‖ ≤ m ∧ ‖q (.inr i) 0‖ ≤ m := by
      intro i
      have h0 : 0 ≤ idx i := zero_le_one.trans (one_le_idx i)
      constructor
      · refine (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ?_
        rw [norm_sq_plane, q_zero_inl]
        simpa using pow_le_pow_left₀ h0 (idx_le i) 2
      · refine (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ?_
        rw [norm_sq_plane, q_zero_inr]
        simpa using pow_le_pow_left₀ h0 (idx_le i) 2
    rcases u with i | i
    exacts [(key i).1, (key i).2]
  have hrest : ‖∑ h ∈ S.erase M, f h‖ ≤ 2 * m * ∑ j ∈ Finset.range M, B ^ j := by
    calc ‖∑ h ∈ S.erase M, f h‖ ≤ ∑ h ∈ S.erase M, 2 * m * B ^ (h : ℕ) := by
          refine norm_sum_le_of_le _ fun h _ => ?_
          rw [hnorm, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          linarith [norm_sub_le (q (x h) 0) (q (y h) 0), hle (x h), hle (y h)]
      _ = 2 * m * ∑ j ∈ (S.erase M).image Fin.val, B ^ j := by
          rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h => Fin.ext h]
      _ ≤ 2 * m * ∑ j ∈ Finset.range M, B ^ j := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => pow_nonneg hB0 _)
            (by positivity)
          intro j hj
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hj
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hh
          exact Finset.mem_range.2
            (lt_of_le_of_ne (Fin.le_def.1 (S.le_max' h hmem)) fun e => hne (Fin.ext e))
  have hgeom : 2 * m * ∑ j ∈ Finset.range M, B ^ j < B ^ (M : ℕ) := by
    have h := geom_sum_mul B M
    have h0 : 0 ≤ ∑ j ∈ Finset.range M, B ^ j := Finset.sum_nonneg fun _ _ => pow_nonneg hB0 _
    have : (2 * m : ℝ) ≤ B - 1 := by rw [hB]; linarith
    nlinarith
  intro h0
  change ∑ h ∈ S, f h = 0 at h0
  rw [← Finset.add_sum_erase _ _ hMS] at h0
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at htop
  linarith

/-- The difference of two points of the product placement, over the coordinates that differ. -/
theorem prodPos_sub (t θ : Fin k → ℝ) (x y : Tup k m) (S : Finset (Fin k))
    (hS : ∀ h ∉ S, x h = y h) :
    prodPos k m t θ x - prodPos k m t θ y
      = ∑ h ∈ S, ((10 * m : ℝ) ^ (h : ℕ)) • rot (θ h) (q (x h) (t h) - q (y h) (t h)) := by
  simp only [prodPos, ← Finset.sum_sub_distrib, rot_sub, smul_sub]
  refine (Finset.sum_subset (Finset.subset_univ S) fun h _ hh => ?_).symm
  rw [hS h hh, sub_self]

theorem prodPos_injective (θ : Fin k → ℝ) : Function.Injective (prodPos k m 0 θ) := by
  intro x y e
  by_contra hne
  have hS : (Finset.univ.filter fun h => x h ≠ y h).Nonempty := by
    obtain ⟨h, hh⟩ := Function.ne_iff.1 hne
    exact ⟨h, by simpa using hh⟩
  apply sum_ne_zero x y θ _ hS (by simp)
  have := prodPos_sub 0 θ x y (Finset.univ.filter fun h => x h ≠ y h) (by simp)
  rw [e, sub_self] at this
  exact this.symm

theorem prod_bar (t θ : Fin k → ℝ) (x y : Tup k m) (h : Fin k) (hS : ∀ j, j ≠ h → x j = y j) :
    dist (prodPos k m t θ x) (prodPos k m t θ y)
      = (10 * m : ℝ) ^ (h : ℕ) * ‖q (x h) (t h) - q (y h) (t h)‖ := by
  rw [dist_eq_norm, prodPos_sub t θ x y {h} (fun j hj => hS j (by simpa using hj)),
    Finset.sum_singleton, norm_smul, norm_rot, Real.norm_of_nonneg (by positivity)]

theorem prod_sameBars (t t' θ θ' : Fin k → ℝ) (ht : ∀ h, |t h| < 1) (ht' : t' = 0) :
    SameBars (prodGraph k m) (prodPos k m t' θ) (prodPos k m t θ') := by
  rintro x y ⟨h, h1, h2⟩
  subst ht'
  rw [prod_bar _ _ _ _ h h2, prod_bar _ _ _ _ h h2, norm_bar_const h1 (ht h)]
  rfl

theorem moves_prod (hm : 1 ≤ m) (θ : Fin k → ℝ) (x y : Tup k m) (hxy : x ≠ y)
    (hn : ¬ (prodGraph k m).Adj x y) : Moves (prodGraph k m) (prodPos k m 0 θ) x y := by
  set S := Finset.univ.filter fun h => x h ≠ y h with hSdef
  have hS : S.Nonempty := by
    obtain ⟨h, hh⟩ := Function.ne_iff.1 hxy
    exact ⟨h, by simpa [S] using hh⟩
  obtain ⟨h, hh⟩ := hS
  have hxh : x h ≠ y h := by simpa [S] using hh
  have hB : (0 : ℝ) < (10 * m : ℝ) ^ (h : ℕ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact pow_pos (by linarith) _
  by_cases hone : ∀ j, j ≠ h → x j = y j
  · -- the tuples differ in one coordinate: vary its time
    have hcl : (x h).isLeft = (y h).isLeft := by
      by_contra hc
      exact hn ⟨h, hc, hone⟩
    refine moves_of_curve (fun s => prodPos k m (Function.update 0 h s) θ) ?_ ?_ ?_ ?_
    · refine continuous_pi fun z => ?_
      unfold prodPos
      refine continuous_finsetSum _ fun j _ => ?_
      have hu : Continuous fun s : ℝ => Function.update (0 : Fin k → ℝ) h s j :=
        (continuous_apply j).comp
          ((continuous_const (y := (0 : Fin k → ℝ))).update h continuous_id)
      exact (continuous_rot continuous_const ((continuous_q _).comp hu)).const_smul
        ((10 * m : ℝ) ^ (j : ℕ))
    · simp
    · filter_upwards [eventually_abs_sub_lt (0 : ℝ) one_pos] with s hs
      rw [sub_zero] at hs
      refine prod_sameBars _ _ _ _ (fun j => ?_) rfl
      by_cases hj : j = h
      · subst hj
        simpa using hs
      · simp [hj]
    · refine Eventually.frequently (f := 𝓝[≠] (0 : ℝ)) ?_ |>.filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,
        (eventually_abs_sub_lt (0 : ℝ) one_pos).filter_mono nhdsWithin_le_nhds] with s hs0 hs
      rw [sub_zero] at hs
      rw [prod_bar _ _ _ _ h hone, prod_bar _ _ _ _ h hone]
      simp only [Function.update_self, Pi.zero_apply]
      intro e
      exact norm_class_ne hcl hxh hs hs0 (mul_left_cancel₀ hB.ne' e)
  · -- at least two coordinates differ: rotate one summand
    push Not at hone
    obtain ⟨j, hjh, hj⟩ := hone
    have hrest : (S.erase h).Nonempty := ⟨j, Finset.mem_erase.2 ⟨hjh, by simpa [S] using hj⟩⟩
    set c := ∑ i ∈ S.erase h, ((10 * m : ℝ) ^ (i : ℕ)) • rot (θ i) (q (x i) 0 - q (y i) 0) with hc
    set d := ((10 * m : ℝ) ^ (h : ℕ)) • rot (θ h) (q (x h) 0 - q (y h) 0) with hd
    have hc0 : c ≠ 0 := sum_ne_zero x y θ _ hrest fun i hi => by
      simpa [S] using (Finset.mem_erase.1 hi).2
    have hd0 : d ≠ 0 := by
      have := sum_ne_zero x y θ {h} (Finset.singleton_nonempty h) (by simpa using hxh)
      rwa [Finset.sum_singleton] at this
    have dist_eq : ∀ s : ℝ, dist (prodPos k m 0 (Function.update θ h (s + θ h)) x)
        (prodPos k m 0 (Function.update θ h (s + θ h)) y) = ‖c + rot s d‖ := by
      intro s
      rw [dist_eq_norm, prodPos_sub _ _ x y S (by simp [S]), ← Finset.sum_erase_add _ _ hh]
      congr 2
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rfl
      · rw [hd, Function.update_self, rot_add, rot_smul]
        rfl
    refine moves_of_curve (fun s => prodPos k m 0 (Function.update θ h (s + θ h))) ?_ ?_ ?_ ?_
    · refine continuous_pi fun z => ?_
      unfold prodPos
      refine continuous_finsetSum _ fun i _ => ?_
      have hu : Continuous fun s : ℝ => Function.update θ h (s + θ h) i :=
        (continuous_apply i).comp
          ((continuous_const (y := θ)).update h (continuous_id.add continuous_const))
      exact (continuous_rot hu continuous_const).const_smul ((10 * m : ℝ) ^ (i : ℕ))
    · simp
    · exact Eventually.of_forall fun s => prod_sameBars _ _ _ _ (by simp) rfl
    · refine (norm_add_rot_frequently_ne hc0 hd0).mono fun s hs => ?_
      have h0 := dist_eq 0
      rw [zero_add, Function.update_eq_self, rot_zero] at h0
      rwa [dist_eq, h0]

/-! ### The choice of the angles -/

/-- The directions of the two axes and of all bars of `K_{m,m}` at time zero. -/
def dirs (m : ℕ) : Set Plane :=
  {pt 1 0, pt 0 1} ∪ Set.range fun a : Fin m × Fin m => pt (-idx a.1) (idx a.2)

theorem dirs_finite (m : ℕ) : (dirs m).Finite :=
  (Set.toFinite {pt 1 0, pt 0 1}).union (Set.finite_range _)

theorem ne_zero_of_mem_dirs {v : Plane} (hv : v ∈ dirs m) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  rcases hv with (rfl | rfl) | ⟨a, rfl⟩
  · simp
  · simp
  · right
    have := one_le_idx a.2
    simp
    linarith

theorem cross_rot_rot (a b : ℝ) (v w : Plane) :
    cross (rot a v) (rot b w)
      = Real.cos (b - a) * cross v w + Real.sin (b - a) * (v 0 * w 0 + v 1 * w 1) := by
  have h : rot b w = rot a (rot (b - a) w) := by
    rw [← rot_add, add_sub_cancel]
  rw [h, cross_rot]
  simp only [cross, rot, pt_zero, pt_one]
  ring

/-- A non-zero sinusoid has countably many zeros. -/
theorem countable_zeros {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    {s : ℝ | Real.cos s * a + Real.sin s * b = 0}.Countable := by
  by_cases he : {s : ℝ | Real.cos s * a + Real.sin s * b = 0} = ∅
  · rw [he]
    exact Set.countable_empty
  obtain ⟨s0, h0⟩ := Set.nonempty_iff_ne_empty.2 he
  refine (Set.countable_range fun n : ℤ => (n : ℝ) * Real.pi + s0).mono fun s hs => ?_
  have hs : Real.cos s * a + Real.sin s * b = 0 := hs
  have h0 : Real.cos s0 * a + Real.sin s0 * b = 0 := h0
  have key : Real.sin (s - s0) = 0 := by
    rw [Real.sin_sub]
    have ha : (Real.sin s * Real.cos s0 - Real.cos s * Real.sin s0) * a = 0 := by
      linear_combination Real.sin s * h0 - Real.sin s0 * hs
    have hb : (Real.sin s * Real.cos s0 - Real.cos s * Real.sin s0) * b = 0 := by
      linear_combination Real.cos s0 * hs - Real.cos s * h0
    rcases h with h | h
    · exact (mul_eq_zero.1 ha).resolve_right h
    · exact (mul_eq_zero.1 hb).resolve_right h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 key
  exact ⟨n, by simp only; linarith⟩

/-- The angles can be chosen so that no direction used in one coordinate is parallel to one used
in another. -/
theorem exists_angles (k m : ℕ) : ∃ θ : Fin k → ℝ, ∀ h h', h ≠ h' → ∀ v ∈ dirs m,
    ∀ w ∈ dirs m, cross (rot (θ h) v) (rot (θ h') w) ≠ 0 := by
  set bad : Set ℝ := ⋃ h : Fin k, ⋃ h' : Fin k, ⋃ (_ : h ≠ h'), ⋃ v ∈ dirs m, ⋃ w ∈ dirs m,
    {α | cross (rot ((h : ℕ) * α) v) (rot ((h' : ℕ) * α) w) = 0} with hbad
  have hc : bad.Countable := by
    refine Set.countable_iUnion fun h => Set.countable_iUnion fun h' =>
      Set.countable_iUnion fun hne => (dirs_finite m).countable.biUnion fun v hv =>
      (dirs_finite m).countable.biUnion fun w hw => ?_
    have hn : ((h' : ℕ) : ℝ) - (h : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun e => hne (Fin.ext (by exact_mod_cast e.symm))
    have hz : cross v w ≠ 0 ∨ v 0 * w 0 + v 1 * w 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      unfold cross at h1
      have : (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
        linear_combination
          (v 0 * w 1 - v 1 * w 0) * h1 + (v 0 * w 0 + v 1 * w 1) * h2
      have pos : ∀ z ∈ dirs m, 0 < z 0 ^ 2 + z 1 ^ 2 := by
        intro z hz
        rcases ne_zero_of_mem_dirs hz with h | h
        · have := sq_pos_of_ne_zero h
          nlinarith [sq_nonneg (z 1)]
        · have := sq_pos_of_ne_zero h
          nlinarith [sq_nonneg (z 0)]
      exact (mul_pos (pos v hv) (pos w hw)).ne' this
    refine ((countable_zeros hz).preimage (f := fun α : ℝ => (((h' : ℕ) : ℝ) - (h : ℕ)) * α)
      (mul_right_injective₀ hn)).mono fun α hα => ?_
    have hα : cross (rot ((h : ℕ) * α) v) (rot ((h' : ℕ) * α) w) = 0 := hα
    rw [cross_rot_rot, ← sub_mul] at hα
    exact hα
  obtain ⟨α, hα⟩ : ∃ α, α ∉ bad := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hc.mono fun x _ => h x)
  refine ⟨fun h => (h : ℕ) * α, fun h h' hne v hv w hw e => hα ?_⟩
  rw [hbad]
  simp only [Set.mem_iUnion]
  exact ⟨h, h', hne, v, hv, w, hw, e⟩

/-! ### Bars and lines at a vertex -/

/-- The bar direction from a label of one class to a label of the other. -/
theorem bar_dir (u : Label m) (j : Fin m) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v ∈ dirs m, q (opp u j) 0 - q u 0 = c • v := by
  rcases u with i | i
  · refine ⟨1, one_ne_zero, pt (-idx i) (idx j), Or.inr ⟨(i, j), rfl⟩, ?_⟩
    ext l
    fin_cases l <;> simp [opp, q_zero_inl, q_zero_inr]
  · refine ⟨-1, by norm_num, pt (-idx j) (idx i), Or.inr ⟨(j, i), rfl⟩, ?_⟩
    ext l
    fin_cases l <;> simp [opp, q_zero_inl, q_zero_inr]

/-- The direction between two neighbouring labels in the same class is an axis. -/
theorem axis_dir (u : Label m) {i j : Fin m} (hij : i ≠ j) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v ∈ dirs m, q (opp u j) 0 - q (opp u i) 0 = c • v := by
  have h : idx j - idx i ≠ 0 := sub_ne_zero.2 fun h => hij (idx_inj h).symm
  rcases u with a | a
  · refine ⟨_, h, pt 0 1, Or.inl (by simp), ?_⟩
    ext l
    fin_cases l <;> simp [opp, q_zero_inr]
  · refine ⟨_, h, pt 1 0, Or.inl (by simp), ?_⟩
    ext l
    fin_cases l <;> simp [opp, q_zero_inl]

theorem prod_nb_sub (θ : Fin k → ℝ) (x : Tup k m) (h : Fin k) (j : Fin m) :
    prodPos k m 0 θ (nb x (h, j)) - prodPos k m 0 θ x
      = ((10 * m : ℝ) ^ (h : ℕ)) • rot (θ h) (q (opp (x h) j) 0 - q (x h) 0) := by
  rw [prodPos_sub 0 θ (nb x (h, j)) x {h}]
  · simp [nb]
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    simp [nb, hi]

theorem prod_nb_sub_nb (θ : Fin k → ℝ) (x : Tup k m) (h : Fin k) (i j : Fin m) :
    prodPos k m 0 θ (nb x (h, j)) - prodPos k m 0 θ (nb x (h, i))
      = ((10 * m : ℝ) ^ (h : ℕ)) • rot (θ h) (q (opp (x h) j) 0 - q (opp (x h) i) 0) := by
  rw [prodPos_sub 0 θ (nb x (h, j)) (nb x (h, i)) {h}]
  · simp [nb]
  · intro l hl
    simp only [Finset.mem_singleton] at hl
    simp [nb, hl]

variable {θ : Fin k → ℝ}

/-- No two bars at a vertex of the product are collinear. -/
theorem prod_bars (hm : 1 ≤ m) (hθ : ∀ h h', h ≠ h' → ∀ v ∈ dirs m, ∀ w ∈ dirs m,
      cross (rot (θ h) v) (rot (θ h') w) ≠ 0)
    (v x y : Tup k m) (hx : (prodGraph k m).Adj v x) (hy : (prodGraph k m).Adj v y)
    (hxy : x ≠ y) :
    cross (prodPos k m 0 θ x - prodPos k m 0 θ v) (prodPos k m 0 θ y - prodPos k m 0 θ v)
      ≠ 0 := by
  obtain ⟨⟨h, i⟩, rfl⟩ := (adj_iff_nb _ _).1 hx
  obtain ⟨⟨h', j⟩, rfl⟩ := (adj_iff_nb _ _).1 hy
  have hB : ∀ l : ℕ, (10 * m : ℝ) ^ l ≠ 0 := by
    intro l
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact pow_ne_zero _ (by linarith)
  rw [prod_nb_sub, prod_nb_sub, cross_smul]
  refine mul_ne_zero (mul_ne_zero (hB _) (hB _)) ?_
  by_cases hh : h = h'
  · subst hh
    have hij : i ≠ j := fun e => hxy (by rw [e])
    rw [cross_rot]
    have hd : idx i - idx j ≠ 0 := sub_ne_zero.2 fun e => hij (idx_inj e)
    rcases v h with a | a
    · have e : cross (q (opp (.inl a) i) 0 - q (.inl a) 0) (q (opp (.inl a) j) 0 - q (.inl a) 0)
          = idx a * (idx i - idx j) := by
        simp [opp, q_zero_inl, q_zero_inr, cross]
        ring
      rw [e]
      exact mul_ne_zero (by linarith [one_le_idx a]) hd
    · have e : cross (q (opp (.inr a) i) 0 - q (.inr a) 0) (q (opp (.inr a) j) 0 - q (.inr a) 0)
          = -(idx a * (idx i - idx j)) := by
        simp [opp, q_zero_inl, q_zero_inr, cross]
        ring
      rw [e]
      exact neg_ne_zero.2 (mul_ne_zero (by linarith [one_le_idx a]) hd)
  · obtain ⟨c, hc, w, hw, e⟩ := bar_dir (v h) i
    obtain ⟨c', hc', w', hw', e'⟩ := bar_dir (v h') j
    rw [e, e', rot_smul, rot_smul, cross_smul]
    exact mul_ne_zero (mul_ne_zero hc hc') (hθ h h' hh w hw w' hw')

/-- A line contains at most `m + k - 1` neighbours of a vertex of the product. -/
theorem prod_line (hm : 1 ≤ m) (hk : 1 ≤ k) (hθ : ∀ h h', h ≠ h' → ∀ v ∈ dirs m,
      ∀ w ∈ dirs m, cross (rot (θ h) v) (rot (θ h') w) ≠ 0)
    (x : Tup k m) {s : Set Plane} (hs : Collinear ℝ s) :
    {y ∈ (prodGraph k m).neighborSet x | prodPos k m 0 θ y ∈ s}.ncard ≤ m + k - 1 := by
  classical
  set T : Finset (Fin k × Fin m) :=
    Finset.univ.filter fun a => prodPos k m 0 θ (nb x a) ∈ s with hT
  have hset : {y ∈ (prodGraph k m).neighborSet x | prodPos k m 0 θ y ∈ s} = nb x '' T := by
    ext y
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, adj_iff_nb, hT, Set.mem_image,
      Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, h, rfl⟩
    · rintro ⟨a, h, rfl⟩
      exact ⟨⟨a, rfl⟩, h⟩
  rw [hset, Set.ncard_image_of_injective _ (nb_injective x), Set.ncard_coe_finset]
  -- the fibres of `T` over the coordinates
  set F : Fin k → Finset (Fin k × Fin m) := fun h => T.filter fun a => a.1 = h with hF
  have hsum : T.card = ∑ h, (F h).card :=
    Finset.card_eq_sum_card_fiberwise fun a _ => Finset.mem_univ a.1
  have hFm : ∀ h, (F h).card ≤ m := by
    intro h
    have : F h ⊆ Finset.univ.image fun j : Fin m => (h, j) := by
      intro a ha
      have := (Finset.mem_filter.1 ha).2
      exact Finset.mem_image.2 ⟨a.2, Finset.mem_univ _, by rw [← this]⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  have htwo : ∀ h, 1 < (F h).card → ∃ c : ℝ, c ≠ 0 ∧ ∃ v ∈ dirs m, ∃ y ∈ s, ∃ z ∈ s,
      z - y = c • rot (θ h) v := by
    intro h hh
    obtain ⟨⟨a, i⟩, ha, ⟨b, j⟩, hb, hab⟩ := Finset.one_lt_card.1 hh
    obtain ⟨ha1, rfl⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    dsimp only at hb2 hab hh
    subst b
    have hij : i ≠ j := fun e => hab (by rw [e])
    obtain ⟨c, hc, v, hv, e⟩ := axis_dir (x a) hij
    have hB : (10 * m : ℝ) ^ (a : ℕ) ≠ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact pow_ne_zero _ (by linarith)
    refine ⟨_, mul_ne_zero hB hc, v, hv, _, (Finset.mem_filter.1 ha1).2, _,
      (Finset.mem_filter.1 hb1).2, ?_⟩
    rw [prod_nb_sub_nb, e, rot_smul, smul_smul]
  have huniq : ∀ h h', 1 < (F h).card → 1 < (F h').card → h = h' := by
    intro h h' h1 h2
    by_contra hne
    obtain ⟨c, hc, v, hv, y, hy, z, hz, e⟩ := htwo h h1
    obtain ⟨c', hc', v', hv', y', hy', z', hz', e'⟩ := htwo h' h2
    have := cross_eq_zero_of_collinear hs hy hz hy' hz'
    rw [e, e', cross_smul] at this
    exact mul_ne_zero (mul_ne_zero hc hc') (hθ h h' hne v hv v' hv') this
  obtain ⟨h0, h0'⟩ : ∃ h0 : Fin k, ∀ h, h ≠ h0 → (F h).card ≤ 1 := by
    by_cases h : ∃ h, 1 < (F h).card
    · obtain ⟨h0, h0'⟩ := h
      exact ⟨h0, fun h hne => not_lt.1 fun hh => hne (huniq h h0 hh h0')⟩
    · push Not at h
      exact ⟨⟨0, hk⟩, fun j _ => h j⟩
  have hrest : ∑ h ∈ Finset.univ.erase h0, (F h).card ≤ k - 1 := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase h0) (fun h => (F h).card) 1
      fun h hh => h0' h (Finset.ne_of_mem_erase hh)
    simpa [Finset.card_erase_of_mem] using this
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ h0)]
  have := hFm h0
  omega

/-- **The product construction.** For `k ≥ 2` and `m ≥ 2` there are angles for which the
`k`-fold product of `K_{m,m}` has an injective placement with: a bipartite graph on `(2m)^k`
vertices, all of degree `km`, with `kmn/2` bars; no two bars at a vertex collinear; at most
`m + k - 1` neighbours of a vertex on any line (so not all of them); and every subframework on at
least three vertices flexible. -/
theorem product_frameworks (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ p : Tup k m → Plane,
      Function.Injective p ∧ (prodGraph k m).Colorable 2 ∧
      Fintype.card (Tup k m) = (2 * m) ^ k ∧
      (∀ x, (prodGraph k m).degree x = k * m) ∧
      2 * (prodGraph k m).edgeSet.ncard = k * m * (2 * m) ^ k ∧
      (∀ v x y, (prodGraph k m).Adj v x → (prodGraph k m).Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set Plane)) ∧
      (∀ x (s : Set Plane), Collinear ℝ s →
        {y ∈ (prodGraph k m).neighborSet x | p y ∈ s}.ncard ≤ m + k - 1) ∧
      (∀ x, ¬ Collinear ℝ (p '' (prodGraph k m).neighborSet x)) ∧
      ∀ H : (prodGraph k m).Subgraph, 3 ≤ H.verts.ncard →
        Flexible H.coe (fun v => p v.val) := by
  obtain ⟨θ, hθ⟩ := exists_angles k m
  have hm1 : 1 ≤ m := by omega
  have hline := fun (x : Tup k m) (s : Set Plane) (hs : Collinear ℝ s) =>
    prod_line hm1 (by omega) hθ x hs
  refine ⟨prodPos k m 0 θ, prodPos_injective θ, prodGraph_colorable k m, card_tup,
    prodGraph_degree, prodGraph_edges, ?_, hline, ?_, ?_⟩
  · intro v x y hx hy hxy
    exact not_collinear_of_cross (prod_bars hm1 hθ v x y hx hy hxy)
  · intro x h
    have h1 := hline x _ h
    have h2 : {y ∈ (prodGraph k m).neighborSet x |
        prodPos k m 0 θ y ∈ prodPos k m 0 θ '' (prodGraph k m).neighborSet x}
          = (prodGraph k m).neighborSet x := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_image_of_mem _ h⟩⟩
    rw [h2, ← (prodGraph k m).coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree, prodGraph_degree] at h1
    have : m + k ≤ k * m := by
      have := Nat.mul_le_mul hk (le_refl m)
      have := Nat.mul_le_mul (le_refl k) hm
      omega
    omega
  · exact fun H hH => flexible_of_moves ((prodGraph_colorable k m).cliqueFree (by norm_num))
      (moves_prod hm1 θ) H hH

/-- The number of bars of the product is `(k/4) n^(1 + 1/k)`. -/
theorem prod_edges_rpow (k m : ℕ) (hk : 1 ≤ k) :
    ((prodGraph k m).edgeSet.ncard : ℝ)
      = k / 4 * (((2 * m) ^ k : ℕ) : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  have h : (((2 * m) ^ k : ℕ) : ℝ) ^ (1 + 1 / (k : ℝ)) = (2 * m : ℝ) ^ (k + 1) := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have e := congrArg (fun n : ℕ => (n : ℝ)) (prodGraph_edges (k := k) (m := m))
  push_cast at e
  rw [h, pow_succ]
  linear_combination e / 2

/-- **The case `k = 6`.** There are `(3/2) n^(7/6)` bars, and every line contains at most a
fraction `(m + 5) / (6m)` of the neighbours of any vertex. -/
theorem product_six (m : ℕ) (hm : 2 ≤ m) :
    ∃ p : Tup 6 m → Plane,
      Function.Injective p ∧ (prodGraph 6 m).Colorable 2 ∧
      Fintype.card (Tup 6 m) = (2 * m) ^ 6 ∧
      ((prodGraph 6 m).edgeSet.ncard : ℝ)
        = 3 / 2 * (((2 * m) ^ 6 : ℕ) : ℝ) ^ (7 / 6 : ℝ) ∧
      (∀ v x y, (prodGraph 6 m).Adj v x → (prodGraph 6 m).Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set Plane)) ∧
      (∀ x (s : Set Plane), Collinear ℝ s →
        ({y ∈ (prodGraph 6 m).neighborSet x | p y ∈ s}.ncard : ℝ)
          ≤ (m + 5) / (6 * m) * (prodGraph 6 m).degree x) ∧
      ∀ H : (prodGraph 6 m).Subgraph, 3 ≤ H.verts.ncard →
        Flexible H.coe (fun v => p v.val) := by
  obtain ⟨p, h1, h2, h3, h4, -, h6, h7, -, h9⟩ := product_frameworks 6 m (by norm_num) hm
  refine ⟨p, h1, h2, h3, ?_, h6, fun x s hs => ?_, h9⟩
  · rw [prod_edges_rpow 6 m (by norm_num)]
    norm_num
  · have hle : ({y ∈ (prodGraph 6 m).neighborSet x | p y ∈ s}.ncard : ℝ) ≤ m + 5 := by
      exact_mod_cast h7 x s hs
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 0 < m := by omega
      positivity
    have e : (m + 5 : ℝ) / (6 * m) * ((6 * m : ℕ) : ℝ) = m + 5 := by
      push_cast
      field_simp
    rw [h4, e]
    exact hle

/-- The fraction `(m + 5) / (6m)` is `1/6 + o(1)`. -/
theorem fraction_tendsto :
    Tendsto (fun m : ℕ => ((m : ℝ) + 5) / (6 * m)) atTop (𝓝 (1 / 6)) := by
  have h : Tendsto (fun m : ℕ => 1 / 6 + 5 / 6 * (1 / (m : ℝ))) atTop (𝓝 (1 / 6 + 5 / 6 * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_add _
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  field_simp

end Product

/-! ### Further claims of the written pages -/

section Further
open scoped Topology RealInnerProductSpace
open Filter


/-! ### The mission goal, with the mission's own definition -/

def MissionFlexible {V : Type*} (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ q ∈ U,
    (∀ u v, G.Adj u v → dist (q u) (q v) = dist (p u) (p v)) ∧
    ∃ u v, u ≠ v ∧ dist (q u) (q v) ≠ dist (p u) (p v)

theorem mission_goal (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : SimpleGraph (Fin (4 * m))) (p : Fin (4 * m) → EuclideanSpace ℝ (Fin 2)),
      Function.Injective p ∧ G.Colorable 2 ∧
      G.edgeSet.ncard = 2 * m ^ 2 + 2 * m ∧
      (∀ v, ¬ Collinear ℝ (p '' G.neighborSet v)) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ H : G.Subgraph, 3 ≤ H.verts.ncard →
        MissionFlexible H.coe (fun v => p v.val) :=
  dense_flexible_frameworks m hm

/-! ### Within-class distances -/

theorem class_formula {x y s : ℝ} (hx : 0 < x + s) (hy : 0 < y + s) :
    |√(x + s) - √(y + s)| = |x - y| / (√(x + s) + √(y + s)) := by
  have h : 0 < √(x + s) + √(y + s) := by
    have := Real.sqrt_pos.2 hx
    positivity
  rw [eq_div_iff h.ne', ← abs_of_pos h, ← abs_mul]
  congr 1
  linear_combination Real.sq_sqrt hx.le - Real.sq_sqrt hy.le

theorem dist_a {m : ℕ} (i j : Fin m) {t : ℝ} (ht : |t| < 1) :
    ‖q (.inl i) t - q (.inl j) t‖
      = |idx i ^ 2 - idx j ^ 2| / (√(idx i ^ 2 + t) + √(idx j ^ 2 + t)) := by
  obtain ⟨h1, -⟩ := abs_lt.1 ht
  simp only [q, Sum.elim_inl, norm_pt_left]
  exact class_formula (by nlinarith [one_le_idx i]) (by nlinarith [one_le_idx j])

theorem dist_b {m : ℕ} (i j : Fin m) {t : ℝ} (ht : |t| < 1) :
    ‖q (.inr i) t - q (.inr j) t‖
      = |idx i ^ 2 - idx j ^ 2| / (√(idx i ^ 2 - t) + √(idx j ^ 2 - t)) := by
  obtain ⟨-, h2⟩ := abs_lt.1 ht
  simp only [q, Sum.elim_inr, norm_pt_right, sub_eq_add_neg (idx _ ^ 2) t]
  exact class_formula (by nlinarith [one_le_idx i]) (by nlinarith [one_le_idx j])

theorem denominator_strictMono {x y : ℝ} :
    StrictMonoOn (fun s => √(x + s) + √(y + s)) {s | 0 < x + s ∧ 0 < y + s} := by
  intro a ha b _ hab
  exact add_lt_add (Real.sqrt_lt_sqrt ha.1.le (by linarith))
    (Real.sqrt_lt_sqrt ha.2.le (by linarith))

/-! ### The two-copy placement -/

theorem two_squares (m : ℕ) (u : Label m) (k : Fin 2) :
    two m (0, u) k ∈ Set.Icc (0 : ℝ) m ∧ two m (1, u) k ∈ Set.Icc (4 * m : ℝ) (5 * m) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have key : ∀ i : Fin m, idx i ∈ Set.Icc (0 : ℝ) m :=
    fun i => ⟨zero_le_one.trans (one_le_idx i), idx_le i⟩
  have z : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, hm⟩
  have sh : ∀ r ∈ Set.Icc (0 : ℝ) m, r + 4 * m ∈ Set.Icc (4 * m : ℝ) (5 * m) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have o0 : off m 0 = 0 := by simp [off]
  have o1 : off m 1 = 4 * m := by simp [off]
  rcases u with i | i
  · simp only [two_inl, o0, o1, add_zero]
    fin_cases k
    exacts [⟨key i, sh _ (key i)⟩, ⟨z, by simpa using sh 0 z⟩]
  · simp only [two_inr, o0, o1, add_zero]
    fin_cases k
    exacts [⟨z, by simpa using sh 0 z⟩, ⟨key i, sh _ (key i)⟩]

theorem two_sameBars (m : ℕ) {t : ℝ} (ht : |t| < 1) (θ : ℝ) :
    SameBars (twoGraph m) (two m) (twoPos m t θ) := by
  rintro ⟨d, a⟩ ⟨d', b⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · dsimp only at h1 h2
    subst h1
    simp only [two, twoPos, rot_zero]
    split_ifs <;> (rw [dist_add_right, dist_add_right, dist_eq_norm, dist_eq_norm]
                   exact norm_bar_const h2 ht)
  · dsimp only at h1 h2
    subst h2
    simp only [two, twoPos, rot_zero]
    fin_cases d <;> fin_cases d' <;> first
      | exact absurd rfl h1
      | simp [dist_eq_norm]

theorem matching_length (m : ℕ) (u : Label m) (t θ : ℝ) :
    dist (twoPos m t θ (1, u)) (twoPos m t θ (0, u)) = ‖shift m‖ := by
  simp [twoPos, dist_eq_norm]

theorem two_eventually_injective (m : ℕ) :
    ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), Function.Injective (twoPos m x.1 x.2) := by
  have hc : Continuous fun x : ℝ × ℝ => twoPos m x.1 x.2 := by
    refine continuous_pi fun z => ?_
    unfold twoPos
    refine ((continuous_q _).comp continuous_fst).add ?_
    split_ifs <;> fun_prop
  exact hc.continuousAt.eventually (eventually_injective (two_injective m))

theorem slope_original (m : ℕ) (c : Fin 2) (i j : Fin m) :
    two m (c, .inr j) - two m (c, .inl i) = pt (-idx i) (idx j) := by
  rw [two_inl, two_inr]
  ext k
  fin_cases k <;> simp

theorem slope_matching (m : ℕ) (u : Label m) : two m (1, u) - two m (0, u) = shift m := by
  simp [two, twoPos]

theorem copy_neighbors_on_axis (m : ℕ) (c : Fin 2) (i : Fin m) :
    (∀ j : Fin m, two m (c, .inr j) 0 = off m c) ∧
    (∀ j : Fin m, two m (c, .inl j) 1 = off m c) ∧
    (∀ c', c' ≠ c → two m (c', .inl i) 0 ≠ off m c ∧ two m (c', .inr i) 1 ≠ off m c) := by
  refine ⟨fun j => by simp [two_inr], fun j => by simp [two_inl], fun c' hc => ?_⟩
  have h1 := one_le_idx i
  have h2 := idx_le i
  rw [two_inl, two_inr]
  revert hc
  fin_cases c <;> fin_cases c' <;> simp [off] <;> intro h <;> linarith

theorem cross_identity (c d : Plane) (s : ℝ) :
    ‖c + rot s d‖ ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪c, rot s d⟫ := by
  rw [norm_add_sq_real, norm_rot]
  ring

/-- The matching carries `2m` bars, the two copies the other `2m²`. -/
theorem two_edge_split (m : ℕ) :
    (Set.range fun u : Label m => s(((0 : Fin 2), u), ((1 : Fin 2), u))).ncard = 2 * m ∧
    ((twoGraph m).edgeSet \
      Set.range fun u : Label m => s(((0 : Fin 2), u), ((1 : Fin 2), u))).ncard = 2 * m ^ 2 := by
  have h1 : (Set.range fun u : Label m => s(((0 : Fin 2), u), ((1 : Fin 2), u))).ncard = 2 * m := by
    rw [Set.ncard_range_of_injective, Nat.card_eq_fintype_card]
    · simp [two_mul]
    · intro u v h
      simpa using h
  refine ⟨h1, ?_⟩
  have h2 : (Set.range fun u : Label m => s(((0 : Fin 2), u), ((1 : Fin 2), u)))
      ⊆ (twoGraph m).edgeSet := by
    rintro _ ⟨u, rfl⟩
    exact Or.inr ⟨by simp, rfl⟩
  rw [Set.ncard_sdiff h2 (Set.toFinite _), twoGraph_edges, h1]
  omega

/-- A continuous motion for every non-edge. -/
theorem two_motion (m : ℕ) (hm : 1 ≤ m) (x y : Two m) (hxy : x ≠ y)
    (hn : ¬ (twoGraph m).Adj x y) :
    ∃ γ : ℝ → Two m → Plane, Continuous γ ∧ γ 0 = two m ∧
      (∀ᶠ s in 𝓝 0, SameBars (twoGraph m) (two m) (γ s)) ∧
      ∃ᶠ s in 𝓝 0, dist (γ s x) (γ s y) ≠ dist (two m x) (two m y) := by
  obtain ⟨c, u⟩ := x
  obtain ⟨c', v⟩ := y
  have bars : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 := by
    filter_upwards [eventually_abs_sub_lt (0 : ℝ) one_pos] with t ht
    rwa [sub_zero] at ht
  by_cases hc : c = c'
  · subst hc
    have huv : u ≠ v := fun h => hxy (h ▸ rfl)
    have hcl : u.isLeft = v.isLeft := by
      by_contra h
      exact hn (Or.inl ⟨rfl, h⟩)
    refine ⟨fun t => twoPos m t 0, continuous_pi fun x => (continuous_q x.2).add continuous_const,
      rfl, bars.mono fun t ht => two_sameBars m ht 0, ?_⟩
    refine Eventually.frequently (f := 𝓝[≠] (0 : ℝ)) ?_ |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, bars.filter_mono nhdsWithin_le_nhds] with t ht0 ht
    simp only [two, twoPos]
    rw [dist_add_right, dist_add_right, dist_eq_norm, dist_eq_norm]
    exact norm_class_ne hcl huv ht ht0
  · have huv : u ≠ v := fun h => hn (Or.inr ⟨hc, h⟩)
    have hγ : Continuous fun θ => twoPos m 0 θ := by
      refine continuous_pi fun x => ?_
      unfold twoPos
      split_ifs <;> fun_prop
    have hne : ∀ u v : Label m, u ≠ v → ∃ᶠ θ in 𝓝 (0 : ℝ),
        dist (twoPos m 0 θ (1, u)) (twoPos m 0 θ (0, v)) ≠ dist (two m (1, u)) (two m (0, v)) := by
      intro u v hne
      have hc : q u 0 - q v 0 ≠ 0 := sub_ne_zero.2 fun h => hne (q_zero_injective m h)
      have hd : shift m ≠ 0 := by
        intro h
        have := congrArg (fun z : Plane => z 0) h
        simp [shift] at this
        omega
      refine (norm_add_rot_frequently_ne hc hd).mono fun θ hθ => ?_
      have e : ∀ θ, dist (twoPos m 0 θ (1, u)) (twoPos m 0 θ (0, v))
          = ‖q u 0 - q v 0 + rot θ (shift m)‖ := by
        intro θ
        simp only [twoPos, one_ne_zero, ite_false, ite_true, add_zero, dist_eq_norm]
        rw [add_sub_right_comm]
      rw [two, e, e, rot_zero]
      exact hθ
    refine ⟨_, hγ, rfl, Eventually.of_forall fun θ => two_sameBars m (by simp) θ, ?_⟩
    have : (c = 1 ∧ c' = 0) ∨ (c = 0 ∧ c' = 1) := by
      revert hc
      fin_cases c <;> fin_cases c' <;> simp
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne u v huv
    · refine (hne v u huv.symm).mono fun θ h => ?_
      rwa [dist_comm, dist_comm (two m _)]

/-! ### Product: lines at a vertex and bar lengths -/

theorem prod_nb_line {k m : ℕ} (θ : Fin k → ℝ) (x : Tup k m) (h : Fin k) (i : Fin m) :
    ∃ v ∈ ({pt 1 0, pt 0 1} : Set Plane), ∀ j : Fin m, ∃ r : ℝ,
      prodPos k m 0 θ (nb x (h, j))
        = r • rot (θ h) v + prodPos k m 0 θ (nb x (h, i)) := by
  have key : ∃ v ∈ ({pt 1 0, pt 0 1} : Set Plane), ∀ j : Fin m, ∃ c : ℝ,
      q (opp (x h) j) 0 - q (opp (x h) i) 0 = c • v := by
    rcases x h with a | a
    · refine ⟨pt 0 1, by simp, fun j => ⟨idx j - idx i, ?_⟩⟩
      ext l
      fin_cases l <;> simp [opp, q_zero_inr]
    · refine ⟨pt 1 0, by simp, fun j => ⟨idx j - idx i, ?_⟩⟩
      ext l
      fin_cases l <;> simp [opp, q_zero_inl]
  obtain ⟨v, hv, hc⟩ := key
  refine ⟨v, hv, fun j => ?_⟩
  obtain ⟨c, e⟩ := hc j
  refine ⟨(10 * m : ℝ) ^ (h : ℕ) * c, ?_⟩
  rw [← sub_eq_iff_eq_add, prod_nb_sub_nb, e, rot_smul, smul_smul]

theorem prod_nb_collinear {k m : ℕ} (θ : Fin k → ℝ) (x : Tup k m) (h : Fin k) :
    Collinear ℝ (Set.range fun j : Fin m => prodPos k m 0 θ (nb x (h, j))) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [Set.range_eq_empty]
    exact collinear_empty ℝ _
  obtain ⟨v, -, hv⟩ := prod_nb_line θ x h ⟨0, hm⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨prodPos k m 0 θ (nb x (h, ⟨0, hm⟩)), rot (θ h) v, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hv j

/-- A line containing no whole coordinate class has at most `k` neighbours. -/
theorem prod_other_line {k m : ℕ} (θ : Fin k → ℝ) (x : Tup k m) (a b : Plane)
    (hdist : ∀ h : Fin k, ∃ j : Fin m, prodPos k m 0 θ (nb x (h, j)) ∉ line[ℝ, a, b]) :
    {y ∈ (prodGraph k m).neighborSet x | prodPos k m 0 θ y ∈ line[ℝ, a, b]}.ncard ≤ k := by
  set S := {y ∈ (prodGraph k m).neighborSet x | prodPos k m 0 θ y ∈ line[ℝ, a, b]} with hS
  have hch : ∀ y ∈ S, ∃ c : Fin k × Fin m, y = nb x c := fun y hy => (adj_iff_nb _ _).1 hy.1
  rcases S.eq_empty_or_nonempty with he | ⟨y0, hy0⟩
  · simp [he]
  have : Nonempty (Fin k × Fin m) := ⟨(hch y0 hy0).choose⟩
  choose! f hf using hch
  have inj : Set.InjOn (fun y => (f y).1) S := by
    intro y hy z hz e
    by_contra hne
    have ey := hf y hy
    have ez := hf z hz
    set h := (f y).1 with hh
    have ey' : y = nb x (h, (f y).2) := ey
    have ez' : z = nb x (h, (f z).2) := by
      have e' : h = (f z).1 := e
      rw [e']
      exact ez
    have py : prodPos k m 0 θ (nb x (h, (f y).2)) ∈ line[ℝ, a, b] := ey' ▸ hy.2
    have pz : prodPos k m 0 θ (nb x (h, (f z).2)) ∈ line[ℝ, a, b] := ez' ▸ hz.2
    have pne : prodPos k m 0 θ (nb x (h, (f y).2)) ≠ prodPos k m 0 θ (nb x (h, (f z).2)) := by
      rw [← ey', ← ez']
      exact fun e => hne (prodPos_injective θ e)
    obtain ⟨j, hj⟩ := hdist h
    have hc := prod_nb_collinear θ x h
    have h1 := hc.mem_affineSpan_of_mem_of_ne (p₁ := prodPos k m 0 θ (nb x (h, (f y).2)))
      (p₂ := prodPos k m 0 θ (nb x (h, (f z).2))) (p₃ := prodPos k m 0 θ (nb x (h, j)))
      ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ pne
    exact hj (affineSpan_pair_le_of_mem_of_mem py pz h1)
  have := Set.ncard_le_ncard_of_injOn (fun y => (f y).1) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) inj (Set.toFinite _)
  simpa using this

theorem prod_collinear_triple {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m) (θ : Fin k → ℝ) :
    ∃ x y z : Tup k m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Collinear ℝ ({prodPos k m 0 θ x, prodPos k m 0 θ y, prodPos k m 0 θ z} : Set Plane) := by
  set h : Fin k := ⟨0, by omega⟩
  set v : Tup k m := fun _ => .inl ⟨0, by omega⟩
  refine ⟨nb v (h, ⟨0, by omega⟩), nb v (h, ⟨1, by omega⟩), nb v (h, ⟨2, by omega⟩),
    (nb_injective v).ne (by simp), (nb_injective v).ne (by simp), (nb_injective v).ne (by simp),
    (prod_nb_collinear θ v h).subset ?_⟩
  rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

theorem prod_bar_lengths {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (θ : Fin k → ℝ) :
    ∃ x y x' y' : Tup k m, (prodGraph k m).Adj x y ∧ (prodGraph k m).Adj x' y' ∧
      dist (prodPos k m 0 θ x) (prodPos k m 0 θ y)
        ≠ dist (prodPos k m 0 θ x') (prodPos k m 0 θ y') := by
  set h : Fin k := ⟨0, by omega⟩
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  set v : Tup k m := fun _ => .inl i
  have len : ∀ l : Fin m, dist (prodPos k m 0 θ v) (prodPos k m 0 θ (nb v (h, l))) ^ 2
      = idx i ^ 2 + idx l ^ 2 := by
    intro l
    rw [prod_bar _ _ _ _ h (fun a ha => by simp [nb, ha]), Pi.zero_apply]
    have e : nb v (h, l) h = .inr l := by simp [nb, opp, v]
    rw [e]
    simp only [h, pow_zero, one_mul, v]
    exact norm_sq_bar i l (by simp)
  refine ⟨v, nb v (h, i), v, nb v (h, j), (adj_iff_nb _ _).2 ⟨_, rfl⟩,
    (adj_iff_nb _ _).2 ⟨_, rfl⟩, fun e => ?_⟩
  have := congrArg (· ^ 2) e
  simp only [len] at this
  norm_num [idx, i, j] at this

/-! ### SOURCES.md: from three to four vertices -/

theorem half_density {C : ℝ} (hC : 0 < C) (C0 β α : ℝ) (hα : 1 / 2 < α) :
    ∀ᶠ n : ℕ in atTop,
      C0 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ^ β ≤ C * (n : ℝ) ^ (1 + α) / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop β (s := α - 1 / 2) (by linarith)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hc : 0 < C / (2 * (|C0| + 1)) := by positivity
  filter_upwards [h.bound hc, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  simp only [Function.comp] at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  have e : (n : ℝ) ^ (1 + α) = (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (α - 1 / 2) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hA := Real.rpow_nonneg hn0.le (3 / 2 : ℝ)
  have hB := Real.rpow_nonneg hn0.le (α - 1 / 2)
  have hL := Real.rpow_nonneg hlog β
  have key : (|C0| + 1) * Real.log n ^ β ≤ C / 2 * (n : ℝ) ^ (α - 1 / 2) := by
    have := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ |C0| + 1 by positivity)
    refine this.trans_eq ?_
    have : |C0| + 1 ≠ 0 := by positivity
    field_simp
  rw [e]
  have h2 : C0 * Real.log n ^ β ≤ (|C0| + 1) * Real.log n ^ β :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C0]) hL
  have := mul_le_mul_of_nonneg_left (h2.trans key) hA
  linear_combination this

/-- The earlier theorem of Raz and Solymosi, as a hypothesis, yields four-vertex rigid parts. -/
theorem four_of_razSolymosi {C0 β : ℝ} {N0 : ℕ}
    (RS : ∀ n ≥ N0, ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Plane), Function.Injective p →
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ ({p x, p y, p z} : Set Plane)) →
      C0 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ^ β ≤ G.edgeSet.ncard →
      ∃ H : G.Subgraph, 3 ≤ H.verts.ncard ∧ Rigid H.coe (fun v => p v.val))
    {α C : ℝ} (hα : 1 / 2 < α) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Plane), Function.Injective p →
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ ({p x, p y, p z} : Set Plane)) →
      C * (n : ℝ) ^ (1 + α) ≤ G.edgeSet.ncard →
      ∃ H : G.Subgraph, 4 ≤ H.verts.ncard ∧ Rigid H.coe (fun v => p v.val) := by
  obtain ⟨N1, h1⟩ := eventually_atTop.1 (half_density hC C0 β α hα)
  refine ⟨max N0 N1, fun n hn G p hp hgp hE => ?_⟩
  obtain ⟨B, hBG, hcol, hhalf⟩ := exists_bipartite_half G
  have hB : C0 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ^ β ≤ B.edgeSet.ncard := by
    have : (G.edgeSet.ncard : ℝ) ≤ 2 * B.edgeSet.ncard := by exact_mod_cast hhalf
    have := h1 n (le_trans (le_max_right _ _) hn)
    linarith
  obtain ⟨H, hH, hR⟩ := RS n (le_trans (le_max_left _ _) hn) B p hp hgp hB
  have h4 := four_le_of_rigid hp (hcol.cliqueFree (by norm_num)) H hH hR
  let H' : G.Subgraph :=
    { verts := H.verts
      Adj := H.Adj
      adj_sub := fun h => hBG (H.adj_sub h)
      edge_vert := H.edge_vert
      symm := H.symm }
  have hle : H.coe ≤ H'.coe := fun _ _ h => h
  exact ⟨H', h4, hR.mono hle⟩

end Further

end PachRazSolymosiRigidity

import Conjectures.FinchContinuousMaximum.Bound
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact

/-!
# The recursive maximum has exactly one solution

`IsFinch a` is the recursion of Finch's page 4: `a x = x` on `[1, 2]` and `a x` is the maximum of
`(y + 1) (x - a y)` over `1 ≤ y ≤ x` for `x ≥ 2`. The function `finch` solves it, and any other
solution agrees with it on `[1, ∞)`.
-/

open Set

namespace FinchContinuousMaximum

/-- The recursive maximum: `a x = x` on `[1, 2]`, and for `x ≥ 2` the value `a x` is the greatest
of the numbers `(y + 1) (x - a y)` with `1 ≤ y ≤ x`. -/
structure IsFinch (a : ℝ → ℝ) : Prop where
  init : ∀ x, 1 ≤ x → x ≤ 2 → a x = x
  step : ∀ x, 2 ≤ x → IsGreatest ((fun y => (y + 1) * (x - a y)) '' Icc 1 x) (a x)

/-- The function built on `(-∞, n + 2]` by the maximum over `[1, n + 1]` at the last stage. -/
noncomputable def stage : ℕ → ℝ → ℝ
  | 0 => id
  | n + 1 => fun x =>
      if x ≤ n + 2 then stage n x
      else sSup ((fun y => (y + 1) * (x - stage n y)) '' Icc 1 ((n : ℝ) + 2))

/-- Finch's function, extended by `x` below 1. -/
noncomputable def finch (x : ℝ) : ℝ := stage ⌈x⌉₊ x

/-- What is known about `stage n`. -/
structure StageSpec (n : ℕ) (b : ℝ → ℝ) : Prop where
  cont : Continuous b
  init : ∀ x, x ≤ 2 → b x = x
  self_le : ∀ x : ℝ, 1 ≤ x → x ≤ n + 2 → x ≤ b x
  step : ∀ x : ℝ, 2 ≤ x → x ≤ n + 2 → IsGreatest ((fun y => (y + 1) * (x - b y)) '' Icc 1 x) (b x)

lemma stage_succ_of_le {n : ℕ} {x : ℝ} (h : x ≤ n + 2) : stage (n + 1) x = stage n x := by
  simp [stage, h]

lemma omitted_le {x y : ℝ} (hy : 1 ≤ y) (hxy : x - 1 ≤ y) : (y + 1) * (x - y) ≤ x := by
  nlinarith

lemma stageSpec (n : ℕ) : StageSpec n (stage n) := by
  induction n with
  | zero =>
    refine ⟨continuous_id, fun x _ => rfl, fun x _ _ => le_rfl, fun x h1 h2 => ?_⟩
    have hx : x = 2 := le_antisymm (by simpa using h2) h1
    subst hx
    refine ⟨⟨1, by norm_num, by norm_num [stage]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact omitted_le hy.1 (by linarith [hy.1])
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hb := ih.cont
    set b := stage n with hbdef
    set G : ℝ → ℝ := fun x => sSup ((fun y => (y + 1) * (x - b y)) '' Icc 1 ((n : ℝ) + 2)) with hG
    have hGcont : Continuous G :=
      isCompact_Icc.continuous_sSup (f := fun x y => (y + 1) * (x - b y)) (by
        unfold Function.HasUncurry.uncurry Function.hasUncurryInduction
        simp only [Function.HasUncurry.uncurry, id]
        fun_prop)
    have hGmax : ∀ x, IsGreatest ((fun y => (y + 1) * (x - b y)) '' Icc 1 ((n : ℝ) + 2)) (G x) :=
      fun x => (isCompact_Icc.image (by fun_prop)).isGreatest_sSup
        ((nonempty_Icc.mpr (by linarith)).image _)
    have hjoin : b (n + 2) = G (n + 2) :=
      (ih.step (n + 2) (by linarith) le_rfl).unique (hGmax _)
    have hform : stage (n + 1) = fun x : ℝ => if x ≤ n + 2 then b x else G x := rfl
    have hlow : ∀ x, x ≤ (n : ℝ) + 2 → stage (n + 1) x = b x := fun x h => stage_succ_of_le h
    have hhigh : ∀ x, (n : ℝ) + 2 ≤ x → stage (n + 1) x = G x := by
      intro x h
      rcases h.eq_or_lt with h | h
      · rw [hlow x h.ge, ← h, hjoin]
      · simp [hform, not_le.mpr h]
    have hG2 : ∀ x, 2 * (x - 1) ≤ G x := by
      intro x
      have := (hGmax x).2 ⟨1, ⟨le_rfl, by linarith⟩, rfl⟩
      simp only [ih.init 1 (by norm_num)] at this
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hform]
      exact hb.if_le hGcont continuous_id continuous_const (by rintro x rfl; exact hjoin)
    · intro x hx
      rw [hlow x (by linarith), ih.init x hx]
    · intro x h1 h2
      rcases le_total x ((n : ℝ) + 2) with h | h
      · rw [hlow x h]; exact ih.self_le x h1 h
      · rw [hhigh x h]; linarith [hG2 x]
    · intro x h1 h2
      push_cast at h2
      rcases le_total x ((n : ℝ) + 2) with h | h
      · rw [hlow x h]
        convert ih.step x h1 h using 1
        exact image_congr fun y hy => by rw [hlow y (hy.2.trans h)]
      · rw [hhigh x h]
        constructor
        · obtain ⟨y, hy, hyx⟩ := (hGmax x).1
          exact ⟨y, ⟨hy.1, hy.2.trans h⟩, by simp only [hlow y hy.2]; exact hyx⟩
        · rintro _ ⟨y, hy, rfl⟩
          simp only
          rcases le_total y ((n : ℝ) + 2) with h' | h'
          · rw [hlow y h']; exact (hGmax x).2 ⟨y, ⟨hy.1, h'⟩, rfl⟩
          · rw [hhigh y h']
            have e1 : (y + 1) * (x - G y) ≤ (y + 1) * (x - y) :=
              mul_le_mul_of_nonneg_left (by linarith [hG2 y]) (by linarith [hy.1])
            linarith [omitted_le (x := x) hy.1 (by linarith), hG2 x]

lemma stage_eq_of_le {n m : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : x ≤ n + 2) :
    stage m x = stage n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have : (n : ℝ) ≤ m := by exact_mod_cast hm
    rw [stage_succ_of_le (by linarith), ih]

lemma finch_eq_stage {n : ℕ} {x : ℝ} (hx : x ≤ n + 2) : finch x = stage n x := by
  have h1 : x ≤ (⌈x⌉₊ : ℝ) + 2 := by linarith [Nat.le_ceil x]
  rw [finch, ← stage_eq_of_le (le_max_left ⌈x⌉₊ n) h1, stage_eq_of_le (le_max_right _ _) hx]

theorem continuous_finch : Continuous finch := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ((stageSpec n).cont.continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds hn] with y hy
  exact (finch_eq_stage (by linarith [mem_Iio.mp hy])).symm

/-- The function `finch` solves the recursive maximum. -/
theorem isFinch_finch : IsFinch finch where
  init x _ h2 := by
    rw [finch_eq_stage (n := 0) (by simpa using h2)]; rfl
  step x hx := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    rw [finch_eq_stage (n := n) (by linarith)]
    convert (stageSpec n).step x hx (by linarith) using 1
    exact image_congr fun y hy => by rw [finch_eq_stage (n := n) (by linarith [hy.2])]

namespace IsFinch

variable {a : ℝ → ℝ}

lemma one (h : IsFinch a) : a 1 = 1 := h.init 1 le_rfl (by norm_num)

lemma two (h : IsFinch a) : a 2 = 2 := h.init 2 (by norm_num) le_rfl

lemma two_mul_le (h : IsFinch a) {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) ≤ a x := by
  rcases le_total x 2 with h2 | h2
  · rw [h.init x hx h2]; linarith
  · have := (h.step x h2).2 ⟨1, ⟨le_rfl, hx⟩, rfl⟩
    simp only [h.one] at this
    linarith

lemma self_le (h : IsFinch a) {x : ℝ} (hx : 1 ≤ x) : x ≤ a x := by
  rcases le_total x 2 with h2 | h2
  · rw [h.init x hx h2]
  · linarith [h.two_mul_le hx]

/-- Every constraint line lies below `a` on all of `[1, ∞)`. -/
theorem line_le (h : IsFinch a) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (y + 1) * (x - a y) ≤ a x := by
  rcases le_total (x - 1) y with h1 | h1
  · have : (y + 1) * (x - a y) ≤ (y + 1) * (x - y) :=
      mul_le_mul_of_nonneg_left (by linarith [h.self_le hy]) (by linarith)
    linarith [omitted_le hy h1, h.self_le hx]
  · exact (h.step x (by linarith)).2 ⟨y, ⟨hy, by linarith⟩, rfl⟩

/-- The maximum is attained at some `y ≤ x - 1`. -/
lemma exists_contact (h : IsFinch a) {x : ℝ} (hx : 2 ≤ x) :
    ∃ y, 1 ≤ y ∧ y ≤ x - 1 ∧ a x = (y + 1) * (x - a y) := by
  obtain ⟨y, hy, hyx⟩ := (h.step x hx).1
  refine ⟨y, hy.1, ?_, hyx.symm⟩
  by_contra! hc
  have e1 : (y + 1) * (x - a y) ≤ (y + 1) * (x - y) :=
    mul_le_mul_of_nonneg_left (by linarith [h.self_le hy.1]) (by linarith [hy.1])
  have := h.self_le (x := x) (by linarith)
  simp only at hyx
  nlinarith [hy.1]

/-- The recursion determines its solution on `[1, ∞)`. -/
theorem eqOn {b : ℝ → ℝ} (h : IsFinch a) (hb : IsFinch b) : EqOn a b (Ici 1) := by
  have key : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ n + 2 → a x = b x := by
    intro n
    induction n with
    | zero =>
      intro x h1 h2
      have h2 : x ≤ 2 := by simpa using h2
      rw [h.init x h1 h2, hb.init x h1 h2]
    | succ n ih =>
      intro x h1 h2
      push_cast at h2
      rcases le_total x 2 with hx | hx
      · rw [h.init x h1 hx, hb.init x h1 hx]
      · obtain ⟨y, hy1, hyx, hy⟩ := h.exists_contact hx
        obtain ⟨z, hz1, hzx, hz⟩ := hb.exists_contact hx
        apply le_antisymm
        · rw [hy, ih y hy1 (by linarith)]; exact hb.line_le h1 hy1
        · rw [hz, ← ih z hz1 (by linarith)]; exact h.line_le h1 hz1
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact key n x hx (by linarith)

theorem continuousOn (h : IsFinch a) : ContinuousOn a (Ici 1) :=
  continuous_finch.continuousOn.congr (h.eqOn isFinch_finch)

/-- The solution of the recursion belongs to Finch's class. -/
theorem feasible (h : IsFinch a) : Feasible a where
  cont := h.continuousOn
  init _ h1 _ := h.self_le h1
  step _ _ hx hy _ := h.line_le (by linarith) hy

lemma add_le (h : IsFinch a) {x z : ℝ} (hx : 1 ≤ x) (hxz : x ≤ z) : a x + (z - x) ≤ a z := by
  rcases le_total x 2 with h2 | h2
  · rw [h.init x hx h2]; linarith [h.self_le (hx.trans hxz)]
  · obtain ⟨y, hy1, -, hy⟩ := h.exists_contact h2
    have := h.line_le (hx.trans hxz) hy1
    nlinarith

theorem strictMonoOn (h : IsFinch a) : StrictMonoOn a (Ici 1) := fun x hx z _ hxz => by
  linarith [h.add_le hx hxz.le]

theorem convexOn (h : IsFinch a) : ConvexOn ℝ (Ici 1) a := by
  refine ⟨convex_Ici 1, fun x hx z hz p q hp hq hpq => ?_⟩
  have hx' : 1 ≤ x := hx
  have hz' : 1 ≤ z := hz
  simp only [smul_eq_mul]
  have hw : 1 ≤ p * x + q * z := by nlinarith
  rcases le_total (p * x + q * z) 2 with h2 | h2
  · rw [h.init _ hw h2]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.self_le hx') hp)
      (mul_le_mul_of_nonneg_left (h.self_le hz') hq)
  · obtain ⟨y, hy1, -, hy⟩ := h.exists_contact h2
    rw [hy]
    have e1 := mul_le_mul_of_nonneg_left (h.line_le hx' hy1) hp
    have e2 := mul_le_mul_of_nonneg_left (h.line_le hz' hy1) hq
    have e3 : (y + 1) * (p * x + q * z - a y)
        = p * ((y + 1) * (x - a y)) + q * ((y + 1) * (z - a y)) := by
      linear_combination (y + 1) * a y * hpq
    linarith

/-- The maximizing `y` is unique. -/
theorem contact_unique (h : IsFinch a) {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (ey : a x = (y + 1) * (x - a y)) (ez : a x = (z + 1) * (x - a z)) : y = z := by
  wlog hyz : y < z generalizing y z
  · rcases (not_lt.mp hyz).eq_or_lt with e | e
    · exact e.symm
    · exact (this hz hy ez ey e).symm
  exfalso
  have hmid : a ((y + z) / 2) ≤ (a y + a z) / 2 := by
    have := h.convexOn.2 hy hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show (y + z) / 2 = 1 / 2 * y + 1 / 2 * z by ring]
    linarith
  have hl := h.line_le hx (by linarith : 1 ≤ (y + z) / 2)
  have hm := h.strictMonoOn hy hz hyz
  have e1 : ((y + z) / 2 + 1) * (x - (a y + a z) / 2) ≤ a x :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hl
  nlinarith [mul_pos (sub_pos.mpr hyz) (sub_pos.mpr hm)]

end IsFinch

end FinchContinuousMaximum

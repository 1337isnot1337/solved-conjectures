import Conjectures.CoveringIndexConvexBodies.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-!
# The two hexagons

`plane` is the plane `x 0 + x 1 + x 2 = 0` in `ℝ³`, `hexH` is the central hexagonal section of
the cube, and `hexK s` is (a translate of) the parallel section at height `3 s`. We prove
Lemmas 1, 2, 3 and Proposition 4 of the written proof.
-/

open Set MeasureTheory
open scoped Pointwise

namespace CoveringIndexConvexBodies

/-- The plane `x 0 + x 1 + x 2 = 0` in `ℝ³`. -/
def plane : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  add_mem' {x y} hx hy := by
    simp only [mem_ofPred_eq, Pi.add_apply] at *
    linarith
  zero_mem' := by simp
  smul_mem' a x hx := by
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    linear_combination a * hx

/-- The hexagon `H`: the section of the cube `[-1, 1]³` by the plane. -/
def hexH : Set plane := {x | ∀ i, |x.1 i| ≤ 1}

/-- The hexagon `K_s`. -/
def hexK (s : ℝ) : Set plane := {x | ∀ i, -1 - s ≤ x.1 i ∧ x.1 i ≤ 1 - s}

/-- `K_s` is the section of the cube at height `3 s`, translated by `-(s, s, s)`. -/
lemma mem_hexK_iff_section {s : ℝ} {x : plane} :
    x ∈ hexK s ↔ ((x : Fin 3 → ℝ) + fun _ => s) ∈
      {y ∈ cube 3 | y 0 + y 1 + y 2 = 3 * s} := by
  have hx : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
  simp only [hexK, cube, mem_ofPred_eq, Pi.add_apply, abs_le]
  constructor
  · exact fun h => ⟨fun i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩, by linarith⟩
  · exact fun h i => ⟨by linarith [(h.1 i).1], by linarith [(h.1 i).2]⟩

/-- The point of the plane with coordinate `a` at `i` and `b` at `i + 1`. -/
def pt (i : Fin 3) (a b : ℝ) : plane :=
  ⟨fun j => if j = i then a else if j = i + 1 then b else -a - b, by
    change _ + _ + _ = _
    fin_cases i <;> simp [add_comm, add_left_comm]⟩

variable {i : Fin 3} {a b : ℝ}

lemma pt_0 : (pt i a b).1 i = a := by simp [pt]
lemma pt_1 : (pt i a b).1 (i + 1) = b := by simp [pt]
lemma pt_2 : (pt i a b).1 (i + 2) = -a - b := by fin_cases i <;> simp [pt]
lemma pt_s0 : (pt (i + 1) a b).1 i = -a - b := by fin_cases i <;> simp [pt]
lemma pt_s1 : (pt (i + 1) a b).1 (i + 1) = a := pt_0
lemma pt_s2 : (pt (i + 1) a b).1 (i + 2) = b := by fin_cases i <;> simp [pt]

lemma plane_sum (x : plane) (i : Fin 3) : x.1 i + x.1 (i + 1) + x.1 (i + 2) = 0 := by
  have hx : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
  fin_cases i <;> simp <;> linarith

lemma forall_fin3 (i : Fin 3) {p : Fin 3 → Prop} (h0 : p i) (h1 : p (i + 1)) (h2 : p (i + 2)) :
    ∀ j, p j := by
  intro j
  fin_cases i <;> fin_cases j <;> simp_all

lemma tri (i j : Fin 3) : i = j ∨ j = i + 1 ∨ i = j + 1 := by
  revert i j
  decide

/-! ### Lemma 1 -/

lemma hexH_half_cover : ∃ t, IsTranslateCover (1 / 2) hexH t ∧ t.card ≤ 6 := by
  classical
  refine ⟨Finset.univ.image fun e : Bool × Fin 3 =>
    pt e.2 (if e.1 then 1 / 2 else -1 / 2) (if e.1 then -1 / 2 else 1 / 2), ?_, ?_⟩
  · rw [isTranslateCover_iff]
    intro x hx
    have key : ∃ e : Bool × Fin 3, ∀ j,
        |x.1 j - (pt e.2 (if e.1 then 1 / 2 else -1 / 2) (if e.1 then -1 / 2 else 1 / 2)).1 j|
          ≤ 1 / 2 := by
      have main : ∀ i : Fin 3, x.1 (i + 1) ≤ x.1 (i + 2) → x.1 (i + 2) ≤ x.1 i →
          ∀ j, |x.1 j - (pt i (1 / 2) (-1 / 2)).1 j| ≤ 1 / 2 := by
        intro i h1 h2
        have hs := plane_sum x i
        have a0 := abs_le.1 (hx i)
        have a1 := abs_le.1 (hx (i + 1))
        have a2 := abs_le.1 (hx (i + 2))
        refine forall_fin3 i ?_ ?_ ?_
        · rw [pt_0, abs_le]; constructor <;> linarith
        · rw [pt_1, abs_le]; constructor <;> linarith
        · rw [pt_2, abs_le]; constructor <;> linarith
      have main' : ∀ i : Fin 3, x.1 i ≤ x.1 (i + 2) → x.1 (i + 2) ≤ x.1 (i + 1) →
          ∀ j, |x.1 j - (pt i (-1 / 2) (1 / 2)).1 j| ≤ 1 / 2 := by
        intro i h1 h2
        have hs := plane_sum x i
        have a0 := abs_le.1 (hx i)
        have a1 := abs_le.1 (hx (i + 1))
        have a2 := abs_le.1 (hx (i + 2))
        refine forall_fin3 i ?_ ?_ ?_
        · rw [pt_0, abs_le]; constructor <;> linarith
        · rw [pt_1, abs_le]; constructor <;> linarith
        · rw [pt_2, abs_le]; constructor <;> linarith
      rcases le_total (x.1 0) (x.1 1) with h01 | h01 <;>
        rcases le_total (x.1 1) (x.1 2) with h12 | h12 <;>
        rcases le_total (x.1 0) (x.1 2) with h02 | h02
      · exact ⟨(true, 2), by simpa using main 2 (by simpa using h01) (by simpa using h12)⟩
      · exact ⟨(true, 2), by simpa using main 2 (by simpa using h01) (by simpa using h12)⟩
      · exact ⟨(false, 0), by simpa using main' 0 (by simpa using h02) (by simpa using h12)⟩
      · exact ⟨(true, 1), by simpa using main 1 (by simpa using h02) (by simpa using h01)⟩
      · exact ⟨(false, 1), by simpa using main' 1 (by simpa using h01) (by simpa using h02)⟩
      · exact ⟨(true, 0), by simpa using main 0 (by simpa using h12) (by simpa using h02)⟩
      · exact ⟨(false, 2), by simpa using main' 2 (by simpa using h12) (by simpa using h01)⟩
      · exact ⟨(false, 2), by simpa using main' 2 (by simpa using h12) (by simpa using h01)⟩
    obtain ⟨e, he⟩ := key
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ e), (2 : ℝ) • (x - pt e.2
      (if e.1 then 1 / 2 else -1 / 2) (if e.1 then -1 / 2 else 1 / 2)), fun j => ?_, ?_⟩
    · have := he j
      change |2 * (x.1 j - _)| ≤ 1
      rw [abs_mul, abs_two]
      linarith
    · rw [smul_smul]
      norm_num
  · refine Finset.card_image_le.trans ?_
    simp

/-- Lemma 1. -/
theorem covNum_hexH_le : covNum (1 / 2) hexH ≤ 6 := by
  obtain ⟨t, ht, hc⟩ := hexH_half_cover
  exact covNum_le ht hc

/-! ### Both hexagons are convex bodies -/

lemma continuous_coord (i : Fin 3) : Continuous fun x : plane => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

lemma hexK_convex (s : ℝ) : Convex ℝ (hexK s) := by
  intro x hx y hy a b ha hb hab i
  change _ ≤ a * x.1 i + b * y.1 i ∧ a * x.1 i + b * y.1 i ≤ _
  obtain ⟨x1, x2⟩ := hx i
  obtain ⟨y1, y2⟩ := hy i
  have hb' : b = 1 - a := by linarith
  subst hb'
  constructor <;> nlinarith

lemma hexK_isCompact (s : ℝ) : IsCompact (hexK s) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : hexK s = ⋂ i, {x : plane | -1 - s ≤ x.1 i ∧ x.1 i ≤ 1 - s} := by
      ext x; simp [hexK]
    rw [this]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_coord i)).inter
      (isClosed_le (continuous_coord i) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : plane)) (r := 1 + |s|)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    obtain ⟨h1, h2⟩ := hx i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le s, le_abs_self s]

lemma hexK_interior {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : (interior (hexK s)).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨⋂ i, {x : plane | -1 - s < x.1 i ∧ x.1 i < 1 - s}, ?_, ?_, ?_⟩⟩
  · intro x hx i
    have := mem_iInter.1 hx i
    exact ⟨this.1.le, this.2.le⟩
  · exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_coord i)).inter
        (isOpen_lt (continuous_coord i) continuous_const)
  · refine mem_iInter.2 fun i => ?_
    change -1 - s < 0 ∧ 0 < 1 - s
    constructor <;> linarith

lemma hexK_zero : hexK 0 = hexH := by
  ext x
  simp [hexK, hexH, abs_le]

lemma hexK_exists_cover {s l : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hl : l ≠ 0) :
    ∃ t, IsTranslateCover l (hexK s) t :=
  exists_cover (hexK_isCompact s) (hexK_interior h0 h1) hl

/-! ### Lemma 2 -/

/-- Formula (1): the coordinates of the points of a translate of `l • K_s`. -/
lemma coord_bounds {s l : ℝ} (hl : 0 < l) {c x : plane} (hx : x ∈ c +ᵥ l • hexK s) (i : Fin 3) :
    c.1 i - l * (1 + s) ≤ x.1 i ∧ x.1 i ≤ c.1 i + l * (1 - s) := by
  obtain ⟨y, hy, rfl⟩ := mem_translate.1 hx
  obtain ⟨h1, h2⟩ := hy i
  change _ ≤ c.1 i + l * y.1 i ∧ c.1 i + l * y.1 i ≤ _
  constructor <;> nlinarith

/-- The point `a_i(u)` for `false` and `b_i(u)` for `true`. -/
noncomputable def sixPt (s u : ℝ) (e : Bool × Fin 3) : plane :=
  if e.1 then pt e.2 (1 - s) (s - u) else pt e.2 (-1 - s) u

lemma sixPt_mem {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (2 * s) (1 - s)) (e : Bool × Fin 3) :
    sixPt s u e ∈ hexK s := by
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨b, i⟩ := e
  cases b <;> refine forall_fin3 i ?_ ?_ ?_ <;>
    simp only [sixPt, pt_0, pt_1, pt_2, ite_true, ite_false, Bool.false_eq_true] <;>
    constructor <;> linarith

section Half

variable {s u u' : ℝ} {c : plane}

private lemma bb_false (hu' : u' < 1 - s)
    (h : pt i (1 - s) (s - u) ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane))
    (h' : pt (i + 1) (1 - s) (s - u') ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane)) : False := by
  have h1 := coord_bounds (by norm_num) h i
  have h2 := coord_bounds (by norm_num) h' i
  rw [pt_0] at h1
  rw [pt_s0] at h2
  linarith

private lemma aa_false (hs : 0 < s) (hu' : u' < 1 - s)
    (h : pt i (-1 - s) u ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane))
    (h' : pt (i + 1) (-1 - s) u' ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane)) : False := by
  have h1 := coord_bounds (by norm_num) h i
  have h2 := coord_bounds (by norm_num) h' i
  rw [pt_0] at h1
  rw [pt_s0] at h2
  linarith

private lemma ab_false
    (h : pt i (-1 - s) u ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane))
    (h' : pt i (1 - s) (s - u') ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane)) : False := by
  have h1 := coord_bounds (by norm_num) h i
  have h2 := coord_bounds (by norm_num) h' i
  rw [pt_0] at h1 h2
  linarith

private lemma ab_eq
    (h : pt i (-1 - s) u ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane))
    (h' : pt (i + 1) (1 - s) (s - u) ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane)) :
    u = s - (c.1 (i + 2) - (1 + s) / 2) := by
  have h1 := coord_bounds (by norm_num) h (i + 2)
  have h2 := coord_bounds (by norm_num) h' (i + 2)
  rw [pt_2] at h1
  rw [pt_s2] at h2
  linarith

private lemma ba_eq
    (h : pt i (1 - s) (s - u) ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane))
    (h' : pt (i + 1) (-1 - s) u ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane)) :
    u = c.1 (i + 2) - (1 + s) / 2 + 1 := by
  have h1 := coord_bounds (by norm_num) h (i + 2)
  have h2 := coord_bounds (by norm_num) h' (i + 2)
  rw [pt_2] at h1
  rw [pt_s2] at h2
  linarith

/-- The claim in the proof of Lemma 2: apart from finitely many explicit values of `u`, a
translate of `K_s / 2` contains at most one of the six points. -/
private lemma sixPt_unique (hs : 0 < s) (hu : u < 1 - s)
    (hc : ∀ i, u ≠ s - (c.1 i - (1 + s) / 2) ∧ u ≠ c.1 i - (1 + s) / 2 + 1)
    {e e' : Bool × Fin 3} (h : sixPt s u e ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane))
    (h' : sixPt s u e' ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane)) : e = e' := by
  obtain ⟨b, i⟩ := e
  obtain ⟨b', j⟩ := e'
  cases b <;> cases b' <;>
    simp only [sixPt, ite_true, ite_false, Bool.false_eq_true] at h h' <;>
    rcases tri i j with rfl | rfl | rfl
  · rfl
  · exact (aa_false hs hu h h').elim
  · exact (aa_false hs hu h' h).elim
  · exact (ab_false h h').elim
  · exact ((hc _).1 (ab_eq h h')).elim
  · exact ((hc _).2 (ba_eq h' h)).elim
  · exact (ab_false h' h).elim
  · exact ((hc _).2 (ba_eq h h')).elim
  · exact ((hc _).1 (ab_eq h' h)).elim
  · rfl
  · exact (bb_false hu h h').elim
  · exact (bb_false hu h' h).elim

/-- Lemma 2. -/
theorem seven_le_covNum_hexK (hs : 0 < s) (hs' : s < 1 / 21) :
    7 ≤ covNum (1 / 2) (hexK s) := by
  classical
  refine le_covNum (hexK_exists_cover hs.le (by linarith) (by norm_num)) fun t ht => ?_
  by_contra hcard
  have hcard' : t.card ≤ 6 := by omega
  rw [isTranslateCover_iff] at ht
  have h0 : (0 : plane) ∈ hexK s := fun i => by
    change -1 - s ≤ 0 ∧ 0 ≤ 1 - s
    constructor <;> linarith
  obtain ⟨c, hc, hc0⟩ := ht 0 h0
  replace hc0 := mem_translate.2 hc0
  let F : Finset ℝ := t.biUnion fun c => Finset.univ.biUnion fun i : Fin 3 =>
    {s - (c.1 i - (1 + s) / 2), c.1 i - (1 + s) / 2 + 1}
  -- for every good `u` the translate that contains the centre contains some `b_i(u)`
  have key : ∀ u ∈ Ioo (2 * s) (1 - s), u ∉ F →
      ∃ i, pt i (1 - s) (s - u) ∈ (c +ᵥ (1 / 2 : ℝ) • hexK s : Set plane) := by
    intro u hu huF
    have hF : ∀ c ∈ t, ∀ i, u ≠ s - (c.1 i - (1 + s) / 2) ∧ u ≠ c.1 i - (1 + s) / 2 + 1 := by
      intro c hc i
      constructor <;> intro h <;>
        exact huF (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
          by simp [← h]⟩⟩)
    choose f hf hfu using fun e => ht _ (sixPt_mem hs hu e)
    have hinj : Function.Injective f := by
      intro e e' hee
      refine sixPt_unique hs hu.2 (hF _ (hf e)) (mem_translate.2 (hfu e)) ?_
      rw [hee]
      exact mem_translate.2 (hfu e')
    have him : Finset.univ.image f = t := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.image_subset_iff.2 fun e _ => hf e
      · rw [Finset.card_image_of_injective _ hinj]
        simpa using hcard'
    rw [← him] at hc
    obtain ⟨⟨b, i⟩, -, he⟩ := Finset.mem_image.1 hc
    have hmem := mem_translate.2 (hfu (b, i))
    rw [he] at hmem
    cases b
    · exfalso
      simp only [sixPt, ite_false, Bool.false_eq_true] at hmem
      have h1 := coord_bounds (by norm_num) hmem i
      have h2 := coord_bounds (by norm_num) hc0 i
      rw [pt_0] at h1
      change _ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ _ at h2
      linarith
    · exact ⟨i, by simpa only [sixPt, ite_true] using hmem⟩
  obtain ⟨u, hu, huF⟩ :=
    (Ioo_infinite (show 2 * s < 2 * s + 1 / 100 by linarith)).exists_notMem_finset F
  obtain ⟨u', hu', huF'⟩ :=
    (Ioo_infinite (show 1 - s - 1 / 100 < 1 - s by linarith)).exists_notMem_finset F
  obtain ⟨i, hi⟩ := key u ⟨hu.1, by linarith [hu.2]⟩ huF
  obtain ⟨j, hj⟩ := key u' ⟨by linarith [hu'.1], hu'.2⟩ huF'
  have h2 := coord_bounds (by norm_num) hc0 i
  change _ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ _ at h2
  rcases tri i j with rfl | rfl | rfl
  · have h3 := coord_bounds (by norm_num) hj (i + 1)
    have h4 := coord_bounds (by norm_num) hi (i + 2)
    rw [pt_1] at h3
    rw [pt_2] at h4
    have := plane_sum c i
    linarith [hu.2, hu'.1]
  · exact bb_false hu'.2 hi hj
  · exact bb_false (by linarith [hu.2]) hj hi

end Half

/-! ### Lemma 3 -/

section Small

variable {s l : ℝ} {c : plane}

/-- The part of the edge `A_i` covered by the translate `c + l • K_s`. -/
def covA (s l : ℝ) (c : plane) (i : Fin 3) : Set ℝ :=
  {u ∈ Icc (2 * s) (1 - s) | pt i (-1 - s) u ∈ (c +ᵥ l • hexK s : Set plane)}

/-- The part of the edge `B_i` covered by the translate `c + l • K_s`. -/
def covB (s l : ℝ) (c : plane) (i : Fin 3) : Set ℝ :=
  {v ∈ Icc (-1 - s) (2 * s) | pt i (1 - s) v ∈ (c +ᵥ l • hexK s : Set plane)}

private lemma real_le {A : Set ℝ} {x y z : ℝ} (h : A ⊆ Icc x y) (hz : y - x ≤ z) (h0 : 0 ≤ z) :
    volume.real A ≤ z := by
  refine (measureReal_mono h (by simp)).trans ?_
  rw [Real.volume_real_Icc]
  exact max_le hz h0

private lemma covA_le (hl : 0 < l) (i : Fin 3) : volume.real (covA s l c i) ≤ 2 * l := by
  refine real_le (x := c.1 (i + 1) - l * (1 + s)) (y := c.1 (i + 1) + l * (1 - s))
    (fun u hu => ?_) (by linarith) (by linarith)
  have := coord_bounds hl hu.2 (i + 1)
  rwa [pt_1] at this

private lemma covB_le (hl : 0 < l) (i : Fin 3) : volume.real (covB s l c i) ≤ 2 * l := by
  refine real_le (x := c.1 (i + 1) - l * (1 + s)) (y := c.1 (i + 1) + l * (1 - s))
    (fun u hu => ?_) (by linarith) (by linarith)
  have := coord_bounds hl hu.2 (i + 1)
  rwa [pt_1] at this

private lemma zero_or {A B : Set ℝ} (h : ∀ u ∈ A, ∀ v ∈ B, False) :
    volume.real A = 0 ∨ volume.real B = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  rcases B.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  exact (h u hu v hv).elim

private lemma covA_covA (hs : 0 < s) (hl : 0 < l) (hl' : l ≤ 3 / 7) (i : Fin 3) :
    volume.real (covA s l c i) = 0 ∨ volume.real (covA s l c (i + 1)) = 0 := by
  refine zero_or fun u hu v hv => ?_
  have h1 := coord_bounds hl hu.2 i
  have h2 := coord_bounds hl hv.2 i
  rw [pt_0] at h1
  rw [pt_s0] at h2
  linarith [hv.1.2]

private lemma covB_covB (hs' : s < 1 / 21) (hl : 0 < l) (hl' : l ≤ 3 / 7) (i : Fin 3) :
    volume.real (covB s l c i) = 0 ∨ volume.real (covB s l c (i + 1)) = 0 := by
  refine zero_or fun u hu v hv => ?_
  have h1 := coord_bounds hl hu.2 i
  have h2 := coord_bounds hl hv.2 i
  rw [pt_0] at h1
  rw [pt_s0] at h2
  linarith [hv.1.1]

private lemma covA_covB (hl : 0 < l) (hl' : l ≤ 3 / 7) (i : Fin 3) :
    volume.real (covA s l c i) = 0 ∨ volume.real (covB s l c i) = 0 := by
  refine zero_or fun u hu v hv => ?_
  have h1 := coord_bounds hl hu.2 i
  have h2 := coord_bounds hl hv.2 i
  rw [pt_0] at h1 h2
  linarith

private lemma covA_covB_succ (hl : 0 < l) (i : Fin 3) :
    volume.real (covA s l c i) + volume.real (covB s l c (i + 1)) ≤ 2 * l := by
  rcases (covA s l c i).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simpa [h] using covB_le hl (i + 1)
  rcases (covB s l c (i + 1)).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · simpa [h] using covA_le hl i
  have h1 := coord_bounds hl hu.2 (i + 2)
  have h2 := coord_bounds hl hv.2 (i + 2)
  rw [pt_2] at h1
  rw [pt_s2] at h2
  have e1 : volume.real (covA s l c i) ≤ c.1 (i + 2) + l * (1 - s) - 2 * s := by
    refine real_le (x := 1 + s - (c.1 (i + 2) + l * (1 - s))) (y := 1 - s) (fun w hw => ?_)
      (by linarith) (by linarith [hu.1.2])
    have := coord_bounds hl hw.2 (i + 2)
    rw [pt_2] at this
    exact ⟨by linarith, hw.1.2⟩
  have e2 : volume.real (covB s l c (i + 1)) ≤ 2 * s - (c.1 (i + 2) - l * (1 + s)) := by
    refine real_le (x := c.1 (i + 2) - l * (1 + s)) (y := 2 * s) (fun w hw => ?_)
      le_rfl (by linarith [hv.1.2])
    have := coord_bounds hl hw.2 (i + 2)
    rw [pt_s2] at this
    exact ⟨this.1, hw.1.2⟩
  linarith

private lemma covB_covA_succ (hl : 0 < l) (i : Fin 3) :
    volume.real (covA s l c (i + 1)) + volume.real (covB s l c i) ≤ 2 * l := by
  rcases (covA s l c (i + 1)).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simpa [h] using covB_le hl i
  rcases (covB s l c i).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · simpa [h] using covA_le hl (i + 1)
  have h1 := coord_bounds hl hu.2 (i + 2)
  have h2 := coord_bounds hl hv.2 (i + 2)
  rw [pt_s2] at h1
  rw [pt_2] at h2
  have e1 : volume.real (covA s l c (i + 1)) ≤ c.1 (i + 2) + l * (1 - s) - 2 * s := by
    refine real_le (x := 2 * s) (y := c.1 (i + 2) + l * (1 - s)) (fun w hw => ?_)
      le_rfl (by linarith [hu.1.1])
    have := coord_bounds hl hw.2 (i + 2)
    rw [pt_s2] at this
    exact ⟨hw.1.1, this.2⟩
  have e2 : volume.real (covB s l c i) ≤ 2 * s - (c.1 (i + 2) - l * (1 + s)) := by
    refine real_le (x := -1 - s) (y := -(1 - s) - (c.1 (i + 2) - l * (1 + s))) (fun w hw => ?_)
      (by linarith) (by linarith [hv.1.1])
    have := coord_bounds hl hw.2 (i + 2)
    rw [pt_2] at this
    exact ⟨hw.1.1, by linarith⟩
  linarith

/-- A translate of `l • K_s` covers at most the length `2 l` of the boundary of `K_s`. -/
private lemma boundary_le (hs : 0 < s) (hs' : s < 1 / 21) (hl : 0 < l) (hl' : l ≤ 3 / 7) :
    ∑ i, (volume.real (covA s l c i) + volume.real (covB s l c i)) ≤ 2 * l := by
  have a01 := covA_covA (c := c) hs hl hl' 0
  have a12 := covA_covA (c := c) hs hl hl' 1
  have a20 := covA_covA (c := c) hs hl hl' 2
  have b01 := covB_covB (c := c) hs' hl hl' 0
  have b12 := covB_covB (c := c) hs' hl hl' 1
  have b20 := covB_covB (c := c) hs' hl hl' 2
  have c0 := covA_covB (s := s) (c := c) hl hl' 0
  have c1 := covA_covB (s := s) (c := c) hl hl' 1
  have c2 := covA_covB (s := s) (c := c) hl hl' 2
  have d01 := covA_covB_succ (s := s) (c := c) hl 0
  have d12 := covA_covB_succ (s := s) (c := c) hl 1
  have d20 := covA_covB_succ (s := s) (c := c) hl 2
  have e01 := covB_covA_succ (s := s) (c := c) hl 0
  have e12 := covB_covA_succ (s := s) (c := c) hl 1
  have e20 := covB_covA_succ (s := s) (c := c) hl 2
  rw [Fin.sum_univ_three]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at *
  generalize volume.real (covA s l c 0) = x0 at *
  generalize volume.real (covA s l c 1) = x1 at *
  generalize volume.real (covA s l c 2) = x2 at *
  generalize volume.real (covB s l c 0) = y0 at *
  generalize volume.real (covB s l c 1) = y1 at *
  generalize volume.real (covB s l c 2) = y2 at *
  by_cases hx0 : x0 = 0
  · by_cases hx1 : x1 = 0
    · by_cases hy0 : y0 = 0 <;> by_cases hy1 : y1 = 0 <;>
        simp only [hx0, hx1, hy0, hy1, false_or, or_false, or_true] at * <;> grind
    · grind
  · grind

/-- Lemma 3. -/
theorem three_div_le_covNum_hexK (hs : 0 < s) (hs' : s < 1 / 21) (hl : 0 < l) (hl' : l ≤ 3 / 7) :
    3 / l ≤ covNum l (hexK s) := by
  obtain ⟨t, ht, hc⟩ := exists_cover_card (hexK_exists_cover hs.le (by linarith) hl.ne')
  rw [isTranslateCover_iff] at ht
  have hA : ∀ i, 1 - 3 * s ≤ ∑ c ∈ t, volume.real (covA s l c i) := by
    intro i
    have h1 : Icc (2 * s) (1 - s) ⊆ ⋃ c ∈ t, covA s l c i := by
      intro u hu
      obtain ⟨c, hc, h⟩ := ht (pt i (-1 - s) u) (by
        refine forall_fin3 i ?_ ?_ ?_ <;> simp only [pt_0, pt_1, pt_2] <;> constructor <;>
          linarith [hu.1, hu.2])
      exact mem_iUnion₂.2 ⟨c, hc, hu, mem_translate.2 h⟩
    have h2 := (measureReal_mono h1 (μ := volume) (ne_top_of_le_ne_top (b := volume
      (Icc (2 * s) (1 - s))) (by simp) (measure_mono (iUnion₂_subset fun c _ u hu => hu.1)))).trans
      (measureReal_biUnion_finset_le _ _)
    rw [Real.volume_real_Icc_of_le (by linarith)] at h2
    linarith
  have hB : ∀ i, 1 + 3 * s ≤ ∑ c ∈ t, volume.real (covB s l c i) := by
    intro i
    have h1 : Icc (-1 - s) (2 * s) ⊆ ⋃ c ∈ t, covB s l c i := by
      intro u hu
      obtain ⟨c, hc, h⟩ := ht (pt i (1 - s) u) (by
        refine forall_fin3 i ?_ ?_ ?_ <;> simp only [pt_0, pt_1, pt_2] <;> constructor <;>
          linarith [hu.1, hu.2])
      exact mem_iUnion₂.2 ⟨c, hc, hu, mem_translate.2 h⟩
    have h2 := (measureReal_mono h1 (μ := volume) (ne_top_of_le_ne_top (b := volume
      (Icc (-1 - s) (2 * s))) (by simp) (measure_mono (iUnion₂_subset fun c _ u hu => hu.1)))).trans
      (measureReal_biUnion_finset_le _ _)
    rw [Real.volume_real_Icc_of_le (by linarith)] at h2
    linarith
  have h6 : (6 : ℝ) ≤ t.card * (2 * l) := by
    calc (6 : ℝ) = ∑ _i : Fin 3, ((1 - 3 * s) + (1 + 3 * s)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ i, (∑ c ∈ t, volume.real (covA s l c i) + ∑ c ∈ t, volume.real (covB s l c i)) :=
          Finset.sum_le_sum fun i _ => add_le_add (hA i) (hB i)
      _ = ∑ c ∈ t, ∑ i, (volume.real (covA s l c i) + volume.real (covB s l c i)) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_comm
      _ ≤ ∑ _c ∈ t, 2 * l := Finset.sum_le_sum fun c _ => boundary_le hs hs' hl hl'
      _ = t.card * (2 * l) := by simp
  rw [← hc, div_le_iff₀ hl]
  linarith

/-- Proposition 4, second statement. -/
theorem le_covNum_hexK (hs : 0 < s) (hs' : s < 1 / 21) (hl : 0 < l) (hl' : l ≤ 1 / 2) :
    49 / 4 * (1 - l) ≤ covNum l (hexK s) := by
  rcases le_total l (3 / 7) with h | h
  · refine le_trans ?_ (three_div_le_covNum_hexK hs hs' hl h)
    rw [le_div_iff₀ hl]
    nlinarith
  · have h1 := (seven_le_covNum_hexK hs hs').trans (covNum_anti (hexK_convex s) hl hl'
      (hexK_exists_cover hs.le (by linarith) hl.ne'))
    have h2 : (7 : ℝ) ≤ covNum l (hexK s) := by exact_mod_cast h1
    linarith

/-- Proposition 4, first statement. -/
theorem le_coin_hexK (hs : 0 < s) (hs' : s < 1 / 21) : 49 / 4 ≤ coin (hexK s) :=
  le_coin fun _ hl hl' => le_covNum_hexK hs hs' hl hl'

end Small

end CoveringIndexConvexBodies

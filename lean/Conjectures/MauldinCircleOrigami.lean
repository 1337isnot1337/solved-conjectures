module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Combinatorics.Colex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic

/-!
# Mauldin's circle subgroup problem

Formalization of `results/mauldin-circle-origami/PROOF.md`. There is a subgroup `G` of the unit
circle such that every countable cover of `G` by arbitrary sets has a member whose intersection
with `G` has lower box dimension one, while the field `ℚ(G)` has Hausdorff dimension zero.

The main results are `exists_circle_subgroup`, `exists_circle_subgroup_dimH_field_eq_zero`,
`mauldin_problem_4_8` and `exists_circle_subgroup_dimH_origamiSet_eq_zero`. The covering numbers are Mathlib's `Metric.externalCoveringNumber`, and the
gauge measures are Mathlib's `MeasureTheory.Measure.mkMetric`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace MauldinCircleOrigami

/-! ### Digit strings -/

/-- The label test at step `t`: the marker digit `u t` is one, and the earlier marker digits
`u s` with `t / 2 ≤ s < t` vanish. -/
def Label (u : ℕ → ℕ) (t : ℕ) (x : ℕ → Fin 2) : Prop :=
  x (u t) = 1 ∧ ∀ s, t ≤ 2 * s → s < t → x (u s) = 0

/-- The surviving digit strings: at step `t` a string without the label of that step has only
zeros in the positions from `p t` up to `u (t + 1)`. -/
def Surv (u p : ℕ → ℕ) : Set (ℕ → Fin 2) :=
  {x | ∀ t, ¬ Label u t x → ∀ i, p t ≤ i → i < u (t + 1) → x i = 0}

lemma isClosed_surv (u p : ℕ → ℕ) : IsClosed (Surv u p) := by
  have hz : ∀ (j : ℕ) (a : Fin 2), IsClosed {x : ℕ → Fin 2 | x j = a} := fun j a =>
    isClosed_eq (continuous_apply j) continuous_const
  have hL : ∀ t, IsClosed {x | Label u t x} := by
    intro t
    have : {x | Label u t x} = {x : ℕ → Fin 2 | x (u t) = 1} ∩
        ⋂ s, ⋂ (_ : t ≤ 2 * s), ⋂ (_ : s < t), {x | x (u s) = 0} := by
      ext x; simp [Label]
    rw [this]
    exact (hz _ _).inter (isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => hz _ _)
  have : Surv u p = ⋂ t, ⋂ i, ⋂ (_ : p t ≤ i), ⋂ (_ : i < u (t + 1)),
      ({x | Label u t x} ∪ {x | x i = 0}) := by
    ext x
    simp only [Surv, mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro h t i h1 h2
      by_cases hl : Label u t x
      · exact Or.inl hl
      · exact Or.inr (h t hl i h1 h2)
    · intro h t hl i h1 h2
      exact (h t i h1 h2).resolve_left hl
  rw [this]
  exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (hL t).union (hz _ _)

lemma zero_mem_surv (u p : ℕ → ℕ) : (fun _ => 0) ∈ Surv u p := by
  intro t _ i _ _; rfl

/-- Labels in a window `[T, 2T]` exclude each other. -/
lemma label_unique {u : ℕ → ℕ} {T s t : ℕ} {x : ℕ → Fin 2} (hs : T ≤ s) (ht : t ≤ 2 * T)
    (hst : s < t) (h1 : Label u s x) (h2 : Label u t x) : False := by
  have := h2.2 s (by omega) hst
  rw [h1.1] at this
  exact absurd this (by decide)

/-- Pigeonhole: `m ≤ T` strings miss one of the `T + 1` labels in the window. -/
lemma exists_missing_label (u : ℕ → ℕ) {m T : ℕ} (h : m ≤ T) (x : Fin m → ℕ → Fin 2) :
    ∃ s : Fin (T + 1), ∀ c, ¬ Label u (T + s) (x c) := by
  by_contra! hcon
  choose c hc using hcon
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact label_unique (T := T) (u := u) (x := x (c a)) (by omega) (by omega)
        (Nat.add_lt_add_left hlt T) (hc a) (hab ▸ hc b)
    · exact label_unique (T := T) (u := u) (x := x (c a)) (by omega) (by omega)
        (Nat.add_lt_add_left hlt T) (hab ▸ hc b) (hc a)
  have := Fintype.card_le_of_injective c hinj
  simp at this
  omega

/-- The string that copies `x` below `a`, has a one at `b` and on `P`, and zeros elsewhere. -/
noncomputable def mkString (x : ℕ → Fin 2) (a b : ℕ) (P : Finset ℕ) : ℕ → Fin 2 := fun i =>
  if i < a then x i else if i = b ∨ i ∈ P then 1 else 0

lemma mkString_lt {x : ℕ → Fin 2} {a b i : ℕ} {P : Finset ℕ} (h : i < a) :
    mkString x a b P i = x i := by simp [mkString, h]

lemma mkString_mem {u p : ℕ → ℕ} (hup : ∀ t, u t < p t) (hpu : ∀ t, p t < u (t + 1))
    {x : ℕ → Fin 2} (hx : x ∈ Surv u p) {T t n : ℕ} (hT : 2 * T ≤ t) (hT0 : T < t)
    (hn : n ≤ p (t + 1)) {P : Finset ℕ} (hP : P ⊆ Finset.Ioo (u t) n) :
    mkString x (u T) (u t) P ∈ Surv u p := by
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun t => (hup t).trans (hpu t)
  have hP' : ∀ i ∈ P, u t < i ∧ i < n := fun i hi => by simpa using hP hi
  have hmid : ∀ i, u T ≤ i → i < u t → mkString x (u T) (u t) P i = 0 := by
    intro i h1 h2
    have h3 : i ∉ P := fun hi => absurd (hP' i hi).1 (by omega)
    simp [mkString, h3, h1.not_gt, h2.ne]
  intro s hs i hi1 hi2
  rcases lt_trichotomy s t with hst | rfl | hst
  · by_cases hsT : s < T
    · have hle : u (s + 1) ≤ u T := hu.monotone hsT
      rw [mkString_lt (by omega)]
      refine hx s (fun hl => hs ?_) i hi1 hi2
      refine ⟨?_, fun r h1 h2 => ?_⟩
      · rw [mkString_lt (hu hsT)]; exact hl.1
      · rw [mkString_lt (hu (h2.trans hsT))]; exact hl.2 r h1 h2
    · have h1 : u T ≤ u s := hu.monotone (by omega)
      have h2 : u (s + 1) ≤ u t := hu.monotone hst
      have := hup s
      exact hmid i (by omega) (by omega)
  · refine absurd ⟨?_, fun r h1 h2 => ?_⟩ hs
    · have : ¬ u s < u T := (hu.monotone hT0.le).not_gt
      simp [mkString, this]
    · exact hmid _ (hu.monotone (by omega)) (hu h2)
  · have hp : StrictMono p := strictMono_nat_of_lt_succ fun t => (hpu t).trans (hup _)
    have h1 : p (t + 1) ≤ p s := hp.monotone hst
    have h2 := hup s
    have h3 : u t < u s := hu hst
    have h4 : u T < u t := hu hT0
    have h5 : i ∉ P := fun hi => absurd (hP' i hi).2 (by omega)
    simp [mkString, h5, show ¬ i < u T by omega, show i ≠ u t by omega]

lemma mkString_injOn (x : ℕ → Fin 2) {a b n : ℕ} (hab : a ≤ b) :
    InjOn (mkString x a b) (Finset.Ioo b n).powerset := by
  intro P hP Q hQ h
  have key : ∀ R ∈ (Finset.Ioo b n).powerset, ∀ i, i ∈ R ↔ b < i ∧ mkString x a b R i = 1 := by
    intro R hR i
    have hR' : i ∈ R → b < i := fun hi => (by simpa using (Finset.mem_powerset.1 hR) hi : _ ∧ _).1
    constructor
    · intro hi
      have := hR' hi
      exact ⟨this, by simp [mkString, hi, show ¬ i < a by omega]⟩
    · rintro ⟨h1, h2⟩
      by_contra hi
      simp [mkString, hi, show ¬ i < a by omega, h1.ne'] at h2
  ext i
  rw [key P hP, key Q hQ, h]

/-- Distinct strings that vanish from position `n` on have values at least `2⁻ⁿ` apart. -/
lemma le_abs_ofDigits_sub {x y : ℕ → Fin 2} {n : ℕ} (hx : ∀ i, n ≤ i → x i = 0)
    (hy : ∀ i, n ≤ i → y i = 0) (hxy : x ≠ y) :
    ((2 : ℝ) ^ n)⁻¹ ≤ |Real.ofDigits x - Real.ofDigits y| := by
  classical
  let F : (ℕ → Fin 2) → Finset ℕ := fun x => (Finset.range n).filter fun i => x (n - 1 - i) = 1
  have hval : ∀ x : ℕ → Fin 2, (∀ i, n ≤ i → x i = 0) →
      Real.ofDigits x = ((2 : ℝ) ^ n)⁻¹ * ((∑ i ∈ F x, 2 ^ i : ℕ) : ℝ) := by
    intro x hx
    have h0 : Real.ofDigits x = ∑ i ∈ Finset.range n, Real.ofDigitsTerm x i := by
      rw [Real.ofDigits]
      refine tsum_eq_sum fun i hi => ?_
      simp [Real.ofDigitsTerm, hx i (by simpa using hi)]
    rw [h0, ← Finset.sum_range_reflect, Finset.sum_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i < n := by simpa using hi
    have e : (2 : ℝ) ^ n = 2 ^ i * 2 ^ (n - 1 - i + 1) := by rw [← pow_add]; congr 1; omega
    by_cases h : x (n - 1 - i) = 1
    · simp only [Real.ofDigitsTerm, h]
      rw [e]; simp
    · have : x (n - 1 - i) = 0 := by omega
      simp [Real.ofDigitsTerm, this]
  have hne : (∑ i ∈ F x, 2 ^ i : ℕ) ≠ ∑ i ∈ F y, 2 ^ i := by
    intro h
    have hF : F x = F y := Finset.geomSum_injective le_rfl h
    refine hxy (funext fun i => ?_)
    by_cases hi : n ≤ i
    · rw [hx i hi, hy i hi]
    · have h1 : (n - 1 - i) ∈ F x ↔ (n - 1 - i) ∈ F y := by rw [hF]
      have h2 : n - 1 - (n - 1 - i) = i := by omega
      simp only [F, Finset.mem_filter, Finset.mem_range, h2, show n - 1 - i < n by omega,
        true_and] at h1
      omega
  rw [hval x hx, hval y hy, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine le_mul_of_one_le_right (by positivity) ?_
  have : (1 : ℤ) ≤ |((∑ i ∈ F x, 2 ^ i : ℕ) : ℤ) - ((∑ i ∈ F y, 2 ^ i : ℕ) : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
  exact_mod_cast this

/-! ### Choice of the depths -/

/-- The recursive choice of depths. -/
lemma exists_depths (g : ℕ → ℝ≥0∞ → ℝ≥0∞) (hg : ∀ l, Tendsto (g l) (𝓝 0) (𝓝 0))
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) atTop) :
    ∃ u p : ℕ → ℕ, (∀ t, u t < p t) ∧ (∀ t, p t < u (t + 1)) ∧
      (∀ t : ℕ, ∀ r : ℝ, 0 < r → r ≤ (t + 1) * ((2 : ℝ) ^ p t)⁻¹ →
        (2 : ℝ) ^ (t * (u t + 1)) ≤ ω r) ∧
      ∀ t : ℕ, ∀ l ≤ t, (2 : ℝ≥0∞) ^ (t * p t) * g l ((2 : ℝ≥0∞) ^ u (t + 1))⁻¹
        ≤ ((2 : ℝ≥0∞) ^ (2 * t))⁻¹ := by
  have hhalf : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhalf' : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞) ^ n)⁻¹) atTop (𝓝 0) := by
    simp [ENNReal.inv_pow]
  have h1 : ∀ t a : ℕ, ∃ b, a < b ∧ ∀ r : ℝ, 0 < r → r ≤ (t + 1) * ((2 : ℝ) ^ b)⁻¹ →
      (2 : ℝ) ^ (t * (a + 1)) ≤ ω r := by
    intro t a
    have h := hω.eventually_ge_atTop ((2 : ℝ) ^ (t * (a + 1)))
    obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    have h2 : Tendsto (fun n : ℕ => ((t : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simpa using hhalf.const_mul ((t : ℝ) + 1)
    obtain ⟨b, hb1, hb2⟩ := ((h2.eventually_lt_const (show (0:ℝ) < δ from hδ)).and
      (eventually_gt_atTop a)).exists
    exact ⟨b, hb2, fun r hr hr' => hδ' ⟨hr, hr'.trans_lt hb1⟩⟩
  have h2 : ∀ t b : ℕ, ∃ a, b < a ∧ ∀ l ≤ t, (2 : ℝ≥0∞) ^ (t * b) * g l ((2 : ℝ≥0∞) ^ a)⁻¹
        ≤ ((2 : ℝ≥0∞) ^ (2 * t))⁻¹ := by
    intro t b
    have h3 : ∀ l, ∀ᶠ a : ℕ in atTop, (2 : ℝ≥0∞) ^ (t * b) * g l ((2 : ℝ≥0∞) ^ a)⁻¹
        ≤ ((2 : ℝ≥0∞) ^ (2 * t))⁻¹ := by
      intro l
      have h4 : Tendsto (fun a : ℕ => (2 : ℝ≥0∞) ^ (t * b) * g l ((2 : ℝ≥0∞) ^ a)⁻¹) atTop
          (𝓝 ((2 : ℝ≥0∞) ^ (t * b) * 0)) :=
        ENNReal.Tendsto.const_mul ((hg l).comp hhalf') (Or.inr (by simp))
      rw [mul_zero] at h4
      exact (h4.eventually_lt_const (by simp)).mono fun _ h => h.le
    have h5 := (eventually_all_finset (Finset.range (t + 1))).2 fun l _ => h3 l
    obtain ⟨a, ha1, ha2⟩ := (h5.and (eventually_gt_atTop b)).exists
    exact ⟨a, ha2, fun l hl => ha1 l (by simpa using Nat.lt_succ_of_le hl)⟩
  choose P hP1 hP2 using h1
  choose Q hQ1 hQ2 using h2
  let u : ℕ → ℕ := fun t => Nat.rec 0 (fun t a => Q t (P t a)) t
  refine ⟨u, fun t => P t (u t), fun t => hP1 t _, fun t => hQ1 t _, fun t => hP2 t _,
    fun t => hQ2 t _⟩

/-! ### Finite powers are small -/

/-- The set of values of the surviving strings. -/
noncomputable def valueSet (u p : ℕ → ℕ) : Set ℝ := Real.ofDigits '' Surv u p

lemma edist_ofDigits_le {x y : ℕ → Fin 2} {n : ℕ} (h : ∀ i < n, x i = y i) :
    edist (Real.ofDigits x) (Real.ofDigits y) ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have := Real.abs_ofDigits_sub_ofDigits_le h
  rw [edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal this).trans ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

lemma mkMetric_power_eq_zero (g : ℕ → ℝ≥0∞ → ℝ≥0∞) (hmono : ∀ l, Monotone (g l))
    {u p : ℕ → ℕ} (hup : ∀ t, u t < p t) (hpu : ∀ t, p t < u (t + 1))
    (hsmall : ∀ t : ℕ, ∀ l ≤ t, (2 : ℝ≥0∞) ^ (t * p t) * g l ((2 : ℝ≥0∞) ^ u (t + 1))⁻¹
        ≤ ((2 : ℝ≥0∞) ^ (2 * t))⁻¹) (m l : ℕ) :
    Measure.mkMetric (g l) {y : Fin m → ℝ | ∀ c, y c ∈ valueSet u p} = 0 := by
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun t => (hup t).trans (hpu t)
  have hhalf' : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞) ^ n)⁻¹) atTop (𝓝 0) := by
    simp [ENNReal.inv_pow]
  let ι : ℕ → Type := fun T => Σ s : Fin (T + 1), Fin m → Fin (p (T + s)) → Fin 2
  let A : ∀ T, ι T → Set (Fin m → ℝ) := fun T i =>
    {y | ∃ x : Fin m → ℕ → Fin 2, (y = fun c => Real.ofDigits (x c)) ∧
      ∀ c, x c ∈ Surv u p ∧ ¬ Label u (T + i.1) (x c) ∧ ∀ j : Fin (p (T + i.1)), x c j = i.2 c j}
  have hdiam : ∀ T (i : ι T), ediam (A T i) ≤ ((2 : ℝ≥0∞) ^ u (T + i.1 + 1))⁻¹ := by
    intro T i
    refine ediam_le ?_
    rintro _ ⟨x, rfl, hx⟩ _ ⟨y, rfl, hy⟩
    refine edist_pi_le_iff.2 fun c => edist_ofDigits_le fun j hj => ?_
    by_cases h : j < p (T + i.1)
    · rw [(hx c).2.2 ⟨j, h⟩, (hy c).2.2 ⟨j, h⟩]
    · rw [(hx c).1 _ (hx c).2.1 j (by omega) hj, (hy c).1 _ (hy c).2.1 j (by omega) hj]
  refine le_antisymm ?_ zero_le
  refine (Measure.mkMetric_le_liminf_sum _ (l := atTop) (fun T : ℕ => ((2 : ℝ≥0∞) ^ T)⁻¹)
    hhalf' A ?_ ?_ (g l)).trans ?_
  · refine Eventually.of_forall fun T i => (hdiam T i).trans ?_
    gcongr
    · norm_num
    · have := hu.id_le (T + i.1 + 1)
      simp only [id] at this
      omega
  · filter_upwards [eventually_ge_atTop m] with T hT y hy
    choose x hx hxy using hy
    obtain ⟨s, hs⟩ := exists_missing_label u hT x
    exact mem_iUnion.2 ⟨⟨s, fun c j => x c j⟩, x, (funext hxy).symm, fun c => ⟨hx c, hs c,
      fun _ => rfl⟩⟩
  · have hbound : ∀ᶠ T : ℕ in atTop, ∑ i, g l (ediam (A T i)) ≤ ((2 : ℝ≥0∞) ^ T)⁻¹ := by
      filter_upwards [eventually_ge_atTop m, eventually_ge_atTop l] with T hT hl
      calc ∑ i, g l (ediam (A T i))
          ≤ ∑ i : ι T, g l ((2 : ℝ≥0∞) ^ u (T + i.1 + 1))⁻¹ :=
            Finset.sum_le_sum fun i _ => hmono l (hdiam T i)
        _ = ∑ s : Fin (T + 1), (2 : ℝ≥0∞) ^ (m * p (T + s)) *
              g l ((2 : ℝ≥0∞) ^ u (T + s + 1))⁻¹ := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp [← pow_mul, mul_comm]
        _ ≤ ∑ s : Fin (T + 1), ((2 : ℝ≥0∞) ^ (2 * T))⁻¹ := by
            refine Finset.sum_le_sum fun s _ => ?_
            refine le_trans ?_ ((hsmall (T + s) l (by omega)).trans ?_)
            · gcongr
              · norm_num
              · omega
            · gcongr
              · norm_num
              · omega
        _ = (T + 1 : ℕ) * ((2 : ℝ≥0∞) ^ (2 * T))⁻¹ := by simp
        _ ≤ (2 : ℝ≥0∞) ^ T * ((2 : ℝ≥0∞) ^ (2 * T))⁻¹ := by
            gcongr
            exact_mod_cast (Nat.lt_two_pow_self (n := T))
        _ = ((2 : ℝ≥0∞) ^ T)⁻¹ := by
            rw [two_mul, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
              ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    exact (liminf_le_liminf hbound).trans_eq hhalf'.liminf_eq

/-! ### Every open piece needs many balls -/

/-- The number of radius-`r` balls needed for a set containing the image of all surviving
extensions of fixed prefixes. -/
lemma two_pow_le_externalCoveringNumber {u p : ℕ → ℕ} (hup : ∀ t, u t < p t)
    (hpu : ∀ t, p t < u (t + 1)) {d : ℕ} {Y : Type*} [MetricSpace Y] {f : (Fin d → ℝ) → Y}
    {L : ℝ} (hL : 1 ≤ L)
    (hf : ∀ a b, (∀ c, a c ∈ Icc (0 : ℝ) 1) → (∀ c, b c ∈ Icc (0 : ℝ) 1) →
      dist a b ≤ L * dist (f a) (f b))
    {x₀ : Fin d → ℕ → Fin 2} (hx₀ : ∀ c, x₀ c ∈ Surv u p) {T : ℕ} {A : Set Y}
    (hA : ∀ x : Fin d → ℕ → Fin 2, (∀ c, x c ∈ Surv u p) →
      (∀ c, ∀ i < u T, x c i = x₀ c i) → f (fun c => Real.ofDigits (x c)) ∈ A)
    {t n : ℕ} (hT : 2 * T ≤ t) (hT0 : T < t) (hn0 : u t < n) (hn : n ≤ p (t + 1))
    {r : ℝ≥0} (hr : 2 * L * r < ((2 : ℝ) ^ n)⁻¹) :
    (2 : ℕ∞) ^ (d * (n - u t - 1)) ≤ externalCoveringNumber r A := by
  classical
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun t => (hup t).trans (hpu t)
  let I : Finset (Fin d → Finset ℕ) := Fintype.piFinset fun _ => (Finset.Ioo (u t) n).powerset
  let s : (Fin d → Finset ℕ) → Fin d → ℕ → Fin 2 := fun P c => mkString (x₀ c) (u T) (u t) (P c)
  let F : (Fin d → Finset ℕ) → Y := fun P => f fun c => Real.ofDigits (s P c)
  have hcube : ∀ P c, Real.ofDigits (s P c) ∈ Icc (0 : ℝ) 1 := fun P c =>
    ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  have hvan : ∀ P ∈ I, ∀ c, ∀ i, n ≤ i → s P c i = 0 := by
    intro P hP c i hi
    have h1 : P c ⊆ Finset.Ioo (u t) n := by simpa [I] using Fintype.mem_piFinset.1 hP c
    have h2 : i ∉ P c := fun h => by have := h1 h; simp at this; omega
    have h3 := hu hT0
    simp [s, mkString, h2, show ¬ i < u T by omega, show i ≠ u t by omega]
  have hsep : ∀ P ∈ I, ∀ Q ∈ I, P ≠ Q → 2 * (r : ℝ) < dist (F P) (F Q) := by
    intro P hP Q hQ hPQ
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hPQ
    have h1 : s P c ≠ s Q c := fun h => hc
      (mkString_injOn (x₀ c) (hu hT0).le (Fintype.mem_piFinset.1 hP c)
        (Fintype.mem_piFinset.1 hQ c) h)
    have h2 := le_abs_ofDigits_sub (hvan P hP c) (hvan Q hQ c) h1
    have h3 := hf _ _ (hcube P) (hcube Q)
    have h4 := dist_le_pi_dist (fun c => Real.ofDigits (s P c)) (fun c => Real.ofDigits (s Q c)) c
    rw [Real.dist_eq] at h4
    have h5 : L * (2 * r) < L * dist (F P) (F Q) := by
      calc L * (2 * r) = 2 * L * r := by ring
        _ < _ := hr
        _ ≤ _ := h2.trans (h4.trans h3)
    exact lt_of_mul_lt_mul_left h5 (by linarith)
  have hinj : InjOn F I := by
    intro P hP Q hQ h
    by_contra hne
    have := hsep P hP Q hQ hne
    rw [h, dist_self] at this
    have := r.coe_nonneg
    linarith
  have hsub : F '' I ⊆ A := by
    rintro _ ⟨P, hP, rfl⟩
    refine hA _ (fun c => ?_) fun c i hi => mkString_lt hi
    exact mkString_mem hup hpu (hx₀ c) hT hT0 hn (by simpa [I] using Fintype.mem_piFinset.1 hP c)
  have hS : IsSeparated ((2 * r : ℝ≥0) : ℝ≥0∞) (F '' (I : Set (Fin d → Finset ℕ))) := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    have := hsep P hP Q hQ (fun h => hne (by rw [h]))
    rw [edist_dist, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top]
    simpa using this
  have h6 := (hS.encard_le_packingNumber hsub).trans
    (packingNumber_two_mul_le_externalCoveringNumber r A)
  rw [hinj.encard_image, encard_coe_eq_coe_finsetCard] at h6
  refine le_trans (le_of_eq ?_) h6
  simp [I, ← pow_mul, mul_comm]

/-- The normalized covering numbers of a set containing the image of all surviving extensions of
fixed prefixes tend to infinity. -/
lemma tendsto_covering_of_extensions {u p : ℕ → ℕ} (hup : ∀ t, u t < p t)
    (hpu : ∀ t, p t < u (t + 1)) {ω : ℝ → ℝ}
    (hω : ∀ t : ℕ, ∀ r : ℝ, 0 < r → r ≤ (t + 1) * ((2 : ℝ) ^ p t)⁻¹ →
        (2 : ℝ) ^ (t * (u t + 1)) ≤ ω r)
    {d : ℕ} {Y : Type*} [MetricSpace Y] {f : (Fin d → ℝ) → Y} {L : ℝ} (hL : 1 ≤ L)
    (hf : ∀ a b, (∀ c, a c ∈ Icc (0 : ℝ) 1) → (∀ c, b c ∈ Icc (0 : ℝ) 1) →
      dist a b ≤ L * dist (f a) (f b))
    {x₀ : Fin d → ℕ → Fin 2} (hx₀ : ∀ c, x₀ c ∈ Surv u p) {T : ℕ} {A : Set Y}
    (hA : ∀ x : Fin d → ℕ → Fin 2, (∀ c, x c ∈ Surv u p) →
      (∀ c, ∀ i < u T, x c i = x₀ c i) → f (fun c => Real.ofDigits (x c)) ∈ A) :
    Tendsto (fun r : ℝ => ENNReal.ofReal (ω r * r ^ d) *
      (externalCoveringNumber r.toNNReal A : ℝ≥0∞)) (𝓝[>] 0) (𝓝 ⊤) := by
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun t => (hup t).trans (hpu t)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun t => (hpu t).trans (hup _)
  have hL0 : 0 < L := by linarith
  refine ENNReal.tendsto_nhds_top fun M => ?_
  -- choose the threshold step
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ((M : ℝ) * (6 * L) ^ d) one_lt_two
  set t₀ := 2 * T + 1 + d + s with ht₀
  have hδ : 0 < ((2 : ℝ) ^ p t₀)⁻¹ / (3 * L) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have hx1 : 3 * L * r < ((2 : ℝ) ^ p t₀)⁻¹ := by
    rw [lt_div_iff₀ (by positivity)] at hr1; linarith
  have hle1 : ((2 : ℝ) ^ p t₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 3 * L * r) (y := (2 : ℝ)⁻¹)
    (by positivity) (by linarith) (by norm_num) (by norm_num)
  rw [inv_pow] at hn1 hn2
  -- the step containing `n`
  have hpn : p t₀ ≤ n := by
    have h1 := hn1.trans hx1
    rw [inv_lt_inv₀ (by positivity) (by positivity), pow_lt_pow_iff_right₀ one_lt_two] at h1
    omega
  have hex : ∃ t, n < p t := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hp.id_le (n + 1))⟩
  obtain ⟨t, ht1, ht2⟩ : ∃ t, p t ≤ n ∧ n < p (t + 1) := by
    classical
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≠ 0 := by
      intro h
      rw [h] at h1
      have := hp.monotone (Nat.zero_le t₀)
      omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h2
    refine ⟨t, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [ht] at h1; exact h1
  have htt : t₀ ≤ t := by
    by_contra h
    have := hp.monotone (show t + 1 ≤ t₀ by omega)
    omega
  have hut : u t < n := (hup t).trans_le ht1
  have hcov := two_pow_le_externalCoveringNumber hup hpu hL hf hx₀ hA (t := t) (n := n)
    (by omega) (by omega) hut ht2.le (r := r.toNNReal) (by
      rw [Real.coe_toNNReal _ hr0.le]
      have : 0 < L * r := by positivity
      linarith)
  have hωr : (2 : ℝ) ^ (t * (u t + 1)) ≤ ω r := by
    refine hω t r hr0 ?_
    have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ p t)⁻¹ := by
      gcongr
      norm_num
    have h2 : r ≤ 3 * L * r := by nlinarith
    have h3 : 0 < ((2 : ℝ) ^ p t)⁻¹ := by positivity
    have h4 : (0 : ℝ) ≤ t := by positivity
    nlinarith
  -- the real estimate
  have hreal : (M : ℝ) < ω r * r ^ d * 2 ^ (d * (n - u t - 1)) := by
    set W : ℝ := 2 ^ (u t + 1) with hW
    have hW2 : 2 ≤ W := by
      rw [hW, pow_succ]
      have : (1 : ℝ) ≤ 2 ^ u t := one_le_pow₀ one_le_two
      linarith
    have hW0 : 0 < W := by linarith
    have h1 : (6 * L * W)⁻¹ ≤ r * 2 ^ (n - u t - 1) := by
      have e : (2 : ℝ) ^ (n + 1) = 2 * (W * 2 ^ (n - u t - 1)) := by
        rw [hW, ← pow_add, ← pow_succ']; congr 1; omega
      rw [e] at hn1
      set Z : ℝ := 2 ^ (n - u t - 1) with hZ
      have hZ0 : 0 < Z := by positivity
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at hn1
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    have h2 : ((6 * L * W)⁻¹) ^ d ≤ r ^ d * 2 ^ (d * (n - u t - 1)) := by
      calc _ ≤ (r * 2 ^ (n - u t - 1)) ^ d := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul, mul_comm d]
    have h3 : (2 : ℝ) ^ (t * (u t + 1)) = W ^ (t - d) * W ^ d := by
      rw [← pow_add, hW, ← pow_mul]; congr 1
      rw [Nat.sub_add_cancel (by omega), mul_comm]
    have h4 : (2 : ℝ) ^ s ≤ W ^ (t - d) := by
      calc (2 : ℝ) ^ s ≤ 2 ^ (t - d) := pow_le_pow_right₀ one_le_two (by omega)
        _ ≤ _ := by gcongr
    calc (M : ℝ) < 2 ^ s / (6 * L) ^ d := by rwa [lt_div_iff₀ (by positivity)]
      _ ≤ W ^ (t - d) / (6 * L) ^ d := by gcongr
      _ = (2 : ℝ) ^ (t * (u t + 1)) * ((6 * L * W)⁻¹) ^ d := by
        rw [h3, inv_pow, mul_pow (6 * L) W]; field_simp
      _ ≤ ω r * (r ^ d * 2 ^ (d * (n - u t - 1))) := by
        apply mul_le_mul hωr h2 (by positivity)
        exact le_trans (by positivity) hωr
      _ = _ := by ring
  have hω0 : 0 ≤ ω r := le_trans (by positivity) hωr
  calc (M : ℝ≥0∞) = ENNReal.ofReal M := by simp
    _ < ENNReal.ofReal (ω r * r ^ d * 2 ^ (d * (n - u t - 1))) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg M)).2 hreal
    _ = ENNReal.ofReal (ω r * r ^ d) * ((2 : ℕ∞) ^ (d * (n - u t - 1)) : ℕ∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp
    _ ≤ _ := by gcongr

/-! ### The Baire transfer -/

/-- Covering numbers do not change under closure. -/
lemma externalCoveringNumber_closure_le {Y : Type*} [MetricSpace Y] (ε : ℝ≥0) (A : Set Y) :
    externalCoveringNumber ε (closure A) ≤ externalCoveringNumber ε A := by
  refine le_iInf₂ fun C hC => ?_
  by_cases hfin : C.Finite
  · refine IsCover.externalCoveringNumber_le_encard ?_
    rw [isCover_iff_subset_iUnion_closedBall] at hC ⊢
    exact closure_minimal hC (hfin.isClosed_biUnion fun _ _ => isClosed_closedBall)
  · rw [Set.Infinite.encard_eq hfin]; exact le_top

/-- A countable cover of the image of `K ^ d` has a member whose closure contains the image of all
surviving extensions of some fixed prefixes. -/
lemma exists_member_extensions {u p : ℕ → ℕ} (hu : StrictMono u) {d : ℕ} {Y : Type*}
    [MetricSpace Y] {f : (Fin d → ℝ) → Y}
    (hf : ContinuousOn f {y | ∀ c, y c ∈ Icc (0 : ℝ) 1}) {ι : Type*} [Countable ι]
    (E : ι → Set Y) (hE : f '' {y | ∀ c, y c ∈ valueSet u p} ⊆ ⋃ i, E i) :
    ∃ i, ∃ x₀ : Fin d → ℕ → Fin 2, (∀ c, x₀ c ∈ Surv u p) ∧ ∃ T,
      ∀ x : Fin d → ℕ → Fin 2, (∀ c, x c ∈ Surv u p) → (∀ c, ∀ i < u T, x c i = x₀ c i) →
        f (fun c => Real.ofDigits (x c)) ∈
          closure (E i ∩ f '' {y | ∀ c, y c ∈ valueSet u p}) := by
  let X := Fin d → Surv u p
  have : CompactSpace (Surv u p) := isCompact_iff_compactSpace.1 (isClosed_surv u p).isCompact
  let Φ : X → Y := fun x => f fun c => Real.ofDigits (x c).1
  have hΦ : Continuous Φ := by
    refine hf.comp_continuous (continuous_pi fun c => Real.continuous_ofDigits.comp
      (continuous_subtype_val.comp (continuous_apply c))) fun x c =>
        ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  have hmem : ∀ x : X, Φ x ∈ f '' {y | ∀ c, y c ∈ valueSet u p} := fun x =>
    ⟨_, fun c => ⟨_, (x c).2, rfl⟩, rfl⟩
  have : Nonempty X := ⟨fun _ => ⟨_, zero_mem_surv u p⟩⟩
  obtain ⟨i, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i => closure (Φ ⁻¹' E i)) (fun i => isClosed_closure) (by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hE (hmem x))
      exact mem_iUnion.2 ⟨i, subset_closure hi⟩)
  refine ⟨i, fun c => (x₀ c).1, fun c => (x₀ c).2, ?_⟩
  by_contra! hcon
  choose x hx hxe hxn using hcon
  let z : ℕ → X := fun T c => ⟨x T c, hx T c⟩
  have hz : Tendsto z atTop (𝓝 x₀) := by
    refine tendsto_pi_nhds.2 fun c => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with T hT
    exact (hxe T c j (hT.trans_le (hu.id_le T))).symm
  obtain ⟨T, hT⟩ := (hz.eventually (mem_interior_iff_mem_nhds.1 hx₀)).exists
  refine hxn T ?_
  have h1 : Φ (z T) ∈ closure (Φ '' (Φ ⁻¹' E i)) :=
    image_closure_subset_closure_image hΦ ⟨_, hT, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hy, hmem y⟩

/-- The compact set of parameters: every finite power is null for all the gauges, while every
countable cover of a bi-Lipschitz image of a finite power has a member with large covering
numbers. -/
theorem exists_parameter_set (g : ℕ → ℝ≥0∞ → ℝ≥0∞) (hmono : ∀ l, Monotone (g l))
    (hg : ∀ l, Tendsto (g l) (𝓝 0) (𝓝 0)) (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) atTop) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc 0 1 ∧
      (∀ m l, Measure.mkMetric (g l) {y : Fin m → ℝ | ∀ c, y c ∈ K} = 0) ∧
      ∀ (d : ℕ) (Y : Type) [MetricSpace Y] (f : (Fin d → ℝ) → Y) (L : ℝ), 1 ≤ L →
        ContinuousOn f {y | ∀ c, y c ∈ Icc (0 : ℝ) 1} →
        (∀ a b, (∀ c, a c ∈ Icc (0 : ℝ) 1) → (∀ c, b c ∈ Icc (0 : ℝ) 1) →
          dist a b ≤ L * dist (f a) (f b)) →
        ∀ (ι : Type) [Countable ι] (E : ι → Set Y), f '' {y | ∀ c, y c ∈ K} ⊆ ⋃ i, E i →
          ∃ i, Tendsto (fun r : ℝ => ENNReal.ofReal (ω r * r ^ d) *
            (externalCoveringNumber r.toNNReal (E i ∩ f '' {y | ∀ c, y c ∈ K}) : ℝ≥0∞))
              (𝓝[>] 0) (𝓝 ⊤) := by
  obtain ⟨u, p, hup, hpu, hω', hsmall⟩ := exists_depths g hg ω hω
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun t => (hup t).trans (hpu t)
  refine ⟨valueSet u p, (isClosed_surv u p).isCompact.image Real.continuous_ofDigits, ?_,
    mkMetric_power_eq_zero g hmono hup hpu hsmall, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  · intro d Y _ f L hL hfc hf ι _ E hE
    obtain ⟨i, x₀, hx₀, T, hT⟩ := exists_member_extensions hu hfc E hE
    refine ⟨i, ?_⟩
    have h := tendsto_covering_of_extensions hup hpu hω' hL hf hx₀ hT
    refine tendsto_nhds_top_mono h (Eventually.of_forall fun r => ?_)
    have := externalCoveringNumber_closure_le r.toNNReal
      (E i ∩ f '' {y | ∀ c, y c ∈ valueSet u p})
    dsimp only
    gcongr

/-! ### Lower box dimension -/

/-- The lower box dimension of a set `A` in a metric space: the lower limit as `r` decreases to
zero of `log N(A, r) / log (1 / r)`, where `N(A, r)` is the least number of closed balls of radius
`r` covering `A`. -/
noncomputable def lowerBoxDim {X : Type*} [PseudoEMetricSpace X] (A : Set X) : EReal :=
  liminf (fun r : ℝ => ENNReal.log (externalCoveringNumber r.toNNReal A : ℝ≥0∞) /
    ((Real.log (1 / r) : ℝ) : EReal)) (𝓝[>] 0)

/-- For a bounded set in a proper metric space, the covering number in the definition of
`lowerBoxDim` is the least size of a finite family of closed balls of radius `r` covering `A`. -/
theorem isLeast_covering_number {X : Type*} [MetricSpace X] [ProperSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    externalCoveringNumber r.toNNReal A ≠ ⊤ ∧
    IsLeast {k : ℕ | ∃ C : Finset X, C.card = k ∧ A ⊆ ⋃ y ∈ C, closedBall y r}
      (externalCoveringNumber r.toNNReal A).toNat := by
  have hr' : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr.le
  obtain ⟨C, -, hCf, hC⟩ := exists_finite_isCover_of_isCompact_closure
    (ε := r.toNNReal) (by simpa using hr) hA.isCompact_closure
  have htop : externalCoveringNumber r.toNNReal A ≠ ⊤ :=
    ne_top_of_le_ne_top (by simpa using hCf) hC.externalCoveringNumber_le_encard
  refine ⟨htop, ?_, ?_⟩
  · have hne : Nonempty {C : Set X // IsCover r.toNNReal A C} := ⟨⟨C, hC⟩⟩
    obtain ⟨⟨D, hD⟩, hDe⟩ := ENat.exists_eq_iInf
      (fun C : {C : Set X // IsCover r.toNNReal A C} => (C : Set X).encard)
    have hDe' : D.encard = externalCoveringNumber r.toNNReal A := by
      rw [externalCoveringNumber, iInf_subtype']; exact hDe
    have hDf : D.Finite := by
      rw [← encard_ne_top_iff, hDe']; exact htop
    refine ⟨hDf.toFinset, ?_, ?_⟩
    · rw [← hDe', hDf.encard_eq_coe_toFinset_card]; simp
    · have := hD.subset_iUnion_closedBall
      rw [hr'] at this
      simpa using this
  · rintro k ⟨D, rfl, hD⟩
    have h : IsCover r.toNNReal A (D : Set X) := by
      rw [isCover_iff_subset_iUnion_closedBall, hr']
      simpa using hD
    have h1 := h.externalCoveringNumber_le_encard
    rw [encard_coe_eq_coe_finsetCard] at h1
    exact ENat.toNat_le_of_le_natCast h1

/-- For a nonempty bounded set in a proper metric space, `lowerBoxDim` is the usual lower limit of
quotients of real logarithms. -/
theorem lowerBoxDim_eq_liminf_real {X : Type*} [MetricSpace X] [ProperSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    lowerBoxDim A = liminf (fun r : ℝ =>
      ((Real.log (externalCoveringNumber r.toNNReal A).toNat / Real.log (1 / r) : ℝ) : EReal))
        (𝓝[>] 0) := by
  refine liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h1 := (isLeast_covering_number hA hr).1
  have h2 : 0 < externalCoveringNumber r.toNNReal A := externalCoveringNumber_pos_iff.2 hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h1
  rw [← hk] at h2 ⊢
  have h3 : 0 < k := by exact_mod_cast h2
  rw [EReal.coe_div]
  congr 1
  have : ((k : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := by simp
  rw [this, ENNReal.log_ofReal_of_pos (by exact_mod_cast h3)]
  simp

/-- `lowerBoxDim` is monotone. -/
theorem lowerBoxDim_mono {X : Type*} [PseudoEMetricSpace X] {A B : Set X} (h : A ⊆ B) :
    lowerBoxDim A ≤ lowerBoxDim B := by
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  have h1 : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by
    rw [le_div_iff₀ hr.1]; linarith [hr.2])
  have h2 : ENNReal.log (externalCoveringNumber r.toNNReal A : ℝ≥0∞) ≤
      ENNReal.log (externalCoveringNumber r.toNNReal B : ℝ≥0∞) :=
    ENNReal.log_monotone (by exact_mod_cast externalCoveringNumber_mono_set h)
  exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast h1) h2

lemma tendsto_log_inv : Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] 0) atTop := by
  simpa only [one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Normalized covering numbers that beat `1 / log (1 / r)` force the full dimension. -/
lemma le_lowerBoxDim_of_tendsto {X : Type*} [PseudoEMetricSpace X] {A : Set X} {d : ℕ}
    (h : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.log (1 / r) * r ^ d) *
      (externalCoveringNumber r.toNNReal A : ℝ≥0∞)) (𝓝[>] 0) (𝓝 ⊤)) :
    (d : EReal) ≤ lowerBoxDim A := by
  have hlim : Tendsto (fun r : ℝ =>
      (((d : ℝ) - Real.log (Real.log (1 / r)) / Real.log (1 / r) : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 ((d : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using (tendsto_const_nhds (x := (d : ℝ))).sub (h1.comp tendsto_log_inv)
  have e : ((d : ℝ) : EReal) = (d : EReal) := by simp
  rw [← e, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h.eventually_const_lt (show (1 : ℝ≥0∞) < ⊤ by simp),
    tendsto_log_inv.eventually_gt_atTop 0, self_mem_nhdsWithin] with r h1 h2 hr
  have hr : 0 < r := hr
  set l := Real.log (1 / r) with hl
  have hpos : 0 < l * r ^ d := by positivity
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast h2) (EReal.coe_ne_top _), ← EReal.coe_mul]
  have h3 : ENNReal.ofReal (l * r ^ d)⁻¹ ≤ (externalCoveringNumber r.toNNReal A : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_le_iff_le_mul (fun _ => by simpa using hpos) (by simp)]
    exact h1.le
  refine le_trans (le_of_eq ?_) (ENNReal.log_monotone h3)
  rw [ENNReal.log_ofReal_of_pos (by positivity)]
  congr 1
  have h4 : Real.log r = -l := by rw [hl]; simp
  rw [Real.log_inv, Real.log_mul h2.ne' (by positivity), Real.log_pow, h4]
  field_simp
  ring

/-- Covering numbers of order `r⁻ᵈ` bound the lower box dimension by `d`. -/
lemma lowerBoxDim_le_of_eventually {X : Type*} [PseudoEMetricSpace X] {A : Set X} {d : ℕ}
    {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, (externalCoveringNumber r.toNNReal A : ℝ≥0∞) ≤
      ENNReal.ofReal (C / r ^ d)) : lowerBoxDim A ≤ (d : EReal) := by
  have hlim : Tendsto (fun r : ℝ =>
      ((Real.log C / Real.log (1 / r) + d : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((d : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (tendsto_log_inv.const_div_atTop (Real.log C)).add_const (d : ℝ)
  have e : ((d : ℝ) : EReal) = (d : EReal) := by simp
  rw [← e, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h, tendsto_log_inv.eventually_gt_atTop 0, self_mem_nhdsWithin] with r h1 h2 hr
  have hr : 0 < r := hr
  set l := Real.log (1 / r) with hl
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast h2) (EReal.coe_ne_top _), ← EReal.coe_mul]
  refine (ENNReal.log_monotone h1).trans (le_of_eq ?_)
  rw [ENNReal.log_ofReal_of_pos (by positivity)]
  congr 1
  have h4 : Real.log r = -l := by rw [hl]; simp
  rw [Real.log_div hC.ne' (by positivity), Real.log_pow, h4]
  field_simp
  ring

/-- A subset of a Lipschitz image of the `d`-dimensional unit cube has lower box dimension at most
`d`. -/
lemma lowerBoxDim_le_of_subset_image {X : Type*} [MetricSpace X] {A : Set X} {d : ℕ}
    {f : (Fin d → ℝ) → X} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hA : A ⊆ f '' {y | ∀ c, y c ∈ Icc (0 : ℝ) 1}) : lowerBoxDim A ≤ (d : EReal) := by
  classical
  refine lowerBoxDim_le_of_eventually (C := ((L : ℝ) + 3) ^ d) (by positivity) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r ⟨hr0, hr1⟩
  set m : ℕ := ⌊((L : ℝ) + 1) / r⌋₊ + 1 with hm
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hm1 : ((L : ℝ) + 1) / r < m := by rw [hm]; exact_mod_cast Nat.lt_floor_add_one _
  let C : Finset X := (Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).image
    fun k => f fun c => (k c : ℝ) / m
  have hcov : IsCover r.toNNReal A (C : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal _ hr0.le]
    intro a ha
    obtain ⟨y, hy, rfl⟩ := hA ha
    let k : Fin d → ℕ := fun c => ⌊y c * m⌋₊
    refine mem_iUnion₂.2 ⟨f fun c => (k c : ℝ) / m, ?_, ?_⟩
    · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, ?_, rfl⟩)
      refine Fintype.mem_piFinset.2 fun c => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      refine Nat.floor_le_of_le ?_
      have := (hy c).2
      nlinarith
    · rw [mem_closedBall]
      have h1 : dist y (fun c => (k c : ℝ) / m) ≤ 1 / m := by
        refine (dist_pi_le_iff (by positivity)).2 fun c => ?_
        have h2 := Nat.floor_le (mul_nonneg (hy c).1 hm0.le)
        have h3 := Nat.lt_floor_add_one (y c * m)
        rw [Real.dist_eq, abs_le]
        have h4 : y c - (k c : ℝ) / m = (y c * m - k c) / m := by field_simp
        rw [h4]
        constructor
        · have : 0 ≤ (y c * m - k c) / m := div_nonneg (sub_nonneg.2 h2) hm0.le
          have : 0 < 1 / (m : ℝ) := by positivity
          linarith
        · gcongr
          simp only [k]
          linarith
      calc _ ≤ L * dist y (fun c => (k c : ℝ) / m) := hf.dist_le_mul _ _
        _ ≤ L * (1 / m) := by gcongr
        _ ≤ r := by
          rw [div_lt_iff₀ hr0] at hm1
          rw [mul_one_div, div_le_iff₀ hm0]
          linarith [mul_comm r (m : ℝ)]
  have h1 := hcov.externalCoveringNumber_le_encard
  rw [encard_coe_eq_coe_finsetCard] at h1
  have h2 : C.card ≤ (m + 1) ^ d := Finset.card_image_le.trans (by simp)
  have h3 : ((m : ℝ) + 1) ≤ (L + 3) / r := by
    have h4 : (m : ℝ) ≤ ((L : ℝ) + 1) / r + 1 := by
      rw [hm]; push_cast
      gcongr
      exact Nat.floor_le (by positivity)
    have h5 : 1 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    calc (m : ℝ) + 1 ≤ ((L : ℝ) + 1) / r + 1 / r + 1 / r := by linarith
      _ = _ := by ring
  have h6 : (C.card : ℝ) ≤ ((L : ℝ) + 3) ^ d / r ^ d := by
    calc (C.card : ℝ) ≤ ((m : ℝ) + 1) ^ d := by exact_mod_cast h2
      _ ≤ ((L + 3) / r) ^ d := by gcongr
      _ = _ := div_pow _ _ _
  calc (externalCoveringNumber r.toNNReal A : ℝ≥0∞) ≤ ((C.card : ℕ∞) : ℝ≥0∞) := by
        exact_mod_cast h1
    _ = ENNReal.ofReal (C.card : ℝ) := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal h6

/-! ### Null sets for all dilated gauges -/

/-- `A` has measure zero for the Hausdorff measures of all the gauges `r ↦ H j (C r)`. -/
def GaugeNull {κ : Type*} (H : κ → ℝ≥0∞ → ℝ≥0∞) {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Set X) : Prop :=
  ∀ (j : κ) (C : ℕ), Measure.mkMetric (fun r => H j (C * r)) A = 0

/-- Lipschitz images of null sets are null, with a dilation of the gauge. -/
lemma mkMetric_image_eq_zero {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {h : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone h)
    {f : X → Y} {s : Set X} {C : ℕ} (hf : LipschitzOnWith C f s)
    (hs : Measure.mkMetric (fun r => h (C * r)) s = 0) : Measure.mkMetric h (f '' s) = 0 := by
  rw [Measure.mkMetric_apply] at hs ⊢
  simp only [ENNReal.iSup_eq_zero] at hs ⊢
  intro r hr
  refine le_antisymm (le_of_forall_gt fun ε hε => ?_) zero_le
  have hδ : 0 < r / ((C : ℝ≥0∞) + 1) := ENNReal.div_pos hr.ne' (by finiteness)
  have h1 := hs _ hδ
  rw [← h1] at hε
  simp only [iInf_lt_iff] at hε ⊢
  obtain ⟨t, ht, htd, hsum⟩ := hε
  have key : ∀ n, ediam (f '' (t n ∩ s)) ≤ C * ediam (t n) := fun n => by
    refine ediam_image_le_iff.2 fun x hx y hy => (hf hx.2 hy.2).trans ?_
    simp only [ENNReal.coe_natCast]
    gcongr
    exact edist_le_ediam_of_mem hx.1 hy.1
  refine ⟨fun n => f '' (t n ∩ s), ?_, fun n => ?_, lt_of_le_of_lt ?_ hsum⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
    exact mem_iUnion.2 ⟨n, x, ⟨hn, hx⟩, rfl⟩
  · calc _ ≤ C * ediam (t n) := key n
      _ ≤ ((C : ℝ≥0∞) + 1) * (r / ((C : ℝ≥0∞) + 1)) := by
        gcongr
        · exact le_self_add
        · exact htd n
      _ ≤ r := ENNReal.mul_div_le
  · refine ENNReal.tsum_le_tsum fun n => iSup_le fun hn => ?_
    refine le_trans (hmono (key n)) ?_
    exact le_iSup (fun _ : (t n).Nonempty => h (C * ediam (t n)))
      ((image_nonempty.1 hn).mono inter_subset_left)

section GaugeNull

variable {κ : Type*} {H : κ → ℝ≥0∞ → ℝ≥0∞} {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

lemma GaugeNull.mono {A B : Set X} (hB : GaugeNull H B) (h : A ⊆ B) : GaugeNull H A :=
  fun j C => measure_mono_null h (hB j C)

lemma GaugeNull.iUnion {ι : Type*} [Countable ι] {A : ι → Set X} (h : ∀ i, GaugeNull H (A i)) :
    GaugeNull H (⋃ i, A i) := fun j C => measure_iUnion_null fun i => h i j C

lemma GaugeNull.image_lipschitzOn (hH : ∀ j, Monotone (H j)) {A : Set X} (hA : GaugeNull H A)
    {f : X → Y} {L : ℝ≥0} (hf : LipschitzOnWith L f A) : GaugeNull H (f '' A) := by
  intro j C
  obtain ⟨M, hM⟩ := exists_nat_ge L
  refine mkMetric_image_eq_zero (C := M) (fun a b hab => hH j (by gcongr)) (hf.weaken hM) ?_
  have := hA j (C * M)
  simpa [mul_assoc] using this

lemma GaugeNull.image_locally [SecondCountableTopology X] (hH : ∀ j, Monotone (H j)) {A : Set X}
    (hA : GaugeNull H A) {f : X → Y}
    (hf : ∀ x ∈ A, ∃ L : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith L f t) : GaugeNull H (f '' A) := by
  choose! L t ht hL using hf
  obtain ⟨S, hSA, hSc, hS⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := t) (s := A) fun x hx => mem_nhdsWithin_of_mem_nhds (ht x hx)
  have := hSc.to_subtype
  refine (GaugeNull.iUnion (A := fun x : S => f '' (t x ∩ A)) fun x => ?_).mono ?_
  · exact (hA.mono inter_subset_right).image_lipschitzOn hH
      ((hL x (hSA x.2)).mono inter_subset_left)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hS hx)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, x, ⟨hxy, hx⟩, rfl⟩

end GaugeNull

/-- Null sets for the gauges `r ^ (1 / (k + 1))` have Hausdorff dimension zero. -/
lemma dimH_eq_zero_of_forall {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (h : ∀ k : ℕ, Measure.mkMetric (fun r => r ^ (1 / ((k : ℝ) + 1))) A = 0) :
    dimH A = 0 := by
  have h1 : ∀ k : ℕ, dimH A ≤ ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := fun k => by
    refine dimH_le_of_hausdorffMeasure_ne_top ?_
    have := h k
    rw [Measure.hausdorffMeasure]
    push_cast
    rw [this]
    exact ENNReal.zero_ne_top
  have h2 : Tendsto (fun k : ℕ => ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm (ge_of_tendsto' h2 h1) zero_le

/-! ### Rational functions of finitely many generators -/

/-- The angle `(1 + x) / 4` attached to a parameter `x`. -/
noncomputable def angle (x : ℝ) : ℝ := (1 + x) / 4

/-- The evaluation point: the constant `i` and the points of the circle with given parameters. -/
noncomputable def evalPt {α : Type*} (y : α → ℝ) : Option α → ℂ
  | none => Complex.I
  | some c => Complex.exp (angle (y c) * Complex.I)

lemma contDiff_aeval {m : ℕ} (P : MvPolynomial (Option (Fin m)) ℤ) :
    ContDiff ℝ 1 fun y : Fin m → ℝ => MvPolynomial.aeval (evalPt y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p o hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine hp.mul ?_
    cases o with
    | none => exact contDiff_const
    | some c =>
      simp only [evalPt]
      refine Complex.contDiff_exp.comp (ContDiff.mul ?_ contDiff_const)
      refine Complex.ofRealCLM.contDiff.comp ?_
      change ContDiff ℝ 1 fun y : Fin m → ℝ => (1 + y c) / 4
      fun_prop

lemma countable_mvPolynomial (σ : Type) [Countable σ] : Countable (MvPolynomial σ ℤ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine MvPolynomial.cardinalMk_le_max.trans ?_
  simp

lemma mem_subring_closure_range {σ : Type*} (e : σ → ℂ) {z : ℂ}
    (hz : z ∈ Subring.closure (range e)) : ∃ P : MvPolynomial σ ℤ, MvPolynomial.aeval e P = z := by
  have h : Subring.closure (range e) ≤ (MvPolynomial.aeval (R := ℤ) e).range.toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, by simp⟩
  exact h hz

/-- All finite powers of the field generated by `i` and the points with parameters in `K` are null
as soon as all finite powers of `K` are. -/
lemma gaugeNull_field {κ : Type*} {H : κ → ℝ≥0∞ → ℝ≥0∞} (hH : ∀ j, Monotone (H j)) {K : Set ℝ}
    (hK : ∀ m, GaugeNull H {y : Fin m → ℝ | ∀ c, y c ∈ K}) (n : ℕ) :
    GaugeNull H {z : Fin n → ℂ | ∀ i, z i ∈
      Subfield.closure (range (evalPt (Subtype.val : K → ℝ)))} := by
  classical
  have hcount : ∀ m, Countable (MvPolynomial (Option (Fin m)) ℤ) := fun m =>
    countable_mvPolynomial _
  let D : (Σ m, (Fin n → MvPolynomial (Option (Fin m)) ℤ) ×
      (Fin n → MvPolynomial (Option (Fin m)) ℤ)) → Set (Fin n → ℂ) := fun a =>
    (fun (y : Fin a.1 → ℝ) i => MvPolynomial.aeval (evalPt y) (a.2.1 i) /
      MvPolynomial.aeval (evalPt y) (a.2.2 i)) ''
        {y | (∀ c, y c ∈ K) ∧ ∀ i, MvPolynomial.aeval (evalPt y) (a.2.2 i) ≠ 0}
  refine (GaugeNull.iUnion (A := D) fun a => ?_).mono fun z hz => ?_
  · refine GaugeNull.image_locally hH ((hK a.1).mono fun y hy => hy.1) fun y hy => ?_
    refine ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) (contDiffAt_pi.2 fun i => ?_)
    have h1 := (contDiff_aeval (a.2.1 i)).contDiffAt (x := y)
    have h2 := (contDiff_aeval (a.2.2 i)).contDiffAt (x := y)
    simpa only [div_eq_mul_inv] using h1.mul (h2.fun_inv (hy.2 i))
  · have h1 : ∀ i, ∃ P Q : MvPolynomial (Option K) ℤ,
        MvPolynomial.aeval (evalPt (Subtype.val : K → ℝ)) Q ≠ 0 ∧
        MvPolynomial.aeval (evalPt (Subtype.val : K → ℝ)) P /
          MvPolynomial.aeval (evalPt (Subtype.val : K → ℝ)) Q = z i := by
      intro i
      obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hz i)
      obtain ⟨P, rfl⟩ := mem_subring_closure_range _ ha
      obtain ⟨Q, rfl⟩ := mem_subring_closure_range _ hb
      by_cases h0 : MvPolynomial.aeval (evalPt (Subtype.val : K → ℝ)) Q = 0
      · refine ⟨0, 1, by simp, ?_⟩
        rw [← hab, h0]; simp
      · exact ⟨P, Q, h0, hab⟩
    choose P Q hQ hPQ using h1
    let V : Finset K := Finset.univ.biUnion fun i =>
      ((P i).vars ∪ (Q i).vars).eraseNone
    let e : Fin V.card → K := fun c => (V.equivFin.symm c : K)
    have he : Function.Injective e := Subtype.val_injective.comp V.equivFin.symm.injective
    have hran : ∀ i, ∀ o ∈ (P i).vars ∪ (Q i).vars, o ∈ range (Option.map e) := by
      intro i o ho
      cases o with
      | none => exact ⟨none, rfl⟩
      | some x =>
        have hx : x ∈ V := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simpa using ho⟩
        exact ⟨some (V.equivFin ⟨x, hx⟩), by simp [e]⟩
    have hP : ∀ i, ∃ P', MvPolynomial.rename (Option.map e) P' = P i := fun i =>
      MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Option.map_injective he)
        fun o ho => hran i o (Finset.mem_union_left _ ho)
    have hQ' : ∀ i, ∃ Q', MvPolynomial.rename (Option.map e) Q' = Q i := fun i =>
      MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Option.map_injective he)
        fun o ho => hran i o (Finset.mem_union_right _ ho)
    choose P' hP' using hP
    choose Q' hQ' using hQ'
    have hev : evalPt (Subtype.val : K → ℝ) ∘ Option.map e = evalPt fun c => (e c : ℝ) := by
      funext o; cases o <;> rfl
    have hren : ∀ R : MvPolynomial (Option (Fin V.card)) ℤ,
        MvPolynomial.aeval (evalPt (Subtype.val : K → ℝ))
        (MvPolynomial.rename (Option.map e) R) =
          MvPolynomial.aeval (evalPt fun c => (e c : ℝ)) R := fun R => by
      rw [MvPolynomial.aeval_rename, hev]
    refine mem_iUnion.2 ⟨⟨V.card, P', Q'⟩, fun c => (e c : ℝ), ⟨fun c => (e c).2, fun i => ?_⟩, ?_⟩
    · rw [← hren, hQ']; exact hQ i
    · funext i
      simp only
      rw [← hren, ← hren, hP', hQ', hPQ]

/-! ### Points of the circle -/

/-- The point of the unit circle with parameter `x`. -/
noncomputable def circlePt (x : ℝ) : Circle := Circle.exp (angle x)

/-- The point `i` of the unit circle. -/
noncomputable def circleI : Circle := Circle.exp (Real.pi / 2)

lemma coe_circlePt (x : ℝ) : (circlePt x : ℂ) = Complex.exp (angle x * Complex.I) :=
  Circle.coe_exp _

lemma coe_circleI : (circleI : ℂ) = Complex.I := by
  rw [circleI, Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I

@[fun_prop]
lemma continuous_angle : Continuous angle := by
  unfold angle; fun_prop

@[fun_prop]
lemma continuous_circlePt : Continuous circlePt := by
  unfold circlePt; fun_prop

lemma angle_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 / 4 ≤ angle x ∧ angle x ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := hx
  unfold angle
  constructor <;> linarith

lemma abs_sub_le_two_mul_abs_sin {a : ℝ} (ha : |a| ≤ 1) : |a| ≤ 2 * |2 * Real.sin (a / 2)| := by
  have h1 : |a / 2| = |a| / 2 := by rw [abs_div]; simp
  have h2 := Real.mul_abs_le_abs_sin (x := a / 2) (by rw [h1]; linarith [Real.pi_gt_three])
  have h3 : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
  have h4 : 1 / 2 * |a / 2| ≤ 2 / Real.pi * |a / 2| := by gcongr
  rw [abs_mul, abs_two]
  rw [h1] at h2 h4
  linarith

/-- The squared distance of two sums `e^{is} + i e^{it}`, in terms of half-angle sines. -/
lemma normSq_sum_sub (s t s' t' : ℝ) :
    Complex.normSq ((Complex.exp (s * Complex.I) + Complex.I * Complex.exp (t * Complex.I)) -
      (Complex.exp (s' * Complex.I) + Complex.I * Complex.exp (t' * Complex.I))) =
    (2 * Real.sin ((s - s') / 2)) ^ 2 + (2 * Real.sin ((t - t') / 2)) ^ 2 +
      2 * (2 * Real.sin ((s - s') / 2)) * (2 * Real.sin ((t - t') / 2)) *
        Real.sin ((s + s') / 2 - (t + t') / 2) := by
  have h1 := Real.cos_sub_cos s s'
  have h2 := Real.sin_sub_sin s s'
  have h3 := Real.cos_sub_cos t t'
  have h4 := Real.sin_sub_sin t t'
  rw [Real.sin_sub]
  have c1 := Real.sin_sq_add_cos_sq ((s + s') / 2)
  have c2 := Real.sin_sq_add_cos_sq ((t + t') / 2)
  rw [Complex.normSq_apply]
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have e1 : Real.cos s + (Real.sin s * 0 - 0 * 1) +
      (0 * (Real.cos t + (Real.sin t * 0 - 0 * 1)) - 1 * (0 + (Real.sin t * 1 + 0 * 0))) -
      (Real.cos s' + (Real.sin s' * 0 - 0 * 1) +
      (0 * (Real.cos t' + (Real.sin t' * 0 - 0 * 1)) - 1 * (0 + (Real.sin t' * 1 + 0 * 0)))) =
      (Real.cos s - Real.cos s') - (Real.sin t - Real.sin t') := by ring
  have e2 : 0 + (Real.sin s * 1 + 0 * 0) +
      (0 * (0 + (Real.sin t * 1 + 0 * 0)) + 1 * (Real.cos t + (Real.sin t * 0 - 0 * 1))) -
      (0 + (Real.sin s' * 1 + 0 * 0) +
      (0 * (0 + (Real.sin t' * 1 + 0 * 0)) + 1 * (Real.cos t' + (Real.sin t' * 0 - 0 * 1)))) =
      (Real.sin s - Real.sin s') + (Real.cos t - Real.cos t') := by ring
  rw [e1, e2, h1, h2, h3, h4]
  linear_combination (2 * Real.sin ((s - s') / 2)) ^ 2 * c1 +
    (2 * Real.sin ((t - t') / 2)) ^ 2 * c2

/-- The chord of two nearby angles. -/
lemma abs_sub_le_chord {s s' : ℝ} (h : |s - s'| ≤ 1) :
    |s - s'| ≤ 2 * ‖Complex.exp (s * Complex.I) - Complex.exp (s' * Complex.I)‖ := by
  refine (abs_sub_le_two_mul_abs_sin h).trans (le_of_eq ?_)
  have := normSq_sum_sub s 0 s' 0
  rw [Complex.normSq_eq_norm_sq] at this
  simp only [add_sub_add_right_eq_sub, sub_self, zero_div, Real.sin_zero, mul_zero, zero_mul,
    add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  congr 1
  rw [← abs_norm]
  exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 this).symm

lemma abs_param_le {x x' : ℝ} : |x - x'| = 4 * |angle x - angle x'| := by
  have : x - x' = 4 * (angle x - angle x') := by unfold angle; ring
  rw [this, abs_mul]; norm_num

lemma abs_angle_sub_le {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    |angle x - angle x'| ≤ 1 := by
  have := angle_mem hx
  have := angle_mem hx'
  rw [abs_le]; constructor <;> linarith

lemma dist_le_dist_circlePt {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    |x - x'| ≤ 8 * ‖(circlePt x : ℂ) - circlePt x'‖ := by
  have := abs_sub_le_chord (abs_angle_sub_le hx hx')
  rw [coe_circlePt, coe_circlePt, abs_param_le]
  linarith

/-! ### The two plane maps -/

/-- The map `(x, y) ↦ e^{i s} + i e^{i t}` for the ordinary ring. -/
noncomputable def ringMap (y : Fin 2 → ℝ) : ℂ := circlePt (y 0) + Complex.I * circlePt (y 1)

lemma continuous_ringMap : Continuous ringMap := by
  unfold ringMap
  fun_prop

lemma dist_le_ringMap {a b : Fin 2 → ℝ} (ha : ∀ c, a c ∈ Icc (0 : ℝ) 1)
    (hb : ∀ c, b c ∈ Icc (0 : ℝ) 1) : dist a b ≤ 16 * dist (ringMap a) (ringMap b) := by
  have h := normSq_sum_sub (angle (a 0)) (angle (a 1)) (angle (b 0)) (angle (b 1))
  rw [← coe_circlePt, ← coe_circlePt, ← coe_circlePt, ← coe_circlePt, Complex.normSq_eq_norm_sq,
    ← Complex.dist_eq] at h
  change dist (ringMap a) (ringMap b) ^ 2 = _ at h
  have h0 := abs_sub_le_two_mul_abs_sin (abs_angle_sub_le (ha 0) (hb 0))
  have h1 := abs_sub_le_two_mul_abs_sin (abs_angle_sub_le (ha 1) (hb 1))
  set A := 2 * Real.sin ((angle (a 0) - angle (b 0)) / 2)
  set B := 2 * Real.sin ((angle (a 1) - angle (b 1)) / 2)
  set S := Real.sin ((angle (a 0) + angle (b 0)) / 2 - (angle (a 1) + angle (b 1)) / 2) with hS
  set D := dist (ringMap a) (ringMap b)
  have hD : 0 ≤ D := dist_nonneg
  have hSle : |S| ≤ 1 / 2 := by
    refine Real.abs_sin_le_abs.trans ?_
    have := angle_mem (ha 0)
    have := angle_mem (hb 0)
    have := angle_mem (ha 1)
    have := angle_mem (hb 1)
    rw [abs_le]; constructor <;> linarith
  have hAB : (A ^ 2 + B ^ 2) / 2 ≤ D ^ 2 := by
    have h2 : |2 * A * B * S| ≤ (A ^ 2 + B ^ 2) * (1 / 2) := by
      rw [abs_mul]
      refine mul_le_mul ?_ hSle (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A - B), sq_nonneg (A + B)]
    have := neg_abs_le (2 * A * B * S)
    linarith
  have hA : |A| ≤ 2 * D := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg B]) (by positivity)
  have hB : |B| ≤ 2 * D := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg A]) (by positivity)
  refine (dist_pi_le_iff (by positivity)).2 fun c => ?_
  rw [Real.dist_eq, abs_param_le]
  fin_cases c
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

/-- The intersection of the line from `0` in direction `e^{is}` with the line from `1` in direction
`i e^{it}`. -/
noncomputable def origamiMap (y : Fin 2 → ℝ) : ℂ :=
  ((Real.cos (angle (y 1)) / Real.cos (angle (y 0) - angle (y 1)) : ℝ) : ℂ) * circlePt (y 0)

lemma cos_angle_sub_pos {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (angle x - angle y) := by
  have := abs_le.1 (abs_angle_sub_le hx hy)
  have := Real.pi_gt_three
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma continuousOn_origamiMap : ContinuousOn origamiMap {y | ∀ c, y c ∈ Icc (0 : ℝ) 1} := by
  unfold origamiMap
  refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) (by fun_prop)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
  exact (cos_angle_sub_pos (hy 0) (hy 1)).ne'

lemma origamiMap_eq {y : Fin 2 → ℝ} (hy : ∀ c, y c ∈ Icc (0 : ℝ) 1) :
    origamiMap y = 1 +
      ((Real.sin (angle (y 0)) / Real.cos (angle (y 0) - angle (y 1)) : ℝ) : ℂ) *
        (Complex.I * circlePt (y 1)) := by
  have h := cos_angle_sub_pos (hy 0) (hy 1)
  rw [origamiMap, coe_circlePt, coe_circlePt]
  set s := angle (y 0)
  set t := angle (y 1)
  have hc := Real.cos_sub s t
  have k1 : Real.cos t / Real.cos (s - t) * Real.cos s =
      1 - Real.sin s / Real.cos (s - t) * Real.sin t := by
    field_simp; linarith
  have k2 : Real.cos t / Real.cos (s - t) * Real.sin s =
      Real.sin s / Real.cos (s - t) * Real.cos t := by ring
  generalize Real.cos t / Real.cos (s - t) = α at k1 k2 ⊢
  generalize Real.sin s / Real.cos (s - t) = β at k1 k2 ⊢
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linarith
  · simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linarith

/-- Normalization of vectors bounded below is Lipschitz. -/
lemma norm_sub_le_of_scaled {ρ ρ' : ℝ} {v v' : ℂ} (hρ : 1 / 8 ≤ ρ) (hρ' : 1 / 8 ≤ ρ')
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) : ‖v - v'‖ ≤ 16 * ‖(ρ : ℂ) * v - ρ' * v'‖ := by
  have n1 : ‖(ρ : ℂ) * v‖ = ρ := by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖(ρ' : ℂ) * v'‖ = ρ' := by
    rw [norm_mul, hv', mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : |ρ - ρ'| ≤ ‖(ρ : ℂ) * v - ρ' * v'‖ := by
    have := abs_norm_sub_norm_le ((ρ : ℂ) * v) (ρ' * v')
    rwa [n1, n2] at this
  have h2 : (ρ : ℂ) * (v - v') = ((ρ : ℂ) * v - ρ' * v') - ((ρ - ρ' : ℝ) : ℂ) * v' := by
    push_cast; ring
  have h3 : ρ * ‖v - v'‖ ≤ 2 * ‖(ρ : ℂ) * v - ρ' * v'‖ := by
    calc ρ * ‖v - v'‖ = ‖(ρ : ℂ) * (v - v')‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖(ρ : ℂ) * v - ρ' * v'‖ + ‖((ρ - ρ' : ℝ) : ℂ) * v'‖ := by rw [h2]; exact norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, hv', mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h4 : 1 / 8 * ‖v - v'‖ ≤ ρ * ‖v - v'‖ := by gcongr
  linarith

lemma dist_le_origamiMap {a b : Fin 2 → ℝ} (ha : ∀ c, a c ∈ Icc (0 : ℝ) 1)
    (hb : ∀ c, b c ∈ Icc (0 : ℝ) 1) : dist a b ≤ 128 * dist (origamiMap a) (origamiMap b) := by
  have hdiv : ∀ {x c : ℝ}, 1 / 8 ≤ x → 0 < c → c ≤ 1 → 1 / 8 ≤ x / c := fun {x c} h1 h2 h3 => by
    rw [le_div_iff₀ h2]; linarith
  have hcos : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 / 8 ≤ Real.cos (angle x) := fun {x} hx => by
    have h1 := angle_mem hx
    have h2 := Real.one_sub_sq_div_two_le_cos (x := angle x)
    nlinarith
  have hsin : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 / 8 ≤ Real.sin (angle x) := fun {x} hx => by
    have h1 := angle_mem hx
    have h2 := Real.mul_le_sin (x := angle x) (by linarith) (by linarith [Real.pi_gt_three])
    have h3 : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  have hI : ∀ x, ‖Complex.I * (circlePt x : ℂ)‖ = 1 := fun x => by simp
  have h0 := norm_sub_le_of_scaled
    (hdiv (hcos (ha 1)) (cos_angle_sub_pos (ha 0) (ha 1)) (Real.cos_le_one _))
    (hdiv (hcos (hb 1)) (cos_angle_sub_pos (hb 0) (hb 1)) (Real.cos_le_one _))
    (Circle.norm_coe (circlePt (a 0))) (Circle.norm_coe (circlePt (b 0)))
  have h1 := norm_sub_le_of_scaled
    (hdiv (hsin (ha 0)) (cos_angle_sub_pos (ha 0) (ha 1)) (Real.cos_le_one _))
    (hdiv (hsin (hb 0)) (cos_angle_sub_pos (hb 0) (hb 1)) (Real.cos_le_one _))
    (hI (a 1)) (hI (b 1))
  have e0 : dist (origamiMap a) (origamiMap b) = _ := Complex.dist_eq _ _
  have e1 := e0
  rw [origamiMap_eq ha, origamiMap_eq hb, add_sub_add_left_eq_sub, ← origamiMap_eq ha,
    ← origamiMap_eq hb] at e1
  rw [← e1, ← mul_sub, norm_mul, Complex.norm_I, one_mul] at h1
  change _ ≤ 16 * ‖origamiMap a - origamiMap b‖ at h0
  rw [← e0] at h0
  have d0 := dist_le_dist_circlePt (ha 0) (hb 0)
  have d1 := dist_le_dist_circlePt (ha 1) (hb 1)
  refine (dist_pi_le_iff (by positivity)).2 fun c => ?_
  rw [Real.dist_eq]
  fin_cases c
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

/-! ### The origami set -/

/-- The set obtained from `0` and `1` by repeatedly intersecting two nonparallel lines through
points already constructed, with directions in a set `U` of points of the unit circle. -/
inductive OrigamiPoint (U : Set Circle) : ℂ → Prop
  | zero : OrigamiPoint U 0
  | one : OrigamiPoint U 1
  | inter {z w x : ℂ} {u v : Circle} (hz : OrigamiPoint U z) (hw : OrigamiPoint U w)
      (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (huv' : (u : ℂ) ≠ -(v : ℂ))
      (hx : ∃ a : ℝ, x = z + a * (u : ℂ)) (hx' : ∃ b : ℝ, x = w + b * (v : ℂ)) :
      OrigamiPoint U x

/-- The origami set `R(U)`. -/
def origamiSet (U : Set Circle) : Set ℂ := {z | OrigamiPoint U z}

lemma conj_circle (u : Circle) : (starRingEnd ℂ) (u : ℂ) = (u : ℂ)⁻¹ := by
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- Fold constructions stay inside the field generated by the directions. -/
lemma origamiSet_subset_field (U : Set Circle) :
    origamiSet U ⊆ (Subfield.closure ((fun u : Circle => (u : ℂ)) '' U) : Set ℂ) := by
  set F := Subfield.closure ((fun u : Circle => (u : ℂ)) '' U)
  have hU : ∀ u ∈ U, (u : ℂ) ∈ F := fun u hu => Subfield.subset_closure ⟨u, hu, rfl⟩
  have key : ∀ z, OrigamiPoint U z → z ∈ F ∧ (starRingEnd ℂ) z ∈ F := by
    intro z hz
    induction hz with
    | zero => simp [F.zero_mem]
    | one => simp [F.one_mem]
    | @inter z w x u v _ _ hu hv huv huv' hx hx' hz hw =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hx'
      have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
      have hv0 : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
      have hD : (u : ℂ) * (v : ℂ)⁻¹ - (u : ℂ)⁻¹ * v ≠ 0 := by
        intro h
        field_simp at h
        have h1 : ((u : ℂ) - v) * (u + v) = 0 := by linear_combination h
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact huv (Circle.ext (sub_eq_zero.1 h2))
        · exact huv' (eq_neg_of_add_eq_zero_left h2)
      have haF : (a : ℂ) ∈ F := by
        have e1 : z + a * u = w + b * v := by rw [← ha, ← hb]
        have e2 := congrArg (starRingEnd ℂ) e1
        simp only [map_add, map_mul, Complex.conj_ofReal, conj_circle] at e2
        have e3 : (a : ℂ) = ((w - z) * (v : ℂ)⁻¹ -
            ((starRingEnd ℂ) w - (starRingEnd ℂ) z) * v) /
              ((u : ℂ) * (v : ℂ)⁻¹ - (u : ℂ)⁻¹ * v) := by
          rw [eq_div_iff hD]
          linear_combination (v : ℂ)⁻¹ * e1 - (v : ℂ) * e2
        rw [e3]
        have hu' := F.inv_mem (hU u hu)
        have hv' := F.inv_mem (hU v hv)
        exact F.div_mem (F.sub_mem (F.mul_mem (F.sub_mem hw.1 hz.1) hv')
          (F.mul_mem (F.sub_mem hw.2 hz.2) (hU v hv)))
          (F.sub_mem (F.mul_mem (hU u hu) hv') (F.mul_mem hu' (hU v hv)))
      constructor
      · rw [ha]; exact F.add_mem hz.1 (F.mul_mem haF (hU u hu))
      · rw [ha, map_add, map_mul, Complex.conj_ofReal, conj_circle]
        exact F.add_mem hz.2 (F.mul_mem haF (F.inv_mem (hU u hu)))
  exact fun z hz => (key z hz).1

/-! ### The group -/

/-- The group generated by `i` and the points with parameters in `K`. -/
noncomputable def group (K : Set ℝ) : Subgroup Circle :=
  Subgroup.closure (insert circleI (circlePt '' K))

lemma circlePt_mem {K : Set ℝ} {x : ℝ} (hx : x ∈ K) : circlePt x ∈ group K :=
  Subgroup.subset_closure (mem_insert_of_mem _ (mem_image_of_mem _ hx))

lemma circleI_mem (K : Set ℝ) : circleI ∈ group K :=
  Subgroup.subset_closure (mem_insert _ _)

lemma field_group (K : Set ℝ) :
    Subfield.closure ((fun u : Circle => (u : ℂ)) '' (group K : Set Circle)) =
      Subfield.closure (range (evalPt (Subtype.val : K → ℝ))) := by
  set F := Subfield.closure (range (evalPt (Subtype.val : K → ℝ)))
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change (u : ℂ) ∈ F
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | ⟨x, hx, rfl⟩
      · exact Subfield.subset_closure ⟨none, coe_circleI.symm⟩
      · exact Subfield.subset_closure ⟨some ⟨x, hx⟩, (coe_circlePt x).symm⟩
    | one => simp [F.one_mem]
    | mul u v _ _ hu hv => rw [Circle.coe_mul]; exact F.mul_mem hu hv
    | inv u _ hu => rw [Circle.coe_inv]; exact F.inv_mem hu
  · refine Subfield.closure_mono ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact ⟨circleI, circleI_mem K, coe_circleI⟩
    | some x => exact ⟨circlePt x, circlePt_mem x.2, coe_circlePt x⟩

open scoped Pointwise in
/-- A subgroup generated by a compact set is a countable union of compact sets. -/
lemma isSigmaCompact_closure {S : Set Circle} (hS : IsCompact S) :
    IsSigmaCompact (Subgroup.closure S : Set Circle) := by
  let T : Set Circle := S ∪ S⁻¹
  have hT : IsCompact T := hS.union hS.inv
  have hpow : ∀ n : ℕ, IsCompact (T ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul hT
  have : (Subgroup.closure S : Set Circle) = ⋃ n : ℕ, T ^ n := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid]
    ext x
    constructor
    · intro hx
      induction hx using Submonoid.closure_induction with
      | mem x hx => exact mem_iUnion.2 ⟨1, by rw [pow_one]; exact hx⟩
      | one => exact mem_iUnion.2 ⟨0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := mem_iUnion.1 hx
        obtain ⟨b, hb⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨a + b, by rw [pow_add]; exact mul_mem_mul ha hb⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      clear hx
      induction n generalizing x with
      | zero =>
        rw [pow_zero, Set.mem_one] at hn
        rw [hn]; exact Submonoid.one_mem _
      | succ n ih =>
        rw [pow_succ] at hn
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.1 hn
        exact Submonoid.mul_mem _ (ih _ ha) (Submonoid.subset_closure hb)
  rw [this]
  exact isSigmaCompact_iUnion_of_isCompact _ hpow

/-- A product of two countable unions of compact sets is a countable union of compact sets. -/
lemma isSigmaCompact_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) : IsSigmaCompact (A ×ˢ B) := by
  obtain ⟨K, hK, rfl⟩ := hA
  obtain ⟨L, hL, rfl⟩ := hB
  have : (⋃ n, K n) ×ˢ (⋃ n, L n) = ⋃ q : ℕ × ℕ, K q.1 ×ˢ L q.2 := by
    ext ⟨x, y⟩
    simp only [mem_prod, mem_iUnion, Prod.exists]
    exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, b, hb⟩⟩
  rw [this]
  exact isSigmaCompact_iUnion_of_isCompact _ fun q => (hK q.1).prod (hL q.2)

lemma isSigmaCompact_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) : IsSigmaCompact (A ∪ B) := by
  rw [union_eq_iUnion]
  exact isSigmaCompact_iUnion _ fun b => by cases b <;> assumption

/-- The part of a countable union of compact sets on which a continuous real function does not
vanish is again a countable union of compact sets. -/
lemma isSigmaCompact_inter_ne_zero {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsSigmaCompact A) {D : X → ℝ} (hD : Continuous D) :
    IsSigmaCompact (A ∩ {x | D x ≠ 0}) := by
  have : A ∩ {x | D x ≠ 0} = ⋃ n : ℕ, A ∩ {x | 1 / ((n : ℝ) + 1) ≤ |D x|} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_and_left]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨n, hn⟩ h => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h)
      exact ⟨n, hn.le⟩
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [h, abs_zero] at hn
      linarith
  rw [this]
  refine isSigmaCompact_iUnion _ fun n => ?_
  obtain ⟨K, hK, rfl⟩ := hA
  rw [iUnion_inter]
  exact isSigmaCompact_iUnion_of_isCompact _ fun m =>
    (hK m).inter_right (isClosed_le continuous_const hD.abs)

/-- The subring generated by a countable union of compact sets is a countable union of compact
sets. -/
lemma isSigmaCompact_subring_closure {S : Set ℂ} (hS : IsSigmaCompact S) :
    IsSigmaCompact (Subring.closure S : Set ℂ) := by
  let T : ℕ → Set ℂ := fun n => Nat.rec (S ∪ {0, 1}) (fun _ A => A ∪ ((fun z => -z) '' A ∪
    ((fun q : ℂ × ℂ => q.1 + q.2) '' (A ×ˢ A) ∪ (fun q : ℂ × ℂ => q.1 * q.2) '' (A ×ˢ A)))) n
  have hT : ∀ n, T (n + 1) = T n ∪ ((fun z => -z) '' T n ∪
    ((fun q : ℂ × ℂ => q.1 + q.2) '' (T n ×ˢ T n) ∪
      (fun q : ℂ × ℂ => q.1 * q.2) '' (T n ×ˢ T n))) := fun _ => rfl
  have hc : ∀ n, IsSigmaCompact (T n) := by
    intro n
    induction n with
    | zero => exact isSigmaCompact_union hS (Set.toFinite {0, 1}).isCompact.isSigmaCompact
    | succ n ih =>
      rw [hT]
      exact isSigmaCompact_union ih (isSigmaCompact_union (ih.image continuous_neg)
        (isSigmaCompact_union ((isSigmaCompact_prod ih ih).image (by fun_prop))
          ((isSigmaCompact_prod ih ih).image (by fun_prop))))
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hT]; exact subset_union_left
  have : (Subring.closure S : Set ℂ) = ⋃ n, T n := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      induction hx using Subring.closure_induction with
      | mem x hx => exact ⟨0, Or.inl hx⟩
      | zero => exact ⟨0, Or.inr (by simp)⟩
      | one => exact ⟨0, Or.inr (by simp)⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨max a b + 1, Or.inr (Or.inr (Or.inl ⟨(x, y),
          ⟨hmono (le_max_left a b) ha, hmono (le_max_right a b) hb⟩, rfl⟩))⟩
      | neg x _ hx =>
        obtain ⟨a, ha⟩ := hx
        exact ⟨a + 1, Or.inr (Or.inl ⟨x, ha, rfl⟩)⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨max a b + 1, Or.inr (Or.inr (Or.inr ⟨(x, y),
          ⟨hmono (le_max_left a b) ha, hmono (le_max_right a b) hb⟩, rfl⟩))⟩
    · rintro ⟨n, hn⟩
      change x ∈ Subring.closure S
      induction n generalizing x with
      | zero =>
        rcases hn with hn | rfl | rfl
        · exact Subring.subset_closure hn
        · exact Subring.zero_mem _
        · exact Subring.one_mem _
      | succ n ih =>
        rw [hT] at hn
        rcases hn with hn | ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact ih x hn
        · exact Subring.neg_mem _ (ih _ hy)
        · exact Subring.add_mem _ (ih _ hq.1) (ih _ hq.2)
        · exact Subring.mul_mem _ (ih _ hq.1) (ih _ hq.2)
  rw [this]
  exact isSigmaCompact_iUnion _ hc

/-- The imaginary part of `u * conj v`, which vanishes exactly for parallel directions. -/
noncomputable def foldDet (q : (Circle × Circle) × (ℂ × ℂ)) : ℝ :=
  ((q.1.1 : ℂ) * (starRingEnd ℂ) (q.1.2 : ℂ)).im

/-- The intersection of the line through `z` in direction `u` with the line through `w` in
direction `v`, for `q = ((u, v), (z, w))`. -/
noncomputable def foldPt (q : (Circle × Circle) × (ℂ × ℂ)) : ℂ :=
  q.2.1 + ((-((q.2.1 - q.2.2) * (starRingEnd ℂ) (q.1.2 : ℂ)).im / foldDet q : ℝ) : ℂ) * q.1.1

lemma continuous_foldDet : Continuous foldDet := by
  unfold foldDet
  fun_prop

lemma foldDet_ne_zero_iff {u v : Circle} {z w : ℂ} :
    foldDet ((u, v), (z, w)) ≠ 0 ↔ u ≠ v ∧ (u : ℂ) ≠ -(v : ℂ) := by
  have hv : (v : ℂ) * (starRingEnd ℂ) (v : ℂ) = 1 := by
    rw [conj_circle]; exact mul_inv_cancel₀ (Circle.coe_ne_zero v)
  constructor
  · intro h
    constructor
    · rintro rfl
      exact h (by simp [foldDet, hv])
    · intro huv
      refine h ?_
      simp only [foldDet]
      rw [huv, neg_mul, hv]
      simp
  · rintro ⟨h1, h2⟩ h
    simp only [foldDet] at h
    set c : ℂ := (u : ℂ) * (starRingEnd ℂ) (v : ℂ) with hc
    have hcu : (u : ℂ) = c * v := by
      rw [hc]; linear_combination -(u : ℂ) * hv
    have hcc : (starRingEnd ℂ) c = c := Complex.conj_eq_iff_im.2 h
    have hu : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by
      rw [conj_circle]; exact mul_inv_cancel₀ (Circle.coe_ne_zero u)
    have hc2 : c * c = 1 := by
      rw [hcu, map_mul, hcc] at hu
      linear_combination hu - c * c * hv
    rcases mul_self_eq_one_iff.1 hc2 with h3 | h3
    · exact h1 (Circle.ext (by rw [hcu, h3, one_mul]))
    · exact h2 (by rw [hcu, h3, neg_one_mul])

/-- When the directions are not parallel, `foldPt` is the only common point of the two lines. -/
lemma eq_foldPt_iff {u v : Circle} {z w x : ℂ} (h : foldDet ((u, v), (z, w)) ≠ 0) :
    ((∃ a : ℝ, x = z + a * (u : ℂ)) ∧ ∃ b : ℝ, x = w + b * (v : ℂ)) ↔
      x = foldPt ((u, v), (z, w)) := by
  have hv : (v : ℂ) * (starRingEnd ℂ) (v : ℂ) = 1 := by
    rw [conj_circle]; exact mul_inv_cancel₀ (Circle.coe_ne_zero v)
  have him : ∀ a : ℝ, ((z + a * u - w) * (starRingEnd ℂ) (v : ℂ)).im =
      ((z - w) * (starRingEnd ℂ) (v : ℂ)).im + a * foldDet ((u, v), (z, w)) := by
    intro a
    have : (z + a * u - w) * (starRingEnd ℂ) (v : ℂ) =
        (z - w) * (starRingEnd ℂ) (v : ℂ) + a * (u * (starRingEnd ℂ) (v : ℂ)) := by ring
    rw [this, Complex.add_im, Complex.im_ofReal_mul]
    rfl
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    have h1 := him a
    rw [← ha, hb, show (w + b * v - w) * (starRingEnd ℂ) (v : ℂ) = (b : ℂ) by
      linear_combination (b : ℂ) * hv, Complex.ofReal_im] at h1
    have h2 : a = -((z - w) * (starRingEnd ℂ) (v : ℂ)).im / foldDet ((u, v), (z, w)) := by
      rw [eq_div_iff h]; linarith
    rw [ha, foldPt, ← h2]
  · intro hx
    refine ⟨⟨_, hx⟩, ((x - w) * (starRingEnd ℂ) (v : ℂ)).re, ?_⟩
    have h1 := him (-((z - w) * (starRingEnd ℂ) (v : ℂ)).im / foldDet ((u, v), (z, w)))
    rw [div_mul_cancel₀ _ h, add_neg_cancel] at h1
    have h2 : ((x - w) * (starRingEnd ℂ) (v : ℂ)).im = 0 := by rw [hx]; exact h1
    have h3 : (((x - w) * (starRingEnd ℂ) (v : ℂ)).re : ℂ) = (x - w) * (starRingEnd ℂ) (v : ℂ) :=
      Complex.ext (by simp) (by simp [h2])
    rw [h3]
    linear_combination -(x - w) * hv

/-- The origami set of a countable union of compact sets of directions is a countable union of
compact sets. -/
lemma isSigmaCompact_origamiSet {U : Set Circle} (hU : IsSigmaCompact U) :
    IsSigmaCompact (origamiSet U) := by
  let T : ℕ → Set ℂ := fun n => Nat.rec {0, 1}
    (fun _ A => A ∪ foldPt '' (((U ×ˢ U) ×ˢ (A ×ˢ A)) ∩ {q | foldDet q ≠ 0})) n
  have hT : ∀ n, T (n + 1) =
    T n ∪ foldPt '' (((U ×ˢ U) ×ˢ (T n ×ˢ T n)) ∩ {q | foldDet q ≠ 0}) := fun _ => rfl
  have hf : ContinuousOn foldPt {q | foldDet q ≠ 0} := by
    have h1 : ContinuousOn (fun q : (Circle × Circle) × (ℂ × ℂ) =>
        -((q.2.1 - q.2.2) * (starRingEnd ℂ) (q.1.2 : ℂ)).im / foldDet q) {q | foldDet q ≠ 0} :=
      ContinuousOn.div (by fun_prop) continuous_foldDet.continuousOn fun _ hq => hq
    unfold foldPt
    fun_prop
  have hc : ∀ n, IsSigmaCompact (T n) := by
    intro n
    induction n with
    | zero => exact (Set.toFinite {0, 1}).isCompact.isSigmaCompact
    | succ n ih =>
      rw [hT]
      exact isSigmaCompact_union ih ((isSigmaCompact_inter_ne_zero (isSigmaCompact_prod
        (isSigmaCompact_prod hU hU) (isSigmaCompact_prod ih ih))
          continuous_foldDet).image_of_continuousOn (hf.mono inter_subset_right))
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hT]; exact subset_union_left
  have : origamiSet U = ⋃ n, T n := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      change OrigamiPoint U x at hx
      induction hx with
      | zero => exact ⟨0, Or.inl rfl⟩
      | one => exact ⟨0, Or.inr rfl⟩
      | @inter z w x u v _ _ hu hv huv huv' hx hx' hz hw =>
        obtain ⟨a, ha⟩ := hz
        obtain ⟨b, hb⟩ := hw
        have hD : foldDet ((u, v), (z, w)) ≠ 0 := foldDet_ne_zero_iff.2 ⟨huv, huv'⟩
        exact ⟨max a b + 1, Or.inr ⟨((u, v), (z, w)), ⟨⟨⟨hu, hv⟩,
          hmono (le_max_left a b) ha, hmono (le_max_right a b) hb⟩, hD⟩,
          ((eq_foldPt_iff hD).1 ⟨hx, hx'⟩).symm⟩⟩
    · rintro ⟨n, hn⟩
      change OrigamiPoint U x
      induction n generalizing x with
      | zero =>
        rcases hn with rfl | rfl
        · exact .zero
        · exact .one
      | succ n ih =>
        rw [hT] at hn
        rcases hn with hn | ⟨⟨⟨u, v⟩, z, w⟩, ⟨⟨⟨hu, hv⟩, hz, hw⟩, hD⟩, rfl⟩
        · exact ih x hn
        · obtain ⟨hl, hl'⟩ := (eq_foldPt_iff hD).2 rfl
          obtain ⟨huv, huv'⟩ := foldDet_ne_zero_iff.1 hD
          exact .inter (ih z hz) (ih w hw) hu hv huv huv' hl hl'
  rw [this]
  exact isSigmaCompact_iUnion _ hc

lemma ringMap_mem {K : Set ℝ} {y : Fin 2 → ℝ} (hy : ∀ c, y c ∈ K) :
    ringMap y ∈ Subring.closure ((fun u : Circle => (u : ℂ)) '' (group K : Set Circle)) := by
  have h : ∀ u ∈ group K, (u : ℂ) ∈
      Subring.closure ((fun u : Circle => (u : ℂ)) '' (group K : Set Circle)) := fun u hu =>
    Subring.subset_closure ⟨u, hu, rfl⟩
  have h1 := h _ (circleI_mem K)
  rw [coe_circleI] at h1
  exact add_mem (h _ (circlePt_mem (hy 0))) (mul_mem h1 (h _ (circlePt_mem (hy 1))))

lemma origamiMap_mem {K : Set ℝ} (hK : K ⊆ Icc 0 1) {y : Fin 2 → ℝ} (hy : ∀ c, y c ∈ K) :
    origamiMap y ∈ origamiSet (group K : Set Circle) := by
  have hy' : ∀ c, y c ∈ Icc (0 : ℝ) 1 := fun c => hK (hy c)
  have e : ((circleI * circlePt (y 1) : Circle) : ℂ) = Complex.I * circlePt (y 1) := by
    rw [Circle.coe_mul, coe_circleI]
  have hs := angle_mem (hy' 0)
  have ht := angle_mem (hy' 1)
  have hpi := Real.pi_gt_three
  have r1 : 0 < ((circlePt (y 0) : Circle) : ℂ).re := by
    rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have r2 : 0 < ((circlePt (y 0) : Circle) : ℂ).im := by
    rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have r3 : ((circleI * circlePt (y 1) : Circle) : ℂ).re < 0 := by
    rw [e, Complex.I_mul_re, coe_circlePt, Complex.exp_ofReal_mul_I_im]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have r4 : 0 < ((circleI * circlePt (y 1) : Circle) : ℂ).im := by
    rw [e, Complex.I_mul_im, coe_circlePt, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine OrigamiPoint.inter (u := circlePt (y 0)) (v := circleI * circlePt (y 1))
    OrigamiPoint.zero OrigamiPoint.one (circlePt_mem (hy 0))
    (mul_mem (circleI_mem K) (circlePt_mem (hy 1))) ?_ ?_ 
      ⟨Real.cos (angle (y 1)) / Real.cos (angle (y 0) - angle (y 1)), by rw [zero_add]; rfl⟩
      ⟨Real.sin (angle (y 0)) / Real.cos (angle (y 0) - angle (y 1)), ?_⟩
  · intro h
    rw [h] at r1
    exact lt_asymm r1 r3
  · intro h
    rw [h, Complex.neg_im] at r2
    linarith
  · exact (origamiMap_eq hy').trans (by rw [e])

/-! ### Upper bounds for the dimension -/

lemma lipschitz_exp : LipschitzWith 1 fun x : ℝ => Circle.exp x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  change dist (Circle.exp x : ℂ) (Circle.exp y : ℂ) ≤ _
  rw [Complex.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq, Circle.coe_exp,
    Circle.coe_exp]
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h

lemma exists_circle_cube : ∃ (L : ℝ≥0) (f : (Fin 1 → ℝ) → Circle), LipschitzWith L f ∧
    ∀ z, z ∈ f '' {y | ∀ c, y c ∈ Icc (0 : ℝ) 1} := by
  have h1 : LipschitzWith 1 fun y : Fin 1 → ℝ => y 0 := LipschitzWith.eval 0
  have h2 : LipschitzWith 7 fun x : ℝ => 2 * Real.pi * x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    gcongr
    rw [abs_of_pos Real.two_pi_pos]
    have := Real.pi_lt_d2
    norm_num
    linarith
  refine ⟨_, _, (lipschitz_exp.comp h2).comp h1, fun z => ?_⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ioc 0 (0 + 2 * Real.pi), Circle.exp x = z := by
    obtain ⟨w, rfl⟩ := Circle.exp_surjective z
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos w 0
    refine ⟨_, hn, ?_⟩
    simp
  refine ⟨fun _ => x / (2 * Real.pi), fun _ => ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg hx.1.le Real.two_pi_pos.le
  · rw [div_le_one Real.two_pi_pos]; simpa using hx.2
  · simp only [Function.comp_apply]
    congr 1
    field_simp

lemma lowerBoxDim_circle_le (A : Set Circle) : lowerBoxDim A ≤ 1 := by
  obtain ⟨L, f, hf, hs⟩ := exists_circle_cube
  simpa using lowerBoxDim_le_of_subset_image hf (A := A) fun z _ => hs z

lemma lipschitz_circle_coe : LipschitzWith 1 fun u : Circle => (u : ℂ) :=
  isometry_subtype_coe.lipschitzWith

lemma lowerBoxDim_circle_image_le {A : Set ℂ} (hA : A ⊆ range fun u : Circle => (u : ℂ)) :
    lowerBoxDim A ≤ 1 := by
  obtain ⟨L, f, hf, hs⟩ := exists_circle_cube
  have h := lowerBoxDim_le_of_subset_image (A := A) (lipschitz_circle_coe.comp hf) fun z hz => ?_
  · simpa using h
  · obtain ⟨u, rfl⟩ := hA hz
    obtain ⟨y, hy, rfl⟩ := hs u
    exact ⟨y, hy, rfl⟩

lemma lowerBoxDim_complex_le {A : Set ℂ} (hA : Bornology.IsBounded A) : lowerBoxDim A ≤ 2 := by
  obtain ⟨R, hR0, hR⟩ := hA.exists_pos_norm_le
  let f : (Fin 2 → ℝ) → ℂ := fun y =>
    ((R * (2 * y 0 - 1) : ℝ) : ℂ) + ((R * (2 * y 1 - 1) : ℝ) : ℂ) * Complex.I
  have hf : LipschitzWith (4 * R.toNNReal) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h0 := dist_le_pi_dist x y 0
    have h1 := dist_le_pi_dist x y 1
    rw [Real.dist_eq] at h0 h1
    have e : f x - f y = ((2 * R * (x 0 - y 0) : ℝ) : ℂ) +
        ((2 * R * (x 1 - y 1) : ℝ) : ℂ) * Complex.I := by
      simp only [f]; push_cast; ring
    rw [Complex.dist_eq, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul (2 * R), abs_mul (2 * R), abs_of_pos (by positivity : 0 < 2 * R)]
    push_cast
    rw [Real.coe_toNNReal _ hR0.le]
    nlinarith
  have h := lowerBoxDim_le_of_subset_image (A := A) hf fun z hz => ?_
  · simpa using h
  · have h1 := (Complex.abs_re_le_norm z).trans (hR z hz)
    have h2 := (Complex.abs_im_le_norm z).trans (hR z hz)
    rw [abs_le] at h1 h2
    refine ⟨![(z.re / R + 1) / 2, (z.im / R + 1) / 2], fun c => ?_, ?_⟩
    · have a1 : -1 ≤ z.re / R := by rw [le_div_iff₀ hR0]; linarith
      have a2 : z.re / R ≤ 1 := by rw [div_le_iff₀ hR0]; linarith
      have a3 : -1 ≤ z.im / R := by rw [le_div_iff₀ hR0]; linarith
      have a4 : z.im / R ≤ 1 := by rw [div_le_iff₀ hR0]; linarith
      fin_cases c
      · constructor <;> simp <;> linarith
      · constructor <;> simp <;> linarith
    · have b1 : R * (2 * ((z.re / R + 1) / 2) - 1) = z.re := by field_simp; ring
      have b2 : R * (2 * ((z.im / R + 1) / 2) - 1) = z.im := by field_simp; ring
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, b1, b2]
      exact Complex.re_add_im z

/-! ### Main theorems -/

/-- The subfield `ℚ(G)` of the complex numbers generated by a subgroup of the unit circle. -/
noncomputable def generatedField (G : Subgroup Circle) : Subfield ℂ :=
  Subfield.closure ((fun u : Circle => (u : ℂ)) '' (G : Set Circle))

/-- The subring `ℤ[G]` of the complex numbers generated by a subgroup of the unit circle. -/
noncomputable def generatedRing (G : Subgroup Circle) : Subring ℂ :=
  Subring.closure ((fun u : Circle => (u : ℂ)) '' (G : Set Circle))

/-- The normalized covering numbers `ω(r) r ^ d N(A, r)` tend to infinity as `r` decreases to
zero. -/
def LargeCovering {X : Type*} [PseudoEMetricSpace X] (ω : ℝ → ℝ) (d : ℕ) (A : Set X) : Prop :=
  Tendsto (fun r : ℝ => ENNReal.ofReal (ω r * r ^ d) *
    (externalCoveringNumber r.toNNReal A : ℝ≥0∞)) (𝓝[>] 0) (𝓝 ⊤)

lemma LargeCovering.mono {X : Type*} [PseudoEMetricSpace X] {ω ω' : ℝ → ℝ} {d : ℕ} {A B : Set X}
    (h : LargeCovering ω d A) (hω : ∀ r, ω r ≤ ω' r) (hAB : A ⊆ B) : LargeCovering ω' d B := by
  refine tendsto_nhds_top_mono h ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have := externalCoveringNumber_mono_set (ε := r.toNNReal) hAB
  have := hω r
  gcongr

lemma generatedRing_subset (G : Subgroup Circle) :
    (generatedRing G : Set ℂ) ⊆ (generatedField G : Set ℂ) :=
  Subfield.subring_closure_le _

/-- **Main theorem.** Fix countably many Hausdorff gauges `h j` and any function `ω` tending to
infinity at `0+`. There is a subgroup `G` of the unit circle, a countable union of compact sets,
such that

* every finite Cartesian power of the field `ℚ(G)` has Hausdorff dimension zero and zero Hausdorff
  measure for each gauge `h j`;
* every countable cover of `G` by arbitrary sets, in the circle or in the plane, has a member whose
  intersection with `G` has lower box dimension one, with `ω(r) r N(r) → ∞`;
* every countable cover of the ring `ℤ[G]`, or of the origami set `R(G)`, by arbitrary sets has a
  member containing a bounded piece of the ring of lower box dimension two, with
  `ω(r) r² N(r) → ∞`. -/
theorem exists_circle_subgroup (h : ℕ → ℝ≥0∞ → ℝ≥0∞) (hmono : ∀ j, Monotone (h j))
    (hlim : ∀ j, Tendsto (h j) (𝓝 0) (𝓝 0)) (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) atTop) :
    ∃ G : Subgroup Circle, IsSigmaCompact (G : Set Circle) ∧
      (∀ n : ℕ, dimH {z : EuclideanSpace ℂ (Fin n) | ∀ i, z i ∈ generatedField G} = 0 ∧
        ∀ j, Measure.mkMetric (h j)
          {z : EuclideanSpace ℂ (Fin n) | ∀ i, z i ∈ generatedField G} = 0) ∧
      (∀ (ι : Type) [Countable ι] (E : ι → Set Circle), (G : Set Circle) ⊆ ⋃ i, E i →
        ∃ i, lowerBoxDim (E i ∩ G) = 1 ∧ LargeCovering ω 1 (E i ∩ G)) ∧
      (∀ (ι : Type) [Countable ι] (E : ι → Set ℂ),
        (fun u : Circle => (u : ℂ)) '' (G : Set Circle) ⊆ ⋃ i, E i →
        ∃ i, lowerBoxDim (E i ∩ (fun u : Circle => (u : ℂ)) '' (G : Set Circle)) = 1 ∧
          LargeCovering ω 1 (E i ∩ (fun u : Circle => (u : ℂ)) '' (G : Set Circle))) ∧
      (∀ (ι : Type) [Countable ι] (E : ι → Set ℂ), (generatedRing G : Set ℂ) ⊆ ⋃ i, E i →
        ∃ i, ∃ B ⊆ E i ∩ generatedRing G, Bornology.IsBounded B ∧ lowerBoxDim B = 2 ∧
          LargeCovering ω 2 B) ∧
      (∀ (ι : Type) [Countable ι] (E : ι → Set ℂ), origamiSet (G : Set Circle) ⊆ ⋃ i, E i →
        ∃ i, ∃ B ⊆ E i ∩ origamiSet (G : Set Circle), Bornology.IsBounded B ∧
          lowerBoxDim B = 2 ∧ LargeCovering ω 2 B) := by
  -- the enlarged countable list of gauges
  let H : ℕ ⊕ ℕ → ℝ≥0∞ → ℝ≥0∞ := Sum.elim h fun k r => r ^ (1 / ((k : ℝ) + 1))
  have hHmono : ∀ j, Monotone (H j) := by
    rintro (j | k)
    · exact hmono j
    · exact fun a b hab => ENNReal.rpow_le_rpow hab (by positivity)
  have hHlim : ∀ j, Tendsto (H j) (𝓝 0) (𝓝 0) := by
    rintro (j | k)
    · exact hlim j
    · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have := (ENNReal.continuous_rpow_const (y := 1 / ((k : ℝ) + 1))).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos hk] at this
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℕ ⊕ ℕ) × ℕ)
  let g : ℕ → ℝ≥0∞ → ℝ≥0∞ := fun l r => H (e l).1 ((e l).2 * r)
  have hg0 : ∀ l, Monotone (g l) := fun l a b hab => hHmono _ (by gcongr)
  have hg1 : ∀ l, Tendsto (g l) (𝓝 0) (𝓝 0) := fun l => by
    refine (hHlim _).comp ?_
    simpa using ENNReal.Tendsto.const_mul (tendsto_id (α := ℝ≥0∞) (x := 𝓝 0))
      (Or.inr (ENNReal.natCast_ne_top (e l).2))
  -- a slower function, also below `log (1 / r)`
  let ω' : ℝ → ℝ := fun r => min (ω r) (Real.log (1 / r))
  have hω' : Tendsto ω' (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hω.eventually_ge_atTop b, tendsto_log_inv.eventually_ge_atTop b] with r h1 h2
    exact le_min h1 h2
  obtain ⟨K, hKc, hK01, hKnull, hcov⟩ := exists_parameter_set g hg0 hg1 ω' hω'
  have hnull : ∀ m, GaugeNull H {y : Fin m → ℝ | ∀ c, y c ∈ K} := by
    intro m j C
    obtain ⟨l, hl⟩ := he (j, C)
    have := hKnull m l
    simpa only [g, hl] using this
  have hfield : ∀ n : ℕ, GaugeNull H
      {z : EuclideanSpace ℂ (Fin n) | ∀ i, z i ∈ generatedField (group K)} := by
    intro n
    have h1 := (gaugeNull_field hHmono hnull n).image_lipschitzOn hHmono
      (PiLp.lipschitzWith_toLp 2 fun _ : Fin n => ℂ).lipschitzOnWith
    refine h1.mono fun z hz => ⟨WithLp.ofLp z, fun i => ?_, rfl⟩
    have := hz i
    rwa [generatedField, field_group] at this
  have hω1 : ∀ r, ω' r ≤ ω r := fun r => min_le_left _ _
  have hω2 : ∀ r, ω' r ≤ Real.log (1 / r) := fun r => min_le_right _ _
  have hlow : ∀ {X : Type} [PseudoEMetricSpace X] {d : ℕ} {A : Set X}, LargeCovering ω' d A →
      (d : EReal) ≤ lowerBoxDim A := fun hA =>
    le_lowerBoxDim_of_tendsto (hA.mono hω2 Subset.rfl)
  have hcubeK : ∀ {d : ℕ} {y : Fin d → ℝ}, (∀ c, y c ∈ K) → ∀ c, y c ∈ Icc (0 : ℝ) 1 :=
    fun hy c => hK01 (hy c)
  have hKd : ∀ d, IsCompact {y : Fin d → ℝ | ∀ c, y c ∈ K} := fun d => by
    have := isCompact_univ_pi fun _ : Fin d => hKc
    simpa [Set.pi] using this
  -- the plane sets
  have hplane : ∀ (f : (Fin 2 → ℝ) → ℂ) (L : ℝ), 1 ≤ L →
      ContinuousOn f {y | ∀ c, y c ∈ Icc (0 : ℝ) 1} →
      (∀ a b, (∀ c, a c ∈ Icc (0 : ℝ) 1) → (∀ c, b c ∈ Icc (0 : ℝ) 1) →
        dist a b ≤ L * dist (f a) (f b)) →
      ∀ R : Set ℂ, (∀ y, (∀ c, y c ∈ K) → f y ∈ R) →
      ∀ (ι : Type) [Countable ι] (E : ι → Set ℂ), R ⊆ ⋃ i, E i →
        ∃ i, ∃ B ⊆ E i ∩ R, Bornology.IsBounded B ∧ lowerBoxDim B = 2 ∧ LargeCovering ω 2 B := by
    intro f L hL hfc hf R hR ι _ E hE
    have hsub : f '' {y | ∀ c, y c ∈ K} ⊆ R := by rintro _ ⟨y, hy, rfl⟩; exact hR y hy
    obtain ⟨i, hi⟩ := hcov 2 ℂ f L hL hfc hf ι E (hsub.trans hE)
    have hb : Bornology.IsBounded (E i ∩ f '' {y | ∀ c, y c ∈ K}) :=
      ((hKd 2).image_of_continuousOn (hfc.mono fun y hy => hcubeK hy)).isBounded.subset
        inter_subset_right
    have hi' : LargeCovering ω' 2 (E i ∩ f '' {y | ∀ c, y c ∈ K}) := hi
    refine ⟨i, _, inter_subset_inter_right _ hsub, hb, ?_, hi'.mono hω1 Subset.rfl⟩
    exact le_antisymm (lowerBoxDim_complex_le hb) (by simpa using hlow hi')
  have hd1 : ∀ a b : Fin 1 → ℝ, (∀ c, a c ∈ Icc (0 : ℝ) 1) → (∀ c, b c ∈ Icc (0 : ℝ) 1) →
      dist a b ≤ 8 * dist (circlePt (a 0)) (circlePt (b 0)) := by
    intro a b ha hb
    refine (dist_pi_le_iff (by positivity)).2 fun c => ?_
    rw [Subsingleton.elim c 0]
    have h1 := dist_le_dist_circlePt (ha 0) (hb 0)
    rwa [← Real.dist_eq, ← Complex.dist_eq] at h1
  have hc1 : Continuous fun y : Fin 1 → ℝ => circlePt (y 0) := by fun_prop
  refine ⟨group K, isSigmaCompact_closure ((hKc.image continuous_circlePt).insert _),
    fun n => ⟨dimH_eq_zero_of_forall fun k => ?_, fun j => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa [H] using hfield n (Sum.inr k) 1
  · simpa [H] using hfield n (Sum.inl j) 1
  · intro ι _ E hE
    have hsub : (fun y : Fin 1 → ℝ => circlePt (y 0)) '' {y | ∀ c, y c ∈ K} ⊆ group K := by
      rintro _ ⟨y, hy, rfl⟩; exact circlePt_mem (hy 0)
    obtain ⟨i, hi⟩ := hcov 1 Circle _ 8 (by norm_num) hc1.continuousOn hd1 ι E (hsub.trans hE)
    have hi' : LargeCovering ω' 1 (E i ∩ group K) :=
      LargeCovering.mono hi (fun _ => le_rfl) (inter_subset_inter_right _ hsub)
    exact ⟨i, le_antisymm (lowerBoxDim_circle_le _) (by simpa using hlow hi'),
      hi'.mono hω1 Subset.rfl⟩
  · intro ι _ E hE
    have hsub : (fun y : Fin 1 → ℝ => (circlePt (y 0) : ℂ)) '' {y | ∀ c, y c ∈ K} ⊆
        (fun u : Circle => (u : ℂ)) '' (group K : Set Circle) := by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨_, circlePt_mem (hy 0), rfl⟩
    obtain ⟨i, hi⟩ := hcov 1 ℂ (fun y => (circlePt (y 0) : ℂ)) 8 (by norm_num)
      (by fun_prop) hd1 ι E (hsub.trans hE)
    have hi' : LargeCovering ω' 1
        (E i ∩ (fun u : Circle => (u : ℂ)) '' (group K : Set Circle)) :=
      LargeCovering.mono hi (fun _ => le_rfl) (inter_subset_inter_right _ hsub)
    refine ⟨i, le_antisymm (lowerBoxDim_circle_image_le ?_) (by simpa using hlow hi'),
      hi'.mono hω1 Subset.rfl⟩
    exact inter_subset_right.trans (image_subset_range _ _)
  · exact hplane ringMap 16 (by norm_num) continuous_ringMap.continuousOn
      (fun a b ha hb => dist_le_ringMap ha hb) _ fun y hy => ringMap_mem hy
  · exact hplane origamiMap 128 (by norm_num) continuousOn_origamiMap
      (fun a b ha hb => dist_le_origamiMap ha hb) _ fun y hy => origamiMap_mem hK01 hy

/-- A plane set whose first Cartesian power has Hausdorff dimension zero has dimension zero. -/
lemma dimH_eq_zero_of_first_power {A : Set ℂ}
    (h : dimH {z : EuclideanSpace ℂ (Fin 1) | ∀ i, z i ∈ A} = 0) : dimH A = 0 := by
  have h2 : LipschitzWith 1 fun z : EuclideanSpace ℂ (Fin 1) => z 0 :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [EuclideanSpace.dist_eq]; simp [Real.sqrt_sq dist_nonneg]
  refine le_antisymm ?_ zero_le
  rw [← h]
  refine (dimH_mono fun z hz => ?_).trans (h2.dimH_image_le _)
  exact ⟨WithLp.toLp 2 fun _ => z, fun _ => hz, rfl⟩

/-- **Answer to Mauldin's Problem 4.8**, with the field in place of the ring. There is a subgroup
`G` of the unit circle such that every countable cover of `G` by arbitrary sets has a member whose
intersection with `G` has lower box dimension one, while the field `ℚ(G)` has Hausdorff dimension
zero. -/
theorem exists_circle_subgroup_dimH_field_eq_zero :
    ∃ G : Subgroup Circle,
      (∀ E : ℕ → Set Circle, (G : Set Circle) ⊆ ⋃ n, E n →
        ∃ n, lowerBoxDim (E n ∩ G) = 1) ∧
      dimH (Subfield.closure ((fun u : Circle => (u : ℂ)) '' (G : Set Circle)) : Set ℂ) = 0 := by
  obtain ⟨G, -, hG, hE, -⟩ := exists_circle_subgroup (fun _ _ => 0) (fun _ => monotone_const)
    (fun _ => tendsto_const_nhds) (fun r => Real.log (1 / r)) tendsto_log_inv
  refine ⟨G, fun E h => ?_, ?_⟩
  · obtain ⟨n, hn, -⟩ := hE ℕ E h
    exact ⟨n, hn⟩
  · exact dimH_eq_zero_of_first_power (hG 1).1

/-- **Mauldin's Problem 4.8 as asked.** There is a subgroup of the unit circle of Hausdorff
dimension zero that is not covered by countably many sets of lower box dimension zero, while the
ring it generates has Hausdorff dimension zero. -/
theorem mauldin_problem_4_8 :
    ∃ G : Subgroup Circle, dimH (G : Set Circle) = 0 ∧
      (¬ ∃ E : ℕ → Set Circle, (G : Set Circle) ⊆ ⋃ n, E n ∧ ∀ n, lowerBoxDim (E n) ≤ 0) ∧
      dimH (Subring.closure ((fun u : Circle => (u : ℂ)) '' (G : Set Circle)) : Set ℂ) = 0 := by
  obtain ⟨G, hE, hG⟩ := exists_circle_subgroup_dimH_field_eq_zero
  have hiso : Isometry fun u : Circle => (u : ℂ) := isometry_subtype_coe
  have hle : ∀ A : Set ℂ,
      A ⊆ (Subfield.closure ((fun u : Circle => (u : ℂ)) '' (G : Set Circle)) : Set ℂ) →
        dimH A = 0 := fun A hA => le_antisymm ((dimH_mono hA).trans_eq hG) zero_le
  refine ⟨G, ?_, ?_, hle _ (Subfield.subring_closure_le _)⟩
  · rw [← hiso.dimH_image]
    exact hle _ Subfield.subset_closure
  · rintro ⟨E, hcov, h0⟩
    obtain ⟨n, hn⟩ := hE E hcov
    have h1 := (lowerBoxDim_mono (inter_subset_left (s := E n) (t := (G : Set Circle)))).trans
      (h0 n)
    rw [hn] at h1
    exact absurd h1 (by norm_num)

/-- **The ring and the origami set.** There is a subgroup `G` of the unit circle such that every
countable cover of `G` by arbitrary sets has a member whose intersection with `G` has lower box
dimension one, while the ring `ℤ[G]` and the origami set `R(G)` are countable unions of compact
sets of Hausdorff dimension zero. Every countable cover of either one has a member containing a
bounded piece of it of lower box dimension two. -/
theorem exists_circle_subgroup_dimH_origamiSet_eq_zero :
    ∃ G : Subgroup Circle,
      (∀ E : ℕ → Set Circle, (G : Set Circle) ⊆ ⋃ n, E n →
        ∃ n, lowerBoxDim (E n ∩ G) = 1) ∧
      ∀ R : Set ℂ, R = generatedRing G ∨ R = origamiSet (G : Set Circle) →
        IsSigmaCompact R ∧ dimH R = 0 ∧
        ∀ E : ℕ → Set ℂ, R ⊆ ⋃ n, E n →
          ∃ n, ∃ B ⊆ E n ∩ R, Bornology.IsBounded B ∧ lowerBoxDim B = 2 := by
  obtain ⟨G, hσ, hG, hE, -, hring, hor⟩ := exists_circle_subgroup (fun _ _ => 0)
    (fun _ => monotone_const) (fun _ => tendsto_const_nhds) (fun r => Real.log (1 / r))
    tendsto_log_inv
  have h0 : dimH (generatedField G : Set ℂ) = 0 := dimH_eq_zero_of_first_power (hG 1).1
  have hle : ∀ A : Set ℂ, A ⊆ (generatedField G : Set ℂ) → dimH A = 0 := fun A hA =>
    le_antisymm ((dimH_mono hA).trans_eq h0) zero_le
  refine ⟨G, fun E h => ?_, ?_⟩
  · obtain ⟨n, hn, -⟩ := hE ℕ E h
    exact ⟨n, hn⟩
  · rintro R (rfl | rfl)
    · refine ⟨isSigmaCompact_subring_closure (hσ.image lipschitz_circle_coe.continuous),
        hle _ (generatedRing_subset G), fun E h => ?_⟩
      obtain ⟨n, B, hB, hb, hd, -⟩ := hring ℕ E h
      exact ⟨n, B, hB, hb, hd⟩
    · refine ⟨isSigmaCompact_origamiSet hσ, hle _ (origamiSet_subset_field _), fun E h => ?_⟩
      obtain ⟨n, B, hB, hb, hd, -⟩ := hor ℕ E h
      exact ⟨n, B, hB, hb, hd⟩

end MauldinCircleOrigami

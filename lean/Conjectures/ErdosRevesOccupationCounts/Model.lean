import Conjectures.ErdosRevesOccupationCounts.Walk
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-! # The law of the walk, counting finite walks, and confinement

The walk is defined on `Ω = ℕ → Bool` with the product `W` of fair coins, so the increments
`step (ω i)` are independent fair signs. This file proves

* **counting finite walks**: an event that depends on the first `n` signs has probability equal to
  the fraction of the `2^n` words `w ∈ {±1}^n` for which it holds. This is the identity
  `p_j = 𝔼 X_j` of CRITERION §1 (the word counts defining `p_j` are probabilities);
* **confinement** (PROOF §10, "Preserving the sites"): for `T ≥ 1`,
  `P(|S_t| < T for all t ≤ n) ≥ cos(π/(2T))^n`, proved with the eigenfunction
  `ψ(x) = cos(π x/(2T))` of the walk killed at `±T`. -/

open MeasureTheory Finset
open scoped ENNReal

namespace ErdosRevesOccupationCounts

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The law of the walk: independent fair signs. -/
noncomputable def W : Measure Steps := Measure.infinitePi fun _ : ℕ => coin

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

instance : IsProbabilityMeasure coin := ⟨by
  rw [show (Set.univ : Set Bool) = {true} ∪ {false} by ext b; cases b <;> simp,
    measure_union (by simp) (measurableSet_singleton _), coin_singleton, coin_singleton,
    ENNReal.inv_two_add_inv_two]⟩

instance : IsProbabilityMeasure W := by unfold W; infer_instance

/-- The first `n` signs of a path. -/
def restrict (n : ℕ) (ω : Steps) : Fin n → Bool := fun i => ω i

/-- A word of length `n`, continued by `false` (the continuation is irrelevant). -/
def ext {n : ℕ} (w : Fin n → Bool) : Steps := fun i => if h : i < n then w ⟨i, h⟩ else false

lemma ext_restrict (n : ℕ) (ω : Steps) : ∀ i < n, ext (restrict n ω) i = ω i := by
  intro i hi; simp [ext, restrict, hi]

lemma restrict_ext {n : ℕ} (w : Fin n → Bool) : restrict n (ext w) = w := by
  funext i; simp [ext, restrict, i.2]

/-- A cylinder set has probability `2^{-n}`. -/
lemma W_cylinder {n : ℕ} (w : Fin n → Bool) : W {ω | restrict n ω = w} = 2⁻¹ ^ n := by
  have e : {ω | restrict n ω = w} = Set.pi (range n : Set ℕ) fun i => {ext w i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, coe_range, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro rfl i hi; simp [ext, restrict, hi]
    · intro h; funext i; have := h i i.2; simp [ext, i.2] at this; exact this
  rw [e, W, Measure.infinitePi_pi (X := fun _ : ℕ => Bool) (μ := fun _ => coin)
    (fun i _ => measurableSet_singleton _)]
  simp [coin_singleton]

lemma measurableSet_cylinder {n : ℕ} (w : Fin n → Bool) : MeasurableSet {ω : Steps | restrict n ω = w} := by
  have e : {ω | restrict n ω = w} = Set.pi (range n : Set ℕ) fun i => {ext w i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, coe_range, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro rfl i hi; simp [ext, restrict, hi]
    · intro h; funext i; have := h i i.2; simp [ext, i.2] at this; exact this
  rw [e]
  exact MeasurableSet.pi (Set.to_countable _) fun i _ => measurableSet_singleton _

/-- A set of words of length `n` has probability `#A · 2^{-n}`. -/
theorem W_words {n : ℕ} (A : Finset (Fin n → Bool)) :
    W {ω | restrict n ω ∈ A} = A.card * 2⁻¹ ^ n := by
  have e : {ω | restrict n ω ∈ A} = ⋃ w ∈ A, {ω | restrict n ω = w} := by ext ω; simp
  rw [e, measure_biUnion_finset (fun a _ b _ hab => ?_) (fun w _ => measurableSet_cylinder w)]
  · simp [W_cylinder]
  · exact Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2)

/-- An event determined by the first `n` signs. -/
def DependsOn (n : ℕ) (Pr : Steps → Prop) : Prop :=
  ∀ ω ω' : Steps, (∀ i < n, ω i = ω' i) → (Pr ω ↔ Pr ω')

lemma setOf_eq_words {n : ℕ} {Pr : Steps → Prop} (h : DependsOn n Pr) [DecidablePred Pr] :
    {ω | Pr ω} = {ω | restrict n ω ∈ (univ.filter fun w : Fin n → Bool => Pr (ext w))} := by
  ext ω
  simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
  exact (h _ _ fun i hi => (ext_restrict n ω i hi).symm)

lemma measurableSet_of_dependsOn {n : ℕ} {Pr : Steps → Prop} (h : DependsOn n Pr) :
    MeasurableSet {ω | Pr ω} := by
  classical
  rw [setOf_eq_words h]
  have e : {ω | restrict n ω ∈ (univ.filter fun w : Fin n → Bool => Pr (ext w))} =
      ⋃ w ∈ (univ.filter fun w : Fin n → Bool => Pr (ext w)), {ω | restrict n ω = w} := by
    ext ω; simp
  rw [e]
  exact Finset.measurableSet_biUnion _ fun w _ => measurableSet_cylinder w

/-- **Counting finite walks (CRITERION §1).** The probability of an event determined by the first
`n` signs is the number of words `w ∈ {±1}^n` realizing it, divided by `2^n`. -/
theorem W_real_eq_count {n : ℕ} {Pr : Steps → Prop} (h : DependsOn n Pr) [DecidablePred Pr] :
    W.real {ω | Pr ω} = ((univ.filter fun w : Fin n → Bool => Pr (ext w)).card : ℝ) / 2 ^ n := by
  rw [Measure.real, setOf_eq_words h, W_words]
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

/-- The longer words of CRITERION §1: counting with `2^{m}` words for any `m ≥ n` gives the same
fraction (the extra signs are unused). -/
theorem count_fraction_mono {n m : ℕ} (hnm : n ≤ m) {Pr : Steps → Prop} (h : DependsOn n Pr)
    [DecidablePred Pr] :
    ((univ.filter fun w : Fin m → Bool => Pr (ext w)).card : ℝ) / 2 ^ m =
      ((univ.filter fun w : Fin n → Bool => Pr (ext w)).card : ℝ) / 2 ^ n := by
  have h' : DependsOn m Pr := fun ω ω' hω => h ω ω' fun i hi => hω i (by omega)
  rw [← W_real_eq_count h, ← W_real_eq_count h']

/-! ## Confinement -/

/-- The number of words of length `n` keeping the walk started at `x` strictly inside `(-T, T)` at
all times `0, …, n`, computed by the one-step recursion. -/
def stayCount (T : ℤ) : ℕ → ℤ → ℕ
  | 0, x => if |x| < T then 1 else 0
  | n + 1, x => if |x| < T then stayCount T n (x + 1) + stayCount T n (x - 1) else 0

lemma ext_cons_zero {n : ℕ} (b : Bool) (w : Fin n → Bool) : ext (Fin.cons b w : Fin (n + 1) → Bool) 0 = b := by
  simp [ext]

lemma ext_cons_succ {n : ℕ} (b : Bool) (w : Fin n → Bool) (i : ℕ) :
    ext (Fin.cons b w : Fin (n + 1) → Bool) (i + 1) = ext w i := by
  by_cases hi : i < n
  · simp only [ext, hi, show i + 1 < n + 1 by omega, dite_true]
    exact Fin.cons_succ (α := fun _ => Bool) b w ⟨i, hi⟩
  · simp [ext, hi, show ¬ i + 1 < n + 1 by omega]

lemma S_ext_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) (t : ℕ) :
    S (ext (Fin.cons b w : Fin (n + 1) → Bool)) (t + 1) = step b + S (ext w) t := by
  simp only [S]
  rw [sum_range_succ', ext_cons_zero, add_comm]
  simp_rw [ext_cons_succ]

/-- The recursion computes the number of confined words. -/
theorem card_stay (T : ℤ) (n : ℕ) (x : ℤ) :
    (univ.filter fun w : Fin n → Bool => ∀ t ≤ n, |x + S (ext w) t| < T).card = stayCount T n x := by
  induction n generalizing x with
  | zero =>
    simp only [stayCount]
    split_ifs with h
    · rw [card_eq_one]; refine ⟨Fin.elim0, ?_⟩
      ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro; funext i; exact i.elim0
      · rintro - t ht; rw [Nat.le_zero.1 ht]; simpa using h
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hw; exact h (by simpa using hw 0 le_rfl)
  | succ n ih =>
    rw [card_filter, ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp only [stayCount]
    have key : ∀ (b : Bool) (w : Fin n → Bool),
        (∀ t ≤ n + 1, |x + S (ext (Fin.cons b w : Fin (n + 1) → Bool)) t| < T) ↔
          |x| < T ∧ ∀ t ≤ n, |x + step b + S (ext w) t| < T := by
      intro b w
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun t ht => ?_⟩
        have := h (t + 1) (by omega)
        rwa [S_ext_cons, ← add_assoc] at this
      · rintro ⟨h0, h⟩ t ht
        rcases t with _ | t
        · simpa using h0
        · rw [S_ext_cons, ← add_assoc]; exact h t (by omega)
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    simp_rw [key]
    split_ifs with hx
    · simp only [hx, true_and, step, ite_true, Bool.false_eq_true, ite_false]
      rw [← card_filter, ← card_filter, ← ih (x + 1), ← ih (x - 1), sub_eq_add_neg]
    · simp [hx]

/-- The eigenfunction `ψ(x) = cos(π x / (2T))`. -/
noncomputable def psi (T : ℕ) (x : ℤ) : ℝ := Real.cos (Real.pi * x / (2 * T))

/-- The `ψ`-weighted version of `stayCount`. -/
noncomputable def stayWeight (T : ℕ) : ℕ → ℤ → ℝ
  | 0, x => if |x| < T then psi T x else 0
  | n + 1, x => if |x| < T then stayWeight T n (x + 1) + stayWeight T n (x - 1) else 0

lemma psi_add_psi (T : ℕ) (x : ℤ) :
    psi T (x + 1) + psi T (x - 1) = 2 * Real.cos (Real.pi / (2 * T)) * psi T x := by
  simp only [psi]
  have e1 : Real.pi * ((x + 1 : ℤ) : ℝ) / (2 * T) = Real.pi * x / (2 * T) + Real.pi / (2 * T) := by
    push_cast; ring
  have e2 : Real.pi * ((x - 1 : ℤ) : ℝ) / (2 * T) = Real.pi * x / (2 * T) - Real.pi / (2 * T) := by
    push_cast; ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

lemma psi_boundary {T : ℕ} (hT : 1 ≤ T) {x : ℤ} (hx : |x| = T) : psi T x = 0 := by
  have hT' : (T : ℝ) ≠ 0 := by positivity
  rcases abs_eq (by positivity : (0 : ℤ) ≤ T) |>.1 hx with h | h
  · rw [psi, h]; push_cast
    rw [show Real.pi * T / (2 * T) = Real.pi / 2 by field_simp]; exact Real.cos_pi_div_two
  · rw [psi, h]; push_cast
    rw [show Real.pi * -T / (2 * T) = -(Real.pi / 2) by field_simp, Real.cos_neg]
    exact Real.cos_pi_div_two

lemma stayWeight_eq {T : ℕ} (hT : 1 ≤ T) (n : ℕ) {x : ℤ} (hx : |x| ≤ T) :
    stayWeight T n x = (2 * Real.cos (Real.pi / (2 * T))) ^ n * psi T x := by
  induction n generalizing x with
  | zero =>
    simp only [stayWeight, pow_zero, one_mul]
    split_ifs with h
    · rfl
    · rw [psi_boundary hT (by omega)]
  | succ n ih =>
    simp only [stayWeight]
    split_ifs with h
    · rw [abs_lt] at h
      rw [ih (by rw [abs_le]; constructor <;> omega),
        ih (by rw [abs_le]; constructor <;> omega), ← mul_add, psi_add_psi, pow_succ]
      ring
    · rw [psi_boundary hT (by omega), mul_zero]

lemma psi_le_one (T : ℕ) (x : ℤ) : psi T x ≤ 1 := Real.cos_le_one _

lemma stayWeight_le (T : ℕ) (n : ℕ) (x : ℤ) : stayWeight T n x ≤ stayCount T n x := by
  induction n generalizing x with
  | zero =>
    simp only [stayWeight, stayCount]
    split_ifs <;> simp [psi_le_one]
  | succ n ih =>
    simp only [stayWeight, stayCount]
    split_ifs
    · push_cast; exact add_le_add (ih _) (ih _)
    · simp

/-- **Confinement (PROOF §10)**: for `T ≥ 1` the walk stays strictly between `-T` and `T` during
the times `0, …, n` with probability at least `cos(π/(2T))^n`. -/
theorem confinement {T : ℕ} (hT : 1 ≤ T) (n : ℕ) :
    Real.cos (Real.pi / (2 * T)) ^ n ≤ W.real {ω | ∀ t ≤ n, |S ω t| < T} := by
  classical
  have hdep : DependsOn n fun ω => ∀ t ≤ n, |S ω t| < T := by
    intro ω ω' h
    refine forall_congr' fun t => imp_congr_right fun ht => ?_
    rw [S_congr fun i hi => h i (by omega)]
  rw [W_real_eq_count hdep]
  have hc := card_stay (T : ℤ) n 0
  simp only [zero_add] at hc
  rw [hc, le_div_iff₀ (by positivity)]
  have h1 := stayWeight_le T n 0
  rw [stayWeight_eq hT n (by simp)] at h1
  have h0 : psi T 0 = 1 := by simp [psi]
  rw [h0, mul_one, mul_pow] at h1
  linarith

end ErdosRevesOccupationCounts

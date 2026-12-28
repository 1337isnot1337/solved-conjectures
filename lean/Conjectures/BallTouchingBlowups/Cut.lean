import Conjectures.BallTouchingBlowups.Numeric
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A random cut with parallel copies

`exists_cut` is Lemma 2 of the written proof together with the choice of the position `θ` by
Markov's inequality. Each vertex has an interval in `[0, 1]`. The cut at `θ` has the copies
`θ + k γ` for `|k| ≤ t`. The depth of a vertex tells between or on which copies its interval lies.
-/

namespace BallTouchingBlowups

open Real MeasureTheory
open scoped Classical

/-! ## Averages -/

/-- A nonnegative integrable function whose integral is at most `B`. -/
structure Avg (f : ℝ → ℝ) (B : ℝ) : Prop where
  integrable : Integrable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∫ x, f x ≤ B

lemma Avg.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, Avg (f i) (B i)) : Avg (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, B i) where
  integrable := integrable_finsetSum s fun i hi => (h i hi).integrable
  nonneg x := Finset.sum_nonneg fun i hi => (h i hi).nonneg x
  le := by
    rw [integral_finsetSum s fun i hi => (h i hi).integrable]
    exact Finset.sum_le_sum fun i hi => (h i hi).le

lemma Avg.add {f g : ℝ → ℝ} {B C : ℝ} (hf : Avg f B) (hg : Avg g C) :
    Avg (fun x => f x + g x) (B + C) where
  integrable := hf.integrable.add hg.integrable
  nonneg x := add_nonneg (hf.nonneg x) (hg.nonneg x)
  le := by rw [integral_add hf.integrable hg.integrable]; exact add_le_add hf.le hg.le

lemma Avg.const_mul {f : ℝ → ℝ} {B c : ℝ} (hf : Avg f B) (hc : 0 ≤ c) :
    Avg (fun x => c * f x) (c * B) where
  integrable := hf.integrable.const_mul c
  nonneg x := mul_nonneg hc (hf.nonneg x)
  le := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.le hc

lemma Avg.mono {f : ℝ → ℝ} {B C : ℝ} (hf : Avg f B) (h : B ≤ C) : Avg f C :=
  ⟨hf.integrable, hf.nonneg, hf.le.trans h⟩

/-- The indicator function of an interval. -/
lemma avg_Icc {a b : ℝ} (h : a ≤ b) : Avg (fun x => if x ∈ Set.Icc a b then 1 else 0) (b - a) := by
  have e : (fun x => if x ∈ Set.Icc a b then (1 : ℝ) else 0) = (Set.Icc a b).indicator 1 := by
    ext x; simp [Set.indicator_apply]
  refine ⟨?_, fun x => by split_ifs <;> norm_num, ?_⟩
  · rw [e]
    exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp) (by simp))
  · rw [e, integral_indicator_one measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]

/-- Markov's inequality: a function of small average is less than one at some point. -/
lemma Avg.exists_lt {f : ℝ → ℝ} {B : ℝ} (hf : Avg f B) (hB : B < 1 / 2) :
    ∃ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), f θ < 1 := by
  by_contra! hcon
  have h1 : ∫ x, (Set.Icc (1 / 4 : ℝ) (3 / 4)).indicator 1 x ≤ ∫ x, f x := by
    refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp) (by simp))) hf.integrable fun x => ?_
    by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
    · rw [Set.indicator_of_mem hx]; exact hcon x hx
    · rw [Set.indicator_of_notMem hx]; exact hf.nonneg x
  rw [integral_indicator_one measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)] at h1
  linarith [hf.le]

/-! ## Depth -/

/-- The depth of an interval `[x, y]` with `0 < x` with respect to the copies `k γ`. -/
noncomputable def depPos (γ x y : ℝ) : ℕ :=
  if ⌈x / γ⌉₊ * γ ≤ y then 2 * ⌈x / γ⌉₊ else 2 * ⌈x / γ⌉₊ - 1

/-- The depth of the interval `[x, y]` with respect to the points `k γ` for `|k| ≤ t`. -/
noncomputable def dep (t : ℕ) (γ x y : ℝ) : ℕ :=
  if 0 < x then min (depPos γ x y) (2 * t + 1)
  else if y < 0 then min (depPos γ (-y) (-x)) (2 * t + 1) else 0

/-- The interval `[x, y]` contains two consecutive points `k γ` with `|k| ≤ t`. -/
def Long (t : ℕ) (γ x y : ℝ) : Prop :=
  ∃ j ∈ Finset.range t, (x ≤ j * γ ∧ (j + 1) * γ ≤ y) ∨ (-y ≤ j * γ ∧ (j + 1) * γ ≤ -x)

section
variable {t : ℕ} {γ x y u v : ℝ}

lemma depPos_spec (hγ : 0 < γ) (hx : 0 < x) : ∃ k : ℕ, 1 ≤ k ∧ (k - 1) * γ < x ∧ x ≤ k * γ ∧
    ((depPos γ x y = 2 * k ∧ k * γ ≤ y) ∨ (depPos γ x y = 2 * k - 1 ∧ y < k * γ)) := by
  refine ⟨⌈x / γ⌉₊, Nat.ceil_pos.2 (div_pos hx hγ), ?_, ?_, ?_⟩
  · rw [← lt_div_iff₀ hγ]
    have := Nat.ceil_lt_add_one (div_pos hx hγ).le
    linarith
  · rw [← div_le_iff₀ hγ]; exact Nat.le_ceil _
  · unfold depPos; split_ifs with h
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, not_le.1 h⟩

lemma dep_neg (hxy : x ≤ y) : dep t γ (-y) (-x) = dep t γ x y := by
  unfold dep
  rcases lt_trichotomy 0 x with h | h | h
  · have h1 : ¬ 0 < -y := by linarith
    have h2 : -x < 0 := by linarith
    simp [h, h1]
  · subst h
    have h1 : ¬ 0 < -y := by linarith
    have h2 : ¬ y < 0 := by linarith
    simp [h2]
  · have h1 : ¬ 0 < x := by linarith
    by_cases hy : y < 0
    · simp [h1, hy]
    · simp [h1, hy]

lemma long_neg : Long t γ (-y) (-x) ↔ Long t γ x y := by
  unfold Long
  simp only [neg_neg]
  exact exists_congr fun j => and_congr_right fun _ => or_comm

lemma dep_le : dep t γ x y ≤ 2 * t + 1 := by
  unfold dep; split_ifs <;> omega

/-- An interval of depth `2 k` or `2 k + 1` with `k < t` lies between two copies. -/
lemma lt_of_dep (hγ : 0 < γ) (hxy : x ≤ y) (hl : ¬ Long t γ x y) {k : ℕ} (hk : k < t)
    (h : dep t γ x y / 2 = k) : -((k + 1) * γ) < x ∧ y < (k + 1) * γ := by
  have hkγ : 0 < (k + 1 : ℝ) * γ := by positivity
  have aux : ∀ {x y : ℝ}, x ≤ y → ¬ Long t γ x y → dep t γ x y / 2 = k → 0 < x →
      -((k + 1) * γ) < x ∧ y < (k + 1) * γ := by
    intro x y hxy hl h hx
    refine ⟨by linarith, ?_⟩
    obtain ⟨j, hj, -, h2, h3⟩ := depPos_spec (y := y) hγ hx
    simp only [dep, hx, ite_true] at h
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hjk : j = k := by omega
      subst hjk
      by_contra hcon
      exact hl ⟨j, Finset.mem_range.2 hk, .inl ⟨h2, not_lt.1 hcon⟩⟩
    · have hjk : j = k + 1 := by omega
      subst hjk
      push_cast at h4; exact h4
  rcases lt_or_ge 0 x with hx | hx
  · exact aux hxy hl h hx
  rcases lt_or_ge y 0 with hy | hy
  · have := aux (neg_le_neg hxy) (long_neg.not.2 hl) (by rw [dep_neg hxy]; exact h)
      (by linarith : 0 < -y)
    constructor <;> linarith [this.1, this.2]
  · have h0 : dep t γ x y = 0 := by simp [dep, not_lt.2 hx, not_lt.2 hy]
    have hk0 : k = 0 := by rw [← h, h0]
    subst hk0
    simp only [Nat.cast_zero, zero_add, one_mul]
    have ht : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.2 hk
    constructor
    · by_contra hcon
      exact hl ⟨0, ht, .inr ⟨by simpa using hy, by simp; linarith⟩⟩
    · by_contra hcon
      exact hl ⟨0, ht, .inl ⟨by simpa using hx, by simp; linarith⟩⟩

/-- Lemma 2(c): the depths of adjacent vertices are close. -/
lemma dep_step (hγ : 0 < γ) (hxy : x ≤ y) (huv : u ≤ v) (hl : ¬ Long t γ x y)
    (h₁ : u ≤ y) (h₂ : x ≤ v) : (dep t γ u v + 1) / 2 ≤ dep t γ x y / 2 + 1 := by
  rcases lt_or_ge (dep t γ x y / 2) t with hk | hk
  swap
  · have := dep_le (t := t) (γ := γ) (x := u) (y := v); omega
  obtain ⟨k, hk'⟩ : ∃ k, dep t γ x y / 2 = k := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := lt_of_dep hγ hxy hl (hk' ▸ hk) hk'
  rw [hk']
  have aux : ∀ {u v : ℝ}, 0 < u → u < (k + 1) * γ → (dep t γ u v + 1) / 2 ≤ k + 1 := by
    intro u v hu hu2
    obtain ⟨j, hj, h5, -, h6⟩ := depPos_spec (y := v) hγ hu
    have : (j - 1 : ℝ) < k + 1 := lt_of_mul_lt_mul_right (h5.trans hu2) hγ.le
    have hjk : j < k + 2 := by
      have : (j : ℝ) < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h7 : depPos γ u v ≤ 2 * j := by rcases h6 with h6 | h6 <;> omega
    simp only [dep, hu, ite_true]
    omega
  rcases lt_or_ge 0 u with hu | hu
  · exact aux hu (by linarith)
  rcases lt_or_ge v 0 with hv | hv
  · rw [← dep_neg huv]; exact aux (by linarith) (by linarith)
  · simp [dep, not_lt.2 hu, not_lt.2 hv]

lemma dep_even {k : ℕ} (hγ : 0 < γ) (hxy : x ≤ y) (h : dep t γ x y = 2 * k) :
    (x ≤ k * γ ∧ k * γ ≤ y) ∨ (x ≤ -(k * γ) ∧ -(k * γ) ≤ y) := by
  have aux : ∀ {x y : ℝ}, 0 < x → dep t γ x y = 2 * k → x ≤ k * γ ∧ k * γ ≤ y := by
    intro x y hx h
    obtain ⟨j, hj, -, h2, h3⟩ := depPos_spec (y := y) hγ hx
    simp only [dep, hx, ite_true] at h
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have : j = k := by omega
      subst this; exact ⟨h2, h4⟩
    · omega
  rcases lt_or_ge 0 x with hx | hx
  · exact .inl (aux hx h)
  rcases lt_or_ge y 0 with hy | hy
  · have := aux (y := -x) (by linarith : 0 < -y) (by rw [dep_neg hxy]; exact h)
    exact .inr ⟨by linarith [this.2], by linarith [this.1]⟩
  · have h0 : dep t γ x y = 0 := by simp [dep, not_lt.2 hx, not_lt.2 hy]
    have hk0 : k = 0 := by omega
    subst hk0
    simp [hx, hy]

lemma dep_odd {k : ℕ} (hγ : 0 < γ) (hxy : x ≤ y) (hk : k < t) (h : dep t γ x y = 2 * k + 1) :
    (k * γ ≤ x ∧ x ≤ (k + 1) * γ) ∨ (k * γ ≤ -y ∧ -y ≤ (k + 1) * γ) := by
  have aux : ∀ {x y : ℝ}, 0 < x → dep t γ x y = 2 * k + 1 → k * γ ≤ x ∧ x ≤ (k + 1) * γ := by
    intro x y hx h
    obtain ⟨j, hj, h1, h2, h3⟩ := depPos_spec (y := y) hγ hx
    simp only [dep, hx, ite_true] at h
    have : j = k + 1 := by rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    subst this
    push_cast at h1 h2
    exact ⟨by linarith, h2⟩
  rcases lt_or_ge 0 x with hx | hx
  · exact .inl (aux hx h)
  rcases lt_or_ge y 0 with hy | hy
  · exact .inr (aux (y := -x) (by linarith) (by rw [dep_neg hxy]; exact h))
  · simp [dep, not_lt.2 hx, not_lt.2 hy] at h

lemma dep_pos (h : 1 ≤ dep t γ x y) : 0 < x ∨ y < 0 := by
  by_contra! hcon
  simp [dep, not_lt.2 hcon.1, not_lt.2 hcon.2] at h

end

/-! ## The cut -/

lemma sum_ratio_le (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), 3 * (1 / (40 * (3 / 2 : ℝ) ^ k)) ≤ 9 / 40 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, 3 * (1 / (40 * (3 / 2 : ℝ) ^ k)) =
      9 / 40 * (1 - (2 / 3 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have e : (1 : ℝ) / (40 * (3 / 2) ^ n) = 1 / 40 * (2 / 3) ^ n := by
        rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, inv_pow]; field_simp
      rw [e]; ring
  rw [h]
  have : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (t + 1) := by positivity
  linarith

/-- The factors `p k` in Markov's inequality. -/
noncomputable def pf (k : ℕ) : ℝ := 20 * (3 / 2) ^ k

/-- If the average of `f` is at most `c M` and `f θ / M < 1`, then `f θ ≤ M`. The case `M = 0` is
treated separately. -/
lemma le_of_div_lt {x M : ℝ} (hM : 0 ≤ M) (h0 : M = 0 → x = 0) (h : 1 / M * x < 1) : x ≤ M := by
  rcases hM.eq_or_lt with h1 | h1
  · rw [h0 h1.symm]; exact hM
  · rw [one_div, inv_mul_lt_iff₀ h1] at h; linarith

lemma ratio_le {B M c : ℝ} (hM : 0 ≤ M) (hB : B = c * M) (hc : 0 ≤ c) : 1 / M * B ≤ c := by
  rcases hM.eq_or_lt with h1 | h1
  · rw [← h1]; simpa using hc
  · rw [hB]; field_simp; exact le_rfl

/-- Lemma 2 of the written proof and the choice of `θ`. The set `U` is the union of the deleted
vertices `X`, the vertices of depth `0`, and two sides, which are told apart by `side`. The
vertices of depth `2 k` lie on the copies number `k`. The families `w k l` are the weights in the
conditions (C1), (C2) and (C3). -/
theorem exists_cut {V : Type*} {G : SimpleGraph V} {U : Finset V} {ε σ A γ : ℝ} {t : ℕ}
    {ν a b : V → ℝ} {w : ℕ → Fin 3 → V → ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) (hγ : 0 < γ)
    (hν : ∀ v, 0 ≤ ν v) (hw : ∀ k l v, 0 ≤ w k l v)
    (hab : ∀ v ∈ U, a v ≤ b v)
    (hadj : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → a u ≤ b v)
    (hpow : ∑ v ∈ U, (b v - a v) ^ (1 / ε) ≤ A ^ (1 / ε))
    (h0 : σ * ∑ v ∈ U, ν v ≤ ∑ v ∈ U with a v ≤ 0, ν v)
    (h1 : σ * ∑ v ∈ U, ν v ≤ ∑ v ∈ U with 1 ≤ b v, ν v) :
    ∃ (X : Finset V) (D : V → ℕ) (side : V → Bool), X ⊆ U ∧
      (∀ u ∈ U \ X, ∀ v ∈ U \ X, G.Adj u v → (D u + 1) / 2 ≤ D v / 2 + 1) ∧
      (∀ u ∈ U \ X, ∀ v ∈ U \ X, G.Adj u v → 1 ≤ D u → 1 ≤ D v → side u = side v) ∧
      (∀ s, ∑ v ∈ (U \ X) with 1 ≤ D v ∧ side v = s, ν v ≤ (1 - σ) * ∑ v ∈ U, ν v) ∧
      (∀ k ≤ t, ∀ l, ∑ v ∈ (U \ X) with D v = 2 * k, w k l v ≤
        4 * A * pf k * (∑ v ∈ U, w k l v ^ (1 / (1 - ε))) ^ (1 - ε)) ∧
      (∑ j ∈ Finset.range t, (((U \ X).filter fun v => D v = 2 * j + 1).card : ℝ) ≤
        20 * (t * γ) * U.card) ∧
      (X.card : ℝ) ≤ 20 * t * (A ^ (1 / ε) * γ ^ (1 - 1 / ε)) := by
  have hr : 0 < 1 - ε := by linarith
  have hsum0 : ∀ k l, 0 ≤ ∑ v ∈ U, w k l v ^ (1 / (1 - ε)) := fun k l =>
    Finset.sum_nonneg fun v _ => rpow_nonneg (hw k l v) _
  -- the three kinds of costs
  let ι : ℝ → ℝ → ℝ → ℝ := fun x y θ => if θ ∈ Set.Icc x y then 1 else 0
  have ι0 : ∀ x y θ, 0 ≤ ι x y θ := fun x y θ => by simp only [ι]; split_ifs <;> norm_num
  have ι1 : ∀ {x y θ}, x ≤ θ → θ ≤ y → ι x y θ = 1 := fun h h' => by
    simp only [ι, Set.mem_Icc]; rw [ite_eq_left ⟨h, h'⟩]
  let f₁ : ℕ → Fin 3 → ℝ → ℝ := fun k l θ => ∑ v ∈ U, w k l v *
    (ι (a v - k * γ) (b v - k * γ) θ + ι (a v + k * γ) (b v + k * γ) θ)
  let f₂ : ℝ → ℝ := fun θ => ∑ v ∈ U, ∑ j ∈ Finset.range t,
    (ι (a v - (j + 1) * γ) (a v - j * γ) θ + ι (b v + j * γ) (b v + (j + 1) * γ) θ)
  let f₃ : ℝ → ℝ := fun θ => ∑ v ∈ U with γ ≤ b v - a v, ∑ j ∈ Finset.range t,
    (ι (a v - j * γ) (b v - j * γ) θ + ι (a v + j * γ) (b v + j * γ) θ)
  let M₁ : ℕ → Fin 3 → ℝ := fun k l =>
    4 * A * pf k * (∑ v ∈ U, w k l v ^ (1 / (1 - ε))) ^ (1 - ε)
  let M₂ : ℝ := 20 * (t * γ) * U.card
  let M₃ : ℝ := 20 * t * (A ^ (1 / ε) * γ ^ (1 - 1 / ε))
  have hM₁ : ∀ k l, 0 ≤ M₁ k l := fun k l => by
    have := rpow_nonneg (hsum0 k l) (1 - ε); simp only [M₁, pf]; positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  have hM₃ : 0 ≤ M₃ := by positivity
  have A₁ : ∀ k l, Avg (f₁ k l) (1 / (40 * (3 / 2) ^ k) * M₁ k l) := by
    intro k l
    refine (Avg.sum U fun v hv => ((avg_Icc (by linarith [hab v hv])).add
      (avg_Icc (by linarith [hab v hv]))).const_mul (hw k l v)).mono ?_
    have hhol := Real.inner_le_Lp_mul_Lq U (fun v => b v - a v) (w k l)
      (Real.holderConjugate_iff.2 ⟨(one_lt_div hε).2 hε1, by simp⟩ :
        (1 / ε).HolderConjugate (1 / (1 - ε)))
    have e1 : ∑ v ∈ U, |b v - a v| ^ (1 / ε) = ∑ v ∈ U, (b v - a v) ^ (1 / ε) :=
      Finset.sum_congr rfl fun v hv => by rw [abs_of_nonneg (by linarith [hab v hv])]
    have e2 : ∑ v ∈ U, |w k l v| ^ (1 / (1 - ε)) = ∑ v ∈ U, w k l v ^ (1 / (1 - ε)) :=
      Finset.sum_congr rfl fun v hv => by rw [abs_of_nonneg (hw k l v)]
    rw [e1, e2, one_div_one_div, one_div_one_div] at hhol
    have h3 : (∑ v ∈ U, (b v - a v) ^ (1 / ε)) ^ ε ≤ A := by
      refine (rpow_le_rpow (Finset.sum_nonneg fun v hv => rpow_nonneg
        (by linarith [hab v hv]) _) hpow hε.le).trans (le_of_eq ?_)
      rw [← rpow_mul hA.le, one_div_mul_cancel hε.ne', rpow_one]
    have h4 := hhol.trans (mul_le_mul_of_nonneg_right h3 (rpow_nonneg (hsum0 k l) (1 - ε)))
    have e3 : ∑ v ∈ U, w k l v * (b v - k * γ - (a v - k * γ) + (b v + k * γ - (a v + k * γ))) =
        2 * ∑ v ∈ U, (b v - a v) * w k l v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    have e4 : 1 / (40 * (3 / 2) ^ k) * M₁ k l =
        2 * (A * (∑ v ∈ U, w k l v ^ (1 / (1 - ε))) ^ (1 - ε)) := by
      simp only [M₁, pf]; field_simp; ring
    rw [e3, e4]; linarith
  have A₂ : Avg f₂ (1 / 10 * M₂) := by
    refine (Avg.sum U fun v hv => Avg.sum (Finset.range t) fun j _ =>
      (avg_Icc (by linarith)).add (avg_Icc (by linarith))).mono (le_of_eq ?_)
    have : ∀ v ∈ U, ∑ j ∈ Finset.range t, (a v - j * γ - (a v - (j + 1) * γ) +
        (b v + (j + 1) * γ - (b v + j * γ))) = t * (2 * γ) := by
      intro v _
      rw [Finset.sum_congr rfl fun j _ => (by ring : _ = 2 * γ)]; simp
    rw [Finset.sum_congr rfl this]; simp [M₂]; ring
  have A₃ : Avg f₃ (1 / 10 * M₃) := by
    refine (Avg.sum _ fun v hv => Avg.sum (Finset.range t) fun j _ =>
      (avg_Icc ?_).add (avg_Icc ?_)).mono ?_
    · linarith [hab v (Finset.mem_filter.1 hv).1]
    · linarith [hab v (Finset.mem_filter.1 hv).1]
    have : ∀ v ∈ U.filter (fun v => γ ≤ b v - a v), ∑ j ∈ Finset.range t,
        (b v - j * γ - (a v - j * γ) + (b v + j * γ - (a v + j * γ))) ≤
        2 * t * γ ^ (1 - 1 / ε) * (b v - a v) ^ (1 / ε) := by
      intro v hv
      have hv2 := (Finset.mem_filter.1 hv).2
      have hI : 0 < b v - a v := by linarith
      rw [Finset.sum_congr rfl fun j _ => (by ring : _ = 2 * (b v - a v))]
      have h5 : b v - a v ≤ γ ^ (1 - 1 / ε) * (b v - a v) ^ (1 / ε) := by
        have h6 : (b v - a v) ^ (1 - 1 / ε) ≤ γ ^ (1 - 1 / ε) :=
          rpow_le_rpow_of_nonpos hγ hv2 (by linarith [(one_lt_div hε).2 hε1])
        calc b v - a v = (b v - a v) ^ (1 - 1 / ε) * (b v - a v) ^ (1 / ε) := by
              rw [← rpow_add hI]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h6 (rpow_nonneg hI.le _)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * t)
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    have h7 : ∑ v ∈ U with γ ≤ b v - a v, (b v - a v) ^ (1 / ε) ≤ A ^ (1 / ε) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v hv _ =>
        rpow_nonneg (by linarith [hab v hv]) _).trans hpow
    have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * t * γ ^ (1 - 1 / ε))
    refine this.trans (le_of_eq ?_)
    simp only [M₃]; ring
  -- the choice of `θ`
  obtain ⟨θ, hθ, hlt⟩ := (((Avg.sum (Finset.range (t + 1)) fun k _ => Avg.sum Finset.univ
      fun l _ => (A₁ k l).const_mul (one_div_nonneg.2 (hM₁ k l))).add
      (A₂.const_mul (one_div_nonneg.2 hM₂))).add
      (A₃.const_mul (one_div_nonneg.2 hM₃))).exists_lt (by
    have c1 : ∑ k ∈ Finset.range (t + 1), ∑ l : Fin 3,
        1 / M₁ k l * (1 / (40 * (3 / 2) ^ k) * M₁ k l) ≤ 9 / 40 := by
      refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_ratio_le t)
      refine (Finset.sum_le_sum fun l _ => ratio_le (hM₁ k l) rfl (by positivity)).trans ?_
      simp
    have c2 := ratio_le (c := 1 / 10) hM₂ rfl (by norm_num)
    have c3 := ratio_le (c := 1 / 10) hM₃ rfl (by norm_num)
    linarith)
  have g₁ : ∀ k l, 0 ≤ 1 / M₁ k l * f₁ k l θ := fun k l =>
    mul_nonneg (one_div_nonneg.2 (hM₁ k l)) ((A₁ k l).nonneg θ)
  have g₂ : 0 ≤ 1 / M₂ * f₂ θ := mul_nonneg (one_div_nonneg.2 hM₂) (A₂.nonneg θ)
  have g₃ : 0 ≤ 1 / M₃ * f₃ θ := mul_nonneg (one_div_nonneg.2 hM₃) (A₃.nonneg θ)
  have g₁' : 0 ≤ ∑ k ∈ Finset.range (t + 1), ∑ l : Fin 3, 1 / M₁ k l * f₁ k l θ :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => g₁ k l
  have R₁ : ∀ k ≤ t, ∀ l, f₁ k l θ ≤ M₁ k l := by
    intro k hk l
    refine le_of_div_lt (hM₁ k l) (fun hz => ?_) ?_
    · have h2 : (∑ v ∈ U, w k l v ^ (1 / (1 - ε))) ^ (1 - ε) = 0 := by
        have : 4 * A * pf k ≠ 0 := by unfold pf; positivity
        exact (mul_eq_zero.1 hz).resolve_left this
      have h3 := (rpow_eq_zero (hsum0 k l) hr.ne').1 h2
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => rpow_nonneg (hw k l v) _).1 h3
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [(rpow_eq_zero (hw k l v) (by positivity)).1 (h4 v hv), zero_mul]
    · have h2 := Finset.single_le_sum (fun l _ => g₁ k l) (Finset.mem_univ l)
      have h3 := Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => g₁ k l)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      linarith
  have R₂ : f₂ θ ≤ M₂ := by
    refine le_of_div_lt hM₂ (fun hz => ?_) (by linarith)
    have : (t : ℝ) = 0 ∨ (U.card : ℝ) = 0 := by
      simp only [M₂, mul_eq_zero, hγ.ne', or_false] at hz
      rcases hz with (hz | hz) | hz
      · norm_num at hz
      · exact .inl hz
      · exact .inr hz
    rcases this with h | h
    · have : t = 0 := by exact_mod_cast h
      subst this; simp [f₂]
    · have : U = ∅ := by simpa using h
      subst this; simp [f₂]
  have R₃ : f₃ θ ≤ M₃ := by
    refine le_of_div_lt hM₃ (fun hz => ?_) (by linarith)
    have : (t : ℝ) = 0 := by
      have h1 := (rpow_pos_of_pos hA (1 / ε)).ne'
      have h2 := (rpow_pos_of_pos hγ (1 - 1 / ε)).ne'
      rcases mul_eq_zero.1 hz with h | h
      · linarith
      · exact absurd h (mul_ne_zero h1 h2)
    have : t = 0 := by exact_mod_cast this
    subst this; simp [f₃]
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hθ1 : θ < 1 := by linarith [hθ.2]
  let D : V → ℕ := fun v => dep t γ (a v - θ) (b v - θ)
  let X : Finset V := U.filter fun v => Long t γ (a v - θ) (b v - θ)
  have hmem : ∀ v ∈ U \ X, v ∈ U ∧ a v - θ ≤ b v - θ ∧ ¬ Long t γ (a v - θ) (b v - θ) := by
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    exact ⟨h1, by linarith [hab v h1], fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)⟩
  refine ⟨X, D, fun v => decide (0 < a v - θ), Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨hu, hu', -⟩ := hmem u hu
    obtain ⟨hv, hv', hv''⟩ := hmem v hv
    exact dep_step hγ hv' hu' hv'' (by linarith [hadj u hu v hv huv])
      (by linarith [hadj v hv u hu huv.symm])
  · intro u hu v hv huv h1 h2
    obtain ⟨hu, hu', -⟩ := hmem u hu
    obtain ⟨hv, hv', -⟩ := hmem v hv
    have h3 := hadj u hu v hv huv
    have h4 := hadj v hv u hu huv.symm
    rw [decide_eq_decide]
    rcases dep_pos h1 with h1 | h1 <;> rcases dep_pos h2 with h2 | h2 <;>
      constructor <;> intro h5 <;> linarith
  · have key : ∀ (S T : Finset V), S ⊆ U → T ⊆ U → Disjoint S T →
        σ * ∑ v ∈ U, ν v ≤ ∑ v ∈ T, ν v → ∑ v ∈ S, ν v ≤ (1 - σ) * ∑ v ∈ U, ν v := by
      intro S T hS hT hST h
      have h1 : ∑ v ∈ S, ν v + ∑ v ∈ T, ν v ≤ ∑ v ∈ U, ν v := by
        rw [← Finset.sum_union hST]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS hT) fun v _ _ => hν v
      linarith
    have hsub : ∀ s, (U \ X).filter (fun v => 1 ≤ D v ∧ decide (0 < a v - θ) = s) ⊆ U :=
      fun s => (Finset.filter_subset _ _).trans Finset.sdiff_subset
    intro s
    cases s with
    | false =>
      refine key _ _ (hsub _) (Finset.filter_subset _ _) ?_ h1
      refine Finset.disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hv
      have h4 := (Finset.mem_filter.1 hv').2
      rcases dep_pos h2 with h2 | h2
      · exact absurd h2 (of_decide_eq_false h3)
      · linarith
    | true =>
      refine key _ _ (hsub _) (Finset.filter_subset _ _) ?_ h0
      refine Finset.disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hv
      have h4 := (Finset.mem_filter.1 hv').2
      have := of_decide_eq_true h3
      linarith
  · intro k hk l
    refine le_trans ?_ (R₁ k hk l)
    refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset) fun v _ _ =>
        mul_nonneg (hw k l v) (add_nonneg (ι0 _ _ _) (ι0 _ _ _)))
    obtain ⟨hv, hD⟩ := Finset.mem_filter.1 hv
    obtain ⟨hv, hv', -⟩ := hmem v hv
    refine le_mul_of_one_le_right (hw k l v) ?_
    rcases dep_even hγ hv' hD with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [ι1 (x := a v - k * γ) (by linarith) (by linarith)]
      linarith [ι0 (a v + k * γ) (b v + k * γ) θ]
    · rw [ι1 (x := a v + k * γ) (by linarith) (by linarith)]
      linarith [ι0 (a v - k * γ) (b v - k * γ) θ]
  · refine le_trans ?_ R₂
    simp only [f₂]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset) fun v _ _ =>
        (add_nonneg (ι0 _ _ _) (ι0 _ _ _)))
    obtain ⟨hv, hD⟩ := Finset.mem_filter.1 hv
    obtain ⟨hv, hv', -⟩ := hmem v hv
    rw [Nat.cast_one]
    rcases dep_odd hγ hv' (Finset.mem_range.1 hj) hD with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [ι1 (x := a v - (j + 1) * γ) (by linarith) (by linarith)]
      linarith [ι0 (b v + j * γ) (b v + (j + 1) * γ) θ]
    · rw [ι1 (x := b v + j * γ) (by linarith) (by linarith)]
      linarith [ι0 (a v - (j + 1) * γ) (a v - j * γ) θ]
  · refine le_trans ?_ R₃
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (t := U.filter fun v => γ ≤ b v - a v) (fun v hv => ?_) fun v _ _ =>
        Finset.sum_nonneg fun j _ => (add_nonneg (ι0 _ _ _) (ι0 _ _ _)))
    · obtain ⟨hv, j, hj, h⟩ := Finset.mem_filter.1 hv
      refine le_trans ?_ (Finset.single_le_sum
        (fun (j : ℕ) _ => add_nonneg (ι0 (a v - j * γ) (b v - j * γ) θ)
          (ι0 (a v + j * γ) (b v + j * γ) θ)) hj)
      rw [Nat.cast_one]
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [ι1 (x := a v - j * γ) (by linarith) (by linarith)]
        linarith [ι0 (a v + j * γ) (b v + j * γ) θ]
      · rw [ι1 (x := a v + j * γ) (by linarith) (by linarith)]
        linarith [ι0 (a v - j * γ) (b v - j * γ) θ]
    · obtain ⟨hv, j, hj, h⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨hv, ?_⟩
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith

end BallTouchingBlowups

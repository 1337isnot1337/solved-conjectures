import Conjectures.GrinshpanKoebeFlow

/-!
# Absolute continuity and the initial energy

Boundedness and absolute continuity on compact time intervals pass
through the finite coefficient formulas for reversion, the first column
and removal of powers of f/z. Consequently the potential is absolutely
continuous and vanishes at minus infinity whenever the weights do.
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries Filter Radial MeasureTheory
open scoped Topology
noncomputable section

/-- Work on the half line t ≤ 0. The bound is uniform on that half line. -/
structure BoundedAC (u : ℝ → ℂ) : Prop where
  ac : ∀ x ≤ 0, AbsolutelyContinuousOnInterval u x 0
  bound : ∃ B, ∀ x ≤ 0, ‖u x‖ ≤ B

namespace BoundedAC

variable {u v : ℝ → ℂ}

theorem const (c : ℂ) : BoundedAC (fun _ => c) :=
  ⟨fun _ _ => (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval,
    ‖c‖,fun _ _ => le_rfl⟩

theorem congr (h : BoundedAC u) (he : ∀ x ≤ 0, u x = v x) : BoundedAC v := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨fun x hx => (h.ac x hx).congr ?_,B,fun x hx => by rw [← he x hx]; exact hB x hx⟩
  rw [Set.uIcc_of_le hx]
  exact fun y hy => he y hy.2

theorem add (h : BoundedAC u) (k : BoundedAC v) : BoundedAC (fun x => u x + v x) := by
  obtain ⟨B,hB⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  exact ⟨fun x hx => (h.ac x hx).add (k.ac x hx), B+D,
    fun x hx => (norm_add_le _ _).trans (add_le_add (hB x hx) (hD x hx))⟩

theorem sub (h : BoundedAC u) (k : BoundedAC v) : BoundedAC (fun x => u x - v x) := by
  obtain ⟨B,hB⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  exact ⟨fun x hx => (h.ac x hx).sub (k.ac x hx), B+D,
    fun x hx => (norm_sub_le _ _).trans (add_le_add (hB x hx) (hD x hx))⟩

theorem mul (h : BoundedAC u) (k : BoundedAC v) : BoundedAC (fun x => u x * v x) := by
  obtain ⟨B,hB⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  refine ⟨fun x hx => (h.ac x hx).smul (k.ac x hx),B*D,fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB x hx) (hD x hx) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))

theorem sum {ι : Type} (s : Finset ι) (a : ι → ℝ → ℂ) (h : ∀ i ∈ s, BoundedAC (a i)) :
    BoundedAC (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem deficit_ac (h : BoundedAC u) {x : ℝ} (hx : x ≤ 0) :
    AbsolutelyContinuousOnInterval (fun t => deficit (u t)) x 0 := by
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h.ac x hx)
  have ho := (LipschitzWith.const (α := ℝ) (1:ℝ)).lipschitzOnWith
    (s := Set.uIcc x 0) |>.absolutelyContinuousOnInterval
  simp only [deficit,sq]
  exact ho.sub (hn.mul hn)

theorem deficit_bounded (h : BoundedAC u) :
    IsBoundedUnder (· ≤ ·) atBot (fun t => ‖deficit (u t)‖) := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨1+B^2,eventually_map.mpr ?_⟩
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  apply (norm_sub_le (1:ℝ) (‖u t‖^2)).trans
  rw [norm_one,Real.norm_of_nonneg (sq_nonneg _)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2)

end BoundedAC

def SeriesAC (f : ℝ → Series) := ∀ j, BoundedAC (fun t => coeff j (f t))

namespace SeriesAC

variable {f g : ℝ → Series}

theorem const (F : Series) : SeriesAC (fun _ => F) := fun _ => BoundedAC.const _

theorem mul (hf : SeriesAC f) (hg : SeriesAC g) : SeriesAC (fun x => f x * g x) := by
  intro n
  simp only [coeff_mul]
  exact BoundedAC.sum _ (fun ij : ℕ × ℕ => fun x => coeff ij.1 (f x) * coeff ij.2 (g x))
    fun _ _ => (hf _).mul (hg _)

theorem sub (hf : SeriesAC f) (hg : SeriesAC g) : SeriesAC (fun x => f x - g x) := by
  intro n
  simp only [map_sub]
  exact (hf _).sub (hg _)

theorem pow (hf : SeriesAC f) (p : ℕ) : SeriesAC (fun x => f x ^ p) := by
  induction p with
  | zero => simp only [pow_zero]; exact const _
  | succ p ih => simp only [pow_succ]; exact ih.mul hf

theorem reciprocal (hf : SeriesAC f) : SeriesAC (fun x => J (f x)) := by
  intro j
  simp only [coeff_J]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    simp only [fun x => recip.eq_1 (f x) j]
    refine ((hf (j+1)).sub (BoundedAC.const _)).sub ?_
    exact BoundedAC.sum univ (fun i : Fin j => fun x =>
      recip (f x) i * coeff (j-i.val+1) (f x)) fun i _ => (ih i i.isLt).mul (hf _)

theorem inverse (hf : SeriesAC f) (h : LogFlow f) : SeriesAC (fun x => rev (f x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs := BoundedAC.sum (range n) (fun i => fun t =>
      coeff i (rev (f t)) * coeff n (f t ^ i))
      (fun i hi => (ih i (mem_range.mp hi)).mul (hf.pow i n))
    apply ((BoundedAC.const (coeff n X)).sub hs).congr
    intro t ht
    exact rev_coeff (h.normalized ht).1 (h.normalized ht).2 n

theorem initial_series (hf : SeriesAC f) (hg : SeriesAC g) (p : ℕ) :
    SeriesAC (fun t => initial (f t) (g t) p) := by
  intro n
  simp only [initial_coeff]
  exact BoundedAC.sum (range (p+1)) (fun i => fun t => coeff i (g t) * coeff n (f t ^ i))
    fun i _ => (hg i).mul (hf.pow i n)

theorem rows (hf : SeriesAC f) (hg : SeriesAC g) (p : ℕ) :
    SeriesAC (fun t => row (f t) (g t) p) := by
  by_cases hp : p = 0
  · simp only [hp,row,ite_true]
    exact const _
  intro n
  simp only [row_coeff _ _ (Nat.pos_of_ne_zero hp),remainder,pow_one]
  exact ((const _).mul ((hf.initial_series hg p).sub (const _))) _

theorem sum {ι : Type} (s : Finset ι) (u : ι → ℝ → Series) (h : ∀ i ∈ s, SeriesAC (u i)) :
    SeriesAC (fun t => ∑ i ∈ s, u i t) := by
  intro n
  simp only [map_sum]
  exact BoundedAC.sum s (fun i t => coeff n (u i t)) fun i hi => h i hi n

theorem factor_series {r : ℝ → ℕ → Series} (hr : ∀ p, SeriesAC (fun t => r t p)) (p : ℕ) :
    SeriesAC (fun t => factors (r t) p) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have he (t : ℝ) : factors (r t) p =
        C (p:ℂ) * r t p - ∑ i ∈ range p, factors (r t) i * r t (p-i) := by
      conv_lhs => rw [factors]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      exact dite_eq_left (mem_range.mp hi)
    simp only [he]
    exact ((const _).mul (hr p)).sub (sum (range p)
      (fun i t => factors (r t) i * r t (p-i))
      fun i hi => (ih i (mem_range.mp hi)).mul (hr _))

theorem reduced (hf : SeriesAC f) (h : LogFlow f) (p b : ℕ) :
    SeriesAC (reducedFactor f p b) := by
  have hs := factor_series (r := fun t => row (f t) (rev (f t))) (hf.rows (hf.inverse h)) p
  exact (((const _).sub hf.reciprocal).pow b).mul ((const _).mul hs)

end SeriesAC

def LocallyAC (f : ℝ → Series) :=
  ∀ j, ∀ x ≤ 0, AbsolutelyContinuousOnInterval (fun t => coeff j (f t)) x 0

variable {f : ℝ → Series} {p b m : ℕ} {a : Parameters} {T : ℝ → ℕ → ℝ}

theorem LogFlow.series (h : LogFlow f) (hf : LocallyAC f) : SeriesAC f := by
  intro j
  refine ⟨hf j,coeff j koebe,fun t ht => ?_⟩
  have hm := major_X.mul (h.major ht)
  rw [X_quotient (h.normalized ht).1] at hm
  exact hm j

theorem LogFlow.state_ac (h : LogFlow f) (hf : LocallyAC f) (a : Parameters) (p b j : ℕ) :
    BoundedAC (fun t => coefficients a f p b t j) := by
  simp only [coefficients,state,div_eq_mul_inv]
  exact ((h.series hf).reduced h p b j).mul (BoundedAC.const _)

/-- These are conditions solely on the weights. -/
structure WeightCurve (a : Parameters) (m : ℕ) (T : ℝ → ℕ → ℝ) : Prop where
  ac : ∀ j ≤ m+1, ∀ x ≤ 0, AbsolutelyContinuousOnInterval (fun t => T t j) x 0
  decay : ∀ j ≤ m+1, Tendsto (fun t => T t j) atBot (𝓝 0)
  terminal : ∀ j ≤ m, T 0 j + T 0 (j+1) = ((m-j:ℕ):ℝ) + 1
  steps : ∀ᵐ x ∂volume, x ≤ (0:ℝ) → Weights (T x) m ∧
    ∀ j ≤ m, HasDerivAt (fun s => T s j + T s (j+1)) (a.d j*T x j - a.e j*T x (j+1)) x

private theorem real_ac_sum {ι : Type} (s : Finset ι) (u : ι → ℝ → ℝ) {x : ℝ}
    (h : ∀ j ∈ s, AbsolutelyContinuousOnInterval (u j) x 0) :
    AbsolutelyContinuousOnInterval (fun t => ∑ j ∈ s, u j t) x 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Derive both hypotheses on the potential for each normalized state. -/
theorem WeightCurve.data {d : Parameters} (hw : WeightCurve a m T)
    (h : LogFlow f) (hf : LocallyAC f) :
    WeightData a m (coefficients d f p b) T := by
  refine ⟨?_,?_,hw.terminal,hw.steps⟩
  · intro x hx
    unfold potential
    apply real_ac_sum (range (m+1)) (fun j t => a.h j *
      ((T t j + T t (j+1)) * deficit (coefficients d f p b t j)))
    intro j hj
    have hj' := mem_range.mp hj
    have hc : AbsolutelyContinuousOnInterval (fun _ => a.h j) x 0 :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.mul (((hw.ac j (by omega) x hx).add (hw.ac (j+1) (by omega) x hx)).mul
      ((h.state_ac hf d p b j).deficit_ac hx))
  · have hterm (j : ℕ) (hj : j ∈ range (m+1)) :
        Tendsto (fun t => a.h j * ((T t j + T t (j+1)) * deficit (coefficients d f p b t j)))
          atBot (𝓝 0) := by
      have hj' := mem_range.mp hj
      have hd := (hw.decay j (by omega)).add (hw.decay (j+1) (by omega))
      rw [zero_add] at hd
      have ht := hd.zero_mul_isBoundedUnder_le (g := fun t => deficit (coefficients d f p b t j))
        (h.state_ac hf d p b j).deficit_bounded
      simpa only [mul_zero] using ht.const_mul (a.h j)
    unfold potential
    simpa only [sum_const_zero] using tendsto_finsetSum (range (m+1)) hterm

theorem LocallyAC.regular (h : LocallyAC f) :
    ∀ᵐ t ∂volume, t ≤ (0:ℝ) → Regular f t := by
  have ha : ∀ᵐ t ∂volume, ∀ j n : ℕ, t ∈ Set.uIcc (-(n:ℝ)) 0 →
      DifferentiableAt ℝ (fun y => coeff j (f y)) t :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
      (h j _ (by simp)).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ha] with t ht ht0 j
  obtain ⟨n,hn⟩ := exists_nat_gt (-t)
  exact ht j n (by rw [Set.uIcc_of_le (by simp : -(n:ℝ) ≤ 0)]; exact ⟨by linarith,ht0⟩)

theorem LocallyAC.flow (h : LocallyAC f)
    (ha : ∀ t ≤ 0, ∃ G d, Approximates G d (f t))
    (hr : ∀ t ≤ 0, ∃ c e, c^2 = quotient (f t) ∧ Root.Hyp c e (coeff 2 (f t) / 2))
    (hd : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t f = (1+C l*X)*f t) :
    LogFlow f := by
  refine ⟨ha,hr,?_⟩
  filter_upwards [h.regular,hd] with t ht he h0
  exact ⟨ht h0,he h0⟩

theorem LogFlow.weight_inputs (h : LogFlow f) (hf : LocallyAC f)
    (hd : ∀ p (hp : 0 < p) m, ∃ T, WeightCurve (scaledData hp) m T)
    (hr : ∀ p (hp : 3 ≤ p) m, Window p m → ∃ T, WeightCurve (data hp) m T) :
    WeightInputs f := by
  constructor
  · intro p hp m
    obtain ⟨T,hw⟩ := hd p hp m
    exact ⟨T,hw.data h hf⟩
  · intro p hp m hm
    obtain ⟨T,hw⟩ := hr p hp m hm
    exact ⟨T,hw.data h hf⟩

/-- Conditional polynomial estimate requiring no assumptions on the potential itself. -/
theorem LocallyAC.polynomial {P n : ℕ} (hf : LocallyAC f)
    (ha : ∀ t ≤ 0, ∃ G d, Approximates G d (f t))
    (hr : ∀ t ≤ 0, ∃ c e, c^2 = quotient (f t) ∧ Root.Hyp c e (coeff 2 (f t) / 2))
    (hpde : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t f = (1+C l*X)*f t)
    (hd : ∀ p (hp : 0 < p) m, ∃ T, WeightCurve (scaledData hp) m T)
    (hw : ∀ p (hp : 3 ≤ p) m, Window p m → ∃ T, WeightCurve (data hp) m T)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖coeff j (row (f 0) (rev (f 0)) p)‖ ≤ coeff j (target p))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (f 0))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (f 0))‖ := by
  have h := hf.flow ha hr hpde
  exact h.polynomial (h.weight_inputs hf hd hw) ho q hq hn

end
end Grinshpan.Flow.Generating

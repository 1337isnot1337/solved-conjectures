module

public import Conjectures.PereiraPloskerTrumping.Smoothing
public import Conjectures.PereiraPloskerTrumping.Majorization

/-! # The exact criterion for countable catalysts -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {ι κ J : Type*}

/-! ### Combining translates -/

lemma combo_summable {a : J → ℝ} (ha : Summable fun j => |a j|) {D : ℕ → ℝ} (hD : ∀ n, 0 ≤ D n)
    (hDs : Summable D) : Summable fun p : ℕ × J => |D p.1 * a p.2| := by
  have := hDs.mul_of_nonneg ha hD (fun j => abs_nonneg _)
  refine this.congr fun p => ?_
  rw [abs_mul, abs_of_nonneg (hD _)]

/-- Positivity of the combined cumulative sum passes to the smoothed one. -/
lemma combo_nonneg [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|) {D : ℕ → ℝ}
    (hD : ∀ n, 0 ≤ D n) (hDs : Summable D) (δ : ℝ)
    (h : ∀ t, 0 ≤ ∑' n, D n * cum a lam (t - n * δ)) (t : ℝ) :
    0 ≤ ∑' n, D n * hh a lam (t - n * δ) := by
  have hs := combo_summable ha hD hDs
  have h1 := hh_nonneg hs (fun p => lam p.2 + p.1 * δ) (fun t => ?_) t
  · refine h1.trans_eq ?_
    unfold hh
    rw [(summable_hh hs _ t).tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only
    rw [mul_assoc, show lam j + n * δ - t = lam j - (t - n * δ) by ring]
  · refine (h t).trans_eq ?_
    unfold cum
    rw [(summable_ite hs _).tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only
    simp only [le_sub_iff_add_le]
    split_ifs <;> simp

/-! ### Grouping entries by value -/

/-- The multiplicity of a positive value. -/
noncomputable def mult (v : ι → ℝ) (p : ℝ) : ℝ := if 0 < p then (Nat.card {i // v i = p} : ℝ) else 0

/-- Equality of the multisets of positive entries. -/
def SamePositive (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  ∀ p > 0, Nat.card {i // x i = p} = Nat.card {j // y j = p}

lemma mult_nonneg (v : ι → ℝ) (p : ℝ) : 0 ≤ mult v p := by unfold mult; split_ifs <;> positivity

lemma finite_fiber {v : ι → ℝ} (hs : Summable v) {p : ℝ} (hp : 0 < p) : Finite {i // v i = p} := by
  have : {i | ¬ v i < p}.Finite :=
    Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hp))
  exact this.subset fun i (hi : v i = p) => by simp [hi]

lemma fiber_hasSum {v : ι → ℝ} (h0 : ∀ i, 0 ≤ v i) (hs : Summable v) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf : Summable fun i => f (v i)) :
    HasSum (fun p : ℝ => mult v p * f p) (∑' i, f (v i)) := by
  have h := ((Equiv.sigmaFiberEquiv v).hasSum_iff (f := fun i => f (v i))).2 hf.hasSum
  refine h.sigma fun p => ?_
  have e : ∀ c : {i // v i = p}, ((fun i => f (v i)) ∘ (Equiv.sigmaFiberEquiv v)) ⟨p, c⟩ = f p :=
    fun c => by simp [Equiv.sigmaFiberEquiv, c.2]
  simp only [e]
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have : IsEmpty {i // v i = p} := ⟨fun c => by linarith [h0 c.1, c.2]⟩
    simp [mult, not_lt.2 hp.le]
  · subst hp; simp [hf0]
  · have := finite_fiber hs hp
    have := Fintype.ofFinite {i // v i = p}
    have := hasSum_fintype (fun _ : {i // v i = p} => f p)
    simpa [mult, hp] using this

/-- Positive values at which the multiplicities differ. -/
abbrev Diff (x : ι → ℝ) (y : κ → ℝ) : Type := {p : ℝ // 0 < p ∧ mult y p ≠ mult x p}

/-- The mass of the signed measure at a value. -/
noncomputable def mass (x : ι → ℝ) (y : κ → ℝ) (w : Diff x y) : ℝ :=
  w.1 * (mult y w.1 - mult x w.1)

/-- The exponent of a value. -/
noncomputable def expo (x : ι → ℝ) (y : κ → ℝ) (w : Diff x y) : ℝ := -Real.log w.1

section
variable {x : ι → ℝ} {y : κ → ℝ}

lemma diff_hasSum (hx : IsProb x) (hy : IsProb y) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hfx : Summable fun i => f (x i)) (hfy : Summable fun i => f (y i)) :
    HasSum (fun w : Diff x y => (mult y w.1 - mult x w.1) * f w.1)
      (∑' i, f (y i) - ∑' i, f (x i)) := by
  have h := (fiber_hasSum hy.1 hy.2.summable f hf0 hfy).sub
    (fiber_hasSum hx.1 hx.2.summable f hf0 hfx)
  have h2 := (hasSum_subtype_iff_of_support_subset
    (f := fun p => mult y p * f p - mult x p * f p) (s := {p : ℝ | 0 < p ∧ mult y p ≠ mult x p})
    (a := ∑' i, f (y i) - ∑' i, f (x i)) ?_).2 h
  · refine h2.congr_fun fun w => ?_
    simp only [Function.comp_apply]; ring
  · intro p hp
    rw [Function.mem_support] at hp
    refine ⟨?_, ?_⟩
    · by_contra h; exact hp (by simp [mult, h])
    · intro h; exact hp (by rw [h, sub_self])

lemma diff_abs_summable (hx : IsProb x) (hy : IsProb y) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hfx : Summable fun i => f (x i)) (hfy : Summable fun i => f (y i))
    (hpos : ∀ w : Diff x y, 0 ≤ f w.1) :
    Summable fun w : Diff x y => |mult y w.1 - mult x w.1| * f w.1 := by
  have h := ((fiber_hasSum hy.1 hy.2.summable f hf0 hfy).summable.add
    (fiber_hasSum hx.1 hx.2.summable f hf0 hfx).summable).subtype
      {p : ℝ | 0 < p ∧ mult y p ≠ mult x p}
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (abs_nonneg _) (hpos w)) (fun w => ?_) h
  simp only [Function.comp_apply]
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hpos w)
  rw [abs_le]
  constructor <;> linarith [mult_nonneg x w.1, mult_nonneg y w.1]

lemma mass_summable (hx : IsProb x) (hy : IsProb y) : Summable fun w => |mass x y w| := by
  refine (diff_abs_summable hx hy id rfl hx.2.summable hy.2.summable fun w => w.2.1.le).congr
    fun w => ?_
  rw [mass, abs_mul, abs_of_pos w.2.1, mul_comm]; rfl

lemma mult_eq_zero_of_gt_one {v : ι → ℝ} (h : IsProb v) {p : ℝ} (hp : 1 < p) : mult v p = 0 := by
  have : IsEmpty {i // v i = p} := ⟨fun c => by linarith [h.le_one c.1, c.2]⟩
  simp [mult]

lemma diff_le_one (hx : IsProb x) (hy : IsProb y) (w : Diff x y) : w.1 ≤ 1 := by
  by_contra h
  push Not at h
  exact w.2.2 (by rw [mult_eq_zero_of_gt_one hx h, mult_eq_zero_of_gt_one hy h])

lemma expo_nonneg (hx : IsProb x) (hy : IsProb y) (w : Diff x y) : 0 ≤ expo x y w :=
  neg_nonneg.2 (Real.log_nonpos w.2.1.le (diff_le_one hx hy w))

lemma countable_diff (hx : IsProb x) (hy : IsProb y) : Countable (Diff x y) := by
  have h := (mass_summable hx hy).countable_support
  rw [show Function.support (fun w => |mass x y w|) = univ from ?_] at h
  · exact countable_univ_iff.1 h
  · refine eq_univ_of_forall fun w => ?_
    rw [Function.mem_support, abs_ne_zero]
    exact mul_ne_zero w.2.1.ne' (sub_ne_zero.2 w.2.2)

lemma mass_sum (hx : IsProb x) (hy : IsProb y) : ∑' w, mass x y w = 0 := by
  have h := diff_hasSum hx hy id rfl hx.2.summable hy.2.summable
  simp only [id, hx.2.tsum_eq, hy.2.tsum_eq, sub_self] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun w => by rw [mass, mul_comm]

lemma mass_transform (hx : IsProb x) (hy : IsProb y) {u : ℝ} (hu : 0 < u) :
    ∑' w, mass x y w * Real.exp (-u * expo x y w) = powerSum y (1 + u) - powerSum x (1 + u) := by
  have h := diff_hasSum hx hy (fun p => p ^ (1 + u)) (Real.zero_rpow (by linarith))
    (hx.summable_rpow (by linarith)) (hy.summable_rpow (by linarith))
  unfold powerSum
  rw [← h.tsum_eq]
  refine tsum_congr fun w => ?_
  rw [mass, expo, Real.rpow_add w.2.1, Real.rpow_one, Real.rpow_def_of_pos w.2.1]
  rw [show -u * -Real.log w.1 = Real.log w.1 * u by ring]; ring

lemma mass_moment (hx : IsProb x) (hy : IsProb y) (hHx : FiniteEntropy x) (hHy : FiniteEntropy y) :
    (Summable fun w => |mass x y w| * expo x y w) ∧
      ∑' w, mass x y w * expo x y w = entropy y - entropy x := by
  constructor
  · refine (diff_abs_summable hx hy Real.negMulLog Real.negMulLog_zero hHx hHy fun w =>
      Real.negMulLog_nonneg w.2.1.le (diff_le_one hx hy w)).congr fun w => ?_
    rw [mass, abs_mul, abs_of_pos w.2.1, Real.negMulLog, expo]; ring
  · have h := diff_hasSum hx hy Real.negMulLog Real.negMulLog_zero hHx hHy
    unfold entropy
    rw [← h.tsum_eq]
    refine tsum_congr fun w => ?_
    rw [mass, Real.negMulLog, expo]; ring

lemma le_abs_mass (w : Diff x y) : w.1 ≤ |mass x y w| := by
  have hp := w.2.1
  have hne := w.2.2
  rw [mass, abs_mul, abs_of_pos hp]
  refine le_mul_of_one_le_right hp.le ?_
  simp only [mult, hp, ite_true] at hne ⊢
  have hn : (Nat.card {i // y i = w.1} : ℤ) - Nat.card {i // x i = w.1} ≠ 0 := by
    intro h; exact hne (by exact_mod_cast sub_eq_zero.1 h)
  have := Int.one_le_abs hn
  exact_mod_cast this

lemma diff_finite (hx : IsProb x) (hy : IsProb y) {q : ℝ} (hq : 0 < q) :
    {w : Diff x y | q ≤ w.1}.Finite := by
  have h := (mass_summable hx hy).tendsto_cofinite_zero.eventually (gt_mem_nhds hq)
  refine (Filter.eventually_cofinite.1 h).subset fun w hw => ?_
  exact not_lt.2 (le_trans hw (le_abs_mass w))

lemma exists_dominant (hx : IsProb x) (hy : IsProb y) (hne : ¬ SamePositive x y) :
    ∃ (w₀ : Diff x y) (η : ℝ), 0 < η ∧ ∀ w, w ≠ w₀ → expo x y w₀ + η ≤ expo x y w := by
  obtain ⟨w₁⟩ : Nonempty (Diff x y) := by
    unfold SamePositive at hne
    push Not at hne
    obtain ⟨p, hp, h⟩ := hne
    exact ⟨⟨p, hp, by simp only [mult, hp, ite_true]; exact_mod_cast h.symm⟩⟩
  obtain ⟨w₀, h0, hmax⟩ := Set.exists_max_image _ (fun w : Diff x y => w.1)
    (diff_finite hx hy w₁.2.1) ⟨w₁, le_refl w₁.1⟩
  have hw0 : ∀ w : Diff x y, w.1 ≤ w₀.1 := fun w => by
    rcases le_total w₁.1 w.1 with h | h
    · exact hmax w h
    · exact h.trans h0
  have hp0 := w₀.2.1
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q > 0, q < w₀.1 ∧ ∀ w, w ≠ w₀ → w.1 ≤ q := by
    have hfin : {w : Diff x y | w₀.1 / 2 ≤ w.1 ∧ w ≠ w₀}.Finite :=
      (diff_finite hx hy (half_pos hp0)).subset fun w hw => hw.1
    rcases eq_empty_or_nonempty {w : Diff x y | w₀.1 / 2 ≤ w.1 ∧ w ≠ w₀} with he | hn
    · refine ⟨w₀.1 / 2, half_pos hp0, half_lt_self hp0, fun w hw => ?_⟩
      by_contra h
      have : w ∈ {w : Diff x y | w₀.1 / 2 ≤ w.1 ∧ w ≠ w₀} := ⟨(not_le.1 h).le, hw⟩
      rw [he] at this; exact this
    · obtain ⟨w₂, h2, h2m⟩ := Set.exists_max_image _ (fun w : Diff x y => w.1) hfin hn
      refine ⟨w₂.1, w₂.2.1, lt_of_le_of_ne (hw0 _) fun h => h2.2 (Subtype.ext h), fun w hw => ?_⟩
      rcases le_total (w₀.1 / 2) w.1 with h | h
      · exact h2m w ⟨h, hw⟩
      · exact h.trans h2.1
  refine ⟨w₀, Real.log w₀.1 - Real.log q, sub_pos.2 (Real.log_lt_log hq0 hq1), fun w hw => ?_⟩
  have := Real.log_le_log w.2.1 (hq w hw)
  simp only [expo]; linarith

lemma mass_ne_zero (w : Diff x y) : mass x y w ≠ 0 :=
  mul_ne_zero w.2.1.ne' (sub_ne_zero.2 w.2.2)

end

end PereiraPloskerTrumping

import Conjectures.ErdosNathansonSimultaneousOrders.Basic
import Conjectures.ErdosNathansonSimultaneousOrders.Prob
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# A sparse Sidon set with many disjoint representations (`w ≥ 4`)

Each positive integer `x` is included in the random set independently with probability
`x ^ (α - 1)`.
-/

namespace ErdosNathansonSimultaneousOrders

open MeasureTheory Filter Finset
open scoped ENNReal

/-! ### Elementary estimates -/

lemma rpow_step {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (n : ℕ) :
    β * ((n : ℝ) + 1) ^ (β - 1) ≤ ((n : ℝ) + 1) ^ β - (n : ℝ) ^ β := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := β)
    (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hx]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith) h0.le h1
  have h2 : (1 : ℝ) + -(1 / ((n : ℝ) + 1)) = n / (n + 1) := by field_simp; ring
  rw [h2, Real.div_rpow (Nat.cast_nonneg n) hx.le, div_le_iff₀ (by positivity)] at h
  rw [Real.rpow_sub_one hx.ne']
  have h3 : (1 + β * -(1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ β =
      ((n : ℝ) + 1) ^ β - β * (((n : ℝ) + 1) ^ β / (n + 1)) := by ring
  linarith [h, h3]

/-- `∑_{x ≤ X} x ^ (β - 1) ≤ X ^ β / β`. -/
lemma sum_rpow_le {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (X : ℕ) :
    ∑ x ∈ range (X + 1), (x : ℝ) ^ (β - 1) ≤ (X : ℝ) ^ β / β := by
  rw [le_div_iff₀ h0]
  induction X with
  | zero => simp [Real.zero_rpow h0.ne', Real.zero_rpow (show β - 1 ≠ 0 by linarith)]
  | succ n ih =>
    rw [sum_range_succ, add_mul, mul_comm (((n + 1 : ℕ) : ℝ) ^ (β - 1))]
    have := rpow_step h0 h1.le n
    push_cast
    linarith

lemma eventually_two_log_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.log n ≤ c * (n : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).def (c := c / 2) (by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h'] with n hn
  obtain ⟨hn, h1⟩ := hn
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
  linarith

lemma summable_exp_neg_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(c * (n : ℝ) ^ a)) ≤ 1 / (n : ℝ) ^ 2 := by
  filter_upwards [eventually_two_log_le hc ha, eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  rw [one_div, ← Real.exp_log (pow_pos h0' 2), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
  push_cast
  linarith

/-! ### The random set -/

/-- The product of independent coins with bias `x ^ (α - 1)` at `x`. -/
noncomputable def resμ (α : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun x : ℕ => coin ((x : ℝ) ^ (α - 1))

instance (α : ℝ) : IsProbabilityMeasure (resμ α) := by unfold resμ; infer_instance

lemma bias_nonneg (α : ℝ) (x : ℕ) : 0 ≤ (x : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg x) _

lemma bias_le_one {α : ℝ} (hα : α < 1) (x : ℕ) : (x : ℝ) ^ (α - 1) ≤ 1 := by
  rcases Nat.eq_zero_or_pos x with h | h
  · simp [h, Real.zero_rpow (show α - 1 ≠ 0 by linarith)]
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by linarith)

/-- All members of `T` belong to the random set. -/
def inc (T : Finset ℕ) : Set (ℕ → Bool) := {ω | ∀ x ∈ T, ω x = true}

lemma depends_inc (T : Finset ℕ) : Depends (inc T) T := depends_coins T fun _ => true

lemma measurableSet_inc (T : Finset ℕ) : MeasurableSet (inc T) := (depends_inc T).measurableSet

lemma resμ_inc {α : ℝ} (hα : α < 1) (T : Finset ℕ) :
    resμ α (inc T) = ENNReal.ofReal (∏ x ∈ T, (x : ℝ) ^ (α - 1)) := by
  rw [resμ, inc, measure_coins _ T fun _ => true,
    ENNReal.ofReal_prod_of_nonneg (fun x _ => bias_nonneg α x)]
  exact prod_congr rfl fun x _ => coin_true (bias_nonneg α x) (bias_le_one hα x)

/-- The random set of positive integers. -/
def randSet (ω : ℕ → Bool) : Set ℕ := {x | 0 < x ∧ ω x = true}

lemma ae_growth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∀ᵐ ω ∂resμ α, ∃ C : ℝ, ∀ X : ℕ, ((randSet ω ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ α := by
  classical
  have hbad : ∀ X : ℕ, (resμ α).real {ω | 2 * ((X : ℝ) ^ α / α) ≤
      ((range (X + 1)).filter fun x => ω x = true).card} ≤
      Real.exp (-((X : ℝ) ^ α / α / 4)) := fun X =>
    measure_many_coins_le _ (bias_nonneg α) (bias_le_one h1) _ _ (sum_rpow_le h0 h1 X)
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  have h := ae_eventually_notMem_of_le (μ := resμ α) (fun X => {ω | 2 * ((X : ℝ) ^ α / α) ≤
      ((range (X + 1)).filter fun x => ω x = true).card}) _ hsum (by
    filter_upwards [summable_exp_neg_rpow (c := 1 / (4 * α)) (by positivity) h0] with X hX
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hbad X).trans (le_of_eq_of_le ?_ hX))
    congr 1; ring)
  filter_upwards [h] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  have hcard : ∀ X : ℕ, (randSet ω ∩ Set.Iic X).ncard ≤
      ((range (X + 1)).filter fun x => ω x = true).card := by
    intro X
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ?_) (finite_toSet _)
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨Nat.lt_succ_of_le hx.2, hx.1.2⟩
  refine ⟨max (2 / α) (N + 1), fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · have : randSet ω ∩ Set.Iic 0 = ∅ := by
      ext x
      simp only [randSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and]
      omega
    simp [this, Real.zero_rpow h0.ne']
  have hXα : 1 ≤ (X : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hX) h0.le
  rcases le_or_gt N X with hNX | hNX
  · have := hN X hNX
    simp only [not_le] at this
    calc ((randSet ω ∩ Set.Iic X).ncard : ℝ) ≤ 2 * ((X : ℝ) ^ α / α) :=
          le_trans (by exact_mod_cast hcard X) this.le
      _ = 2 / α * (X : ℝ) ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h2 : (randSet ω ∩ Set.Iic X).ncard ≤ N + 1 := by
      refine (hcard X).trans ((card_filter_le _ _).trans ?_)
      rw [card_range]; omega
    calc ((randSet ω ∩ Set.Iic X).ncard : ℝ) ≤ ((N : ℝ) + 1) * 1 := by
          rw [mul_one]; exact_mod_cast h2
      _ ≤ _ := mul_le_mul (le_max_right _ _) hXα zero_le_one
          (le_trans (by positivity) (le_max_right _ _))

/-! ### Sparse linear forms -/

/-- Solutions of `∑ cᵢ xᵢ = t` in distinct positive integers. -/
def Sol {j : ℕ} (c : Fin j → ℤ) (t : ℤ) : Type :=
  {x : Fin j → ℕ // Function.Injective x ∧ (∀ i, 0 < x i) ∧ ∑ i, c i * (x i : ℤ) = t}

instance {j : ℕ} (c : Fin j → ℤ) (t : ℤ) : Countable (Sol c t) := Subtype.countable

def Sol.supp {j : ℕ} {c : Fin j → ℤ} {t : ℤ} (s : Sol c t) : Finset ℕ := univ.image s.1

lemma sol_weight_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {n : ℕ} (c : Fin (n + 1) → ℤ)
    (hc : ∀ i, c i ≠ 0) (t : ℤ) (i0 : Fin (n + 1)) (k : ℕ) (F : Finset (Sol c t))
    (hF : ∀ s ∈ F, (∀ i, s.1 i ≤ s.1 i0) ∧ Nat.log 2 (s.1 i0) = k) :
    ∑ s ∈ F, ∏ i, (s.1 i : ℝ) ^ (α - 1) ≤
      ((2 : ℝ) ^ k) ^ (α - 1) * (((2 : ℝ) ^ (k + 1)) ^ α / α) ^ n := by
  classical
  have hrange : ∀ s ∈ F, 2 ^ k ≤ s.1 i0 ∧ s.1 i0 < 2 ^ (k + 1) := by
    intro s hs
    have := (hF s hs).2
    rw [← this]
    exact ⟨Nat.pow_log_le_self 2 (s.2.2.1 i0).ne', Nat.lt_pow_succ_log_self one_lt_two _⟩
  set g : Sol c t → (Fin n → ℕ) := fun s => s.1 ∘ i0.succAbove with hg
  have hinj : Set.InjOn g F := by
    intro s _ s' _ h
    apply Subtype.ext
    have hoff : ∀ i : Fin n, s.1 (i0.succAbove i) = s'.1 (i0.succAbove i) := fun i => congrFun h i
    have h0' : s.1 i0 = s'.1 i0 := by
      have e := s.2.2.2.trans s'.2.2.2.symm
      rw [Fin.sum_univ_succAbove _ i0, Fin.sum_univ_succAbove _ i0] at e
      simp only [hoff, add_left_inj] at e
      exact_mod_cast mul_left_cancel₀ (hc i0) e
    funext i
    rcases Fin.eq_self_or_eq_succAbove i0 i with rfl | ⟨l, rfl⟩
    exacts [h0', hoff l]
  have hterm : ∀ s ∈ F, ∏ i, (s.1 i : ℝ) ^ (α - 1) ≤
      ((2 : ℝ) ^ k) ^ (α - 1) * ∏ i, (g s i : ℝ) ^ (α - 1) := by
    intro s hs
    rw [Fin.prod_univ_succAbove _ i0]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => bias_nonneg _ _)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (hrange s hs).1)
      (by linarith)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  rw [← sum_image (f := fun y : Fin n → ℕ => ∏ i, (y i : ℝ) ^ (α - 1)) hinj]
  have hsub : F.image g ⊆ Fintype.piFinset fun _ : Fin n => range (2 ^ (k + 1) + 1) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    refine Fintype.mem_piFinset.2 fun i => mem_range.2 ?_
    exact Nat.lt_succ_of_le (((hF s hs).1 _).trans (hrange s hs).2.le)
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => prod_nonneg fun _ _ => bias_nonneg _ _)).trans ?_
  rw [sum_prod_piFinset (range (2 ^ (k + 1) + 1)) fun _ x => (x : ℝ) ^ (α - 1), prod_const,
    card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => bias_nonneg _ _) ?_ n
  have := sum_rpow_le h0 h1 (2 ^ (k + 1))
  push_cast at this
  exact this

/-- The expected number of solutions of a short linear form. -/
lemma sol_expect {α : ℝ} (h0 : 0 < α) {j : ℕ} (hj : 0 < j) (hjα : (j : ℝ) * α < 1)
    (c : Fin j → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℤ, ∀ F : Finset (Sol c t),
      ∑ s ∈ F, ∏ i, (s.1 i : ℝ) ^ (α - 1) ≤ C * (1 + |(t : ℝ)|) ^ ((j : ℝ) * α - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h1 : α < 1 := by
    have : α ≤ ((n + 1 : ℕ) : ℝ) * α :=
      le_mul_of_one_le_left h0.le (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    linarith
  set γ : ℝ := ((n + 1 : ℕ) : ℝ) * α - 1 with hγ
  have hγ0 : γ < 0 := by linarith
  set r : ℝ := (2 : ℝ) ^ γ with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hγ0
  set B : ℝ := 1 + ∑ i, |(c i : ℝ)| with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  set K : ℝ := ((2 : ℝ) ^ α / α) ^ n with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨(n + 1 : ℕ) * K * (4 * B) ^ (-γ) / (1 - r), ?_, fun t F => ?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0)
      (Real.rpow_nonneg (by positivity) _)) (by linarith)
  -- the dyadic bound
  have hdy : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ (α - 1) * (((2 : ℝ) ^ (k + 1)) ^ α / α) ^ n =
      K * r ^ k := by
    intro k
    have e1 : ((2 : ℝ) ^ (k + 1)) ^ α = ((2 : ℝ) ^ α) ^ k * 2 ^ α := by
      rw [← Real.rpow_natCast_mul zero_le_two, mul_comm, Real.rpow_mul_natCast zero_le_two,
        pow_succ]
    have e2 : ((2 : ℝ) ^ k) ^ (α - 1) = ((2 : ℝ) ^ (α - 1)) ^ k := by
      rw [← Real.rpow_natCast_mul zero_le_two, mul_comm, Real.rpow_mul_natCast zero_le_two]
    have e3 : r = (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ α) ^ n := by
      rw [hr, ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, hγ]
      congr 1; push_cast; ring
    rw [e1, e2, hK, e3, mul_div_assoc, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n k]
    ring
  set T : ℝ := 1 + |(t : ℝ)| with hT
  have hT1 : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hex : ∀ s : Sol c t, ∃ i0, ∀ i, s.1 i ≤ s.1 i0 := fun s => by
    obtain ⟨i0, -, h⟩ := exists_max_image univ s.1 univ_nonempty
    exact ⟨i0, fun i => h i (mem_univ _)⟩
  choose top htop using hex
  set lv : Sol c t → ℕ := fun s => Nat.log 2 (s.1 (top s)) with hlv
  -- every level satisfies `T ≤ 4 B 2 ^ k`
  have hlevel : ∀ s : Sol c t, T ≤ 4 * B * 2 ^ lv s := by
    intro s
    have hlt : s.1 (top s) < 2 ^ (lv s + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have ht : |(t : ℝ)| ≤ B * (2 ^ (lv s + 1)) := by
      have e : (t : ℝ) = ∑ i, (c i : ℝ) * (s.1 i : ℝ) := by exact_mod_cast s.2.2.2.symm
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i, |(c i : ℝ) * (s.1 i : ℝ)| ≤ |(c i : ℝ)| * 2 ^ (lv s + 1) := by
        intro i
        rw [abs_mul, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact_mod_cast ((htop s i).trans hlt.le)
      refine (sum_le_sum fun i _ => this i).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by positivity)
    have h2 : (1 : ℝ) ≤ 2 ^ lv s := one_le_pow₀ one_le_two
    rw [pow_succ] at ht
    have : 1 ≤ B * 2 ^ lv s := one_le_mul_of_one_le_of_one_le hB1 h2
    rw [hT]; nlinarith
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [sum_empty]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0)
      (Real.rpow_nonneg (by positivity) _)) (by linarith)) (Real.rpow_nonneg (by positivity) _)
  have hne : (F.image lv).Nonempty := hFne.image _
  set k0 := (F.image lv).min' hne with hk0
  set k1 := (F.image lv).max' hne with hk1
  have hk0T : T ≤ 4 * B * 2 ^ k0 := by
    obtain ⟨s, -, hs⟩ := mem_image.1 (min'_mem _ hne)
    rw [hk0, ← hs]; exact hlevel s
  have hmaps : ∀ s ∈ F, (top s, lv s) ∈ (univ : Finset (Fin (n + 1))) ×ˢ Ico k0 (k1 + 1) := by
    intro s hs
    have h := mem_image_of_mem lv hs
    exact mem_product.2 ⟨mem_univ _, mem_Ico.2 ⟨min'_le _ _ h, Nat.lt_succ_of_le (le_max' _ _ h)⟩⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  have hfib : ∀ i0 : Fin (n + 1), ∀ k : ℕ,
      ∑ s ∈ F with (top s, lv s) = (i0, k), ∏ i, (s.1 i : ℝ) ^ (α - 1) ≤ K * r ^ k := by
    intro i0 k
    rw [← hdy k]
    refine sol_weight_le h0 h1 c hc t i0 k _ fun s hs => ?_
    obtain ⟨-, he⟩ := mem_filter.1 hs
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    subst e1
    exact ⟨htop s, e2⟩
  have hgeom : ∑ k ∈ Ico k0 (k1 + 1), K * r ^ k ≤ K * (r ^ k0 / (1 - r)) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0.le hr1) hK0
  have hrk : r ^ k0 ≤ (4 * B) ^ (-γ) * T ^ γ := by
    have h4B : 0 < 4 * B := by positivity
    have h3 : T / (4 * B) ≤ 2 ^ k0 := by
      rw [div_le_iff₀ h4B, mul_comm]; exact hk0T
    have h4 := Real.rpow_le_rpow_of_nonpos (by positivity) h3 hγ0.le
    have h5 : ((2 : ℝ) ^ k0) ^ γ = r ^ k0 := by
      rw [hr, ← Real.rpow_natCast_mul zero_le_two, mul_comm, Real.rpow_mul_natCast zero_le_two]
    rw [h5, Real.div_rpow (by positivity) h4B.le] at h4
    rw [Real.rpow_neg h4B.le, inv_mul_eq_div]
    exact h4
  calc _ ≤ ∑ _i0 : Fin (n + 1), ∑ k ∈ Ico k0 (k1 + 1), K * r ^ k :=
        sum_le_sum fun i0 _ => sum_le_sum fun k _ => hfib i0 k
    _ ≤ (n + 1 : ℕ) * (K * ((4 * B) ^ (-γ) * T ^ γ / (1 - r))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left (hgeom.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hrk (by linarith)) hK0
    _ = _ := by ring

lemma resμ_sol {α : ℝ} (h1 : α < 1) {j : ℕ} {c : Fin j → ℤ} {t : ℤ} (s : Sol c t) :
    resμ α (inc s.supp) = ENNReal.ofReal (∏ i, (s.1 i : ℝ) ^ (α - 1)) := by
  rw [resμ_inc h1, Sol.supp, prod_image s.2.1.injOn]

lemma sol_tsum {α : ℝ} (h0 : 0 < α) {j : ℕ} (hj : 0 < j) (hjα : (j : ℝ) * α < 1)
    (c : Fin j → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℤ, ∑' s : Sol c t, resμ α (inc s.supp) ≤
      ENNReal.ofReal (C * (1 + |(t : ℝ)|) ^ ((j : ℝ) * α - 1)) := by
  have h1 : α < 1 := lt_of_le_of_lt (le_mul_of_one_le_left h0.le (by exact_mod_cast hj)) hjα
  obtain ⟨C, hC, h⟩ := sol_expect h0 hj hjα c hc
  refine ⟨C, hC, fun t => ENNReal.summable.tsum_le_of_sum_le fun F => ?_⟩
  simp only [resμ_sol h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => prod_nonneg fun _ _ => bias_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (h t F)

/-- Almost surely there are uniformly boundedly many disjoint solutions. -/
lemma ae_disjoint_bound {α : ℝ} (h0 : 0 < α) {j : ℕ} (hj : 0 < j) (hjα : (j : ℝ) * α < 1)
    (c : Fin j → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∀ᵐ ω ∂resμ α, ∃ k : ℕ, ∀ t : ℤ, ¬ ∃ f : Fin k → Sol c t,
      Pairwise (fun a b => Disjoint (f a).supp (f b).supp) ∧ ∀ a, ω ∈ inc (f a).supp := by
  classical
  have h1 : α < 1 := lt_of_le_of_lt (le_mul_of_one_le_left h0.le (by exact_mod_cast hj)) hjα
  obtain ⟨C, hC, hsum⟩ := sol_tsum h0 hj hjα c hc
  set η : ℝ := 1 - (j : ℝ) * α with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / η)
  have hkη : 2 < (k : ℝ) * η := (div_lt_iff₀ hη0).1 hk
  let bad : ℤ → Set (ℕ → Bool) := fun t => {ω | ∃ f : Fin k → Sol c t,
    Pairwise (fun a b => Disjoint (f a).supp (f b).supp) ∧ ∀ a, ω ∈ inc (f a).supp}
  have hbad : ∀ t : ℤ, resμ α (bad t) ≤
      ENNReal.ofReal (C ^ k * (1 + |(t : ℝ)|) ^ (-((k : ℝ) * η))) := by
    intro t
    have := measure_disjoint_le (fun x : ℕ => coin ((x : ℝ) ^ (α - 1)))
      (fun s : Sol c t => inc s.supp) (fun s => s.supp) (fun s => depends_inc _) k
    refine this.trans ((pow_le_pow_left₀ zero_le (hsum t) k).trans_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    congr 3
    rw [hη]; ring
  have htotal : (∑' t : ℤ, resμ α (bad t)) ≠ ∞ := by
    have hs : Summable fun n : ℕ => C ^ k * (1 + (n : ℝ)) ^ (-((k : ℝ) * η)) := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2
        (Real.summable_nat_rpow.2 (by linarith : -((k : ℝ) * η) < -1))
      refine this.congr fun n => ?_
      push_cast
      rw [add_comm]
    have hsZ : Summable fun t : ℤ => C ^ k * (1 + |(t : ℝ)|) ^ (-((k : ℝ) * η)) := by
      refine Summable.of_nat_of_neg (hs.congr fun n => ?_) (hs.congr fun n => ?_)
      · simp
      · simp
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hsZ]
    exact ENNReal.ofReal_ne_top
  have hbadfin := ae_finite_setOfPred_mem htotal
  have hsolfin : ∀ᵐ ω ∂resμ α, ∀ t : ℤ, {s : Sol c t | ω ∈ inc s.supp}.Finite :=
    ae_all_iff.2 fun t => ae_finite_setOfPred_mem
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum t))
  filter_upwards [hbadfin, hsolfin] with ω hω hsol
  have hcard : ∀ t : ℤ, (hsol t).toFinset.card < (hsol t).toFinset.card + 1 := fun t =>
    Nat.lt_succ_self _
  refine ⟨k + hω.toFinset.sup (fun t => (hsol t).toFinset.card + 1), fun t ⟨f, hfd, hf⟩ => ?_⟩
  by_cases ht : ω ∈ bad t
  · have hle : (hsol t).toFinset.card + 1 ≤
        hω.toFinset.sup (fun t => (hsol t).toFinset.card + 1) :=
      Finset.le_sup (f := fun t => (hsol t).toFinset.card + 1) (hω.mem_toFinset.2 ht)
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have h := hfd hne
      simp only [hab, disjoint_self, bot_eq_empty] at h
      have : (f b).supp.Nonempty := by
        unfold Sol.supp
        exact ⟨(f b).1 ⟨0, hj⟩, mem_image_of_mem _ (mem_univ _)⟩
      rw [h] at this
      exact Finset.not_nonempty_empty this
    have := Finset.card_le_card_of_injOn f (s := univ) (t := (hsol t).toFinset)
      (fun a _ => (hsol t).mem_toFinset.2 (hf a)) hinj.injOn
    rw [card_univ, Fintype.card_fin] at this
    omega
  · refine ht ⟨fun a => f (Fin.castLE (Nat.le_add_right _ _) a), fun a b hab => ?_,
      fun a => hf _⟩
    exact hfd fun h => hab (Fin.castLE_injective _ h)

/-- Uniformly boundedly many disjoint solutions imply uniformly boundedly many solutions. -/
lemma sol_bound_of_disjoint (V : Set ℕ) : ∀ (j : ℕ),
    (∀ i ≤ j, 0 < i → ∀ c : Fin i → ℤ, (∀ a, c a ≠ 0) → ∃ k : ℕ, ∀ t : ℤ,
      ¬ ∃ f : Fin k → Sol c t, Pairwise (fun a b => Disjoint (f a).supp (f b).supp) ∧
        ∀ a, ∀ x ∈ (f a).supp, x ∈ V) →
    ∀ c : Fin j → ℤ, (∀ a, c a ≠ 0) → ∃ B : ℕ, ∀ t : ℤ, ∀ F : Finset (Sol c t),
      (∀ s ∈ F, ∀ i, s.1 i ∈ V) → F.card ≤ B := by
  classical
  intro j
  induction j with
  | zero =>
    intro _ c _
    refine ⟨1, fun t F _ => card_le_one.2 fun a _ b _ => Subtype.ext (funext fun i => i.elim0)⟩
  | succ n ih =>
    intro hk c hc
    obtain ⟨k, hk'⟩ := hk (n + 1) le_rfl (by omega) c hc
    have hrec := fun i : Fin (n + 1) =>
      ih (fun m hm => hk m (hm.trans (Nat.le_succ n))) (c ∘ i.succAbove) (fun a => hc _)
    choose B hB using hrec
    refine ⟨∑ i, k * (n + 1) * B i, fun t F hF => ?_⟩
    obtain ⟨U, hUc, hU⟩ := exists_hitting (A := Sol c t) {s | ∀ i, s.1 i ∈ V} Sol.supp (n + 1) k
      (fun s _ => card_image_le.trans (by simp))
      (fun ⟨f, hfV, hfd⟩ => hk' t ⟨f, hfd, fun a x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact hfV a i⟩)
    have hcover : F ⊆ univ.biUnion fun i : Fin (n + 1) =>
        U.biUnion fun u => F.filter fun s => s.1 i = u := by
      intro s hs
      obtain ⟨u, hu, hus⟩ := hU s (hF s hs)
        ⟨s.1 0, mem_image_of_mem _ (mem_univ _)⟩
      obtain ⟨i, -, hi⟩ := mem_image.1 hus
      exact mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hs, hi⟩⟩⟩
    refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (B i) fun u _ => ?_).trans
      (by simpa using Nat.mul_le_mul_right (B i) hUc)
    rcases (F.filter fun s => s.1 i = u).eq_empty_or_nonempty with he | ⟨s0, hs0⟩
    · simp [he]
    set t' : ℤ := t - c i * u with ht'
    have hrestr : ∀ s ∈ F.filter fun s => s.1 i = u,
        ∑ a, (c ∘ i.succAbove) a * ((s.1 ∘ i.succAbove) a : ℤ) = t' := by
      intro s hs
      have e := s.2.2.2
      rw [Fin.sum_univ_succAbove _ i, (mem_filter.1 hs).2] at e
      simp only [Function.comp_apply, ht']
      linear_combination e
    let g : Sol c t → Sol (c ∘ i.succAbove) t' := fun s =>
      if h : ∑ a, (c ∘ i.succAbove) a * ((s.1 ∘ i.succAbove) a : ℤ) = t' then
        ⟨s.1 ∘ i.succAbove, s.2.1.comp Fin.succAbove_right_injective, fun a => s.2.2.1 _, h⟩
      else ⟨s0.1 ∘ i.succAbove, s0.2.1.comp Fin.succAbove_right_injective, fun a => s0.2.2.1 _,
        hrestr s0 hs0⟩
    have hg : ∀ s ∈ F.filter fun s => s.1 i = u, (g s).1 = s.1 ∘ i.succAbove := by
      intro s hs
      exact congrArg Subtype.val (dite_eq_left (hrestr s hs))
    have hinj : Set.InjOn g (F.filter fun s => s.1 i = u) := by
      intro s hs s' hs' h
      apply Subtype.ext
      have e : s.1 ∘ i.succAbove = s'.1 ∘ i.succAbove := by
        rw [← hg s hs, ← hg s' hs', h]
      funext a
      rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨l, rfl⟩
      · rw [(mem_filter.1 hs).2, (mem_filter.1 hs').2]
      · exact congrFun e l
    rw [← card_image_of_injOn hinj]
    refine hB i t' _ fun s' hs' a => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    rw [hg s hs]
    exact hF s (mem_filter.1 hs).1 _

end ErdosNathansonSimultaneousOrders

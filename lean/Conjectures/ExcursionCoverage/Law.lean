import Conjectures.ExcursionCoverage.Paths
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Nat.Choose.Central

/-! # The law of the fair walk: restarts and the law of the first return -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- A fair sign. -/
noncomputable def coin : Measure ℤ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1⟩

lemma coin_singleton (a : ℤ) :
    coin {a} = if a = 1 ∨ a = -1 then 1 / 2 else 0 := by
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton a), Set.indicator_apply, mem_singleton_iff]
  by_cases h1 : a = 1
  · subst h1; norm_num
  · by_cases h2 : a = -1
    · subst h2; norm_num
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The law of the steps of the fair walk. -/
noncomputable def W : Measure (ℕ → ℤ) := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure W := by unfold W; infer_instance

/-- The event depends only on the first `t` steps. -/
def Dep (t : ℕ) (A : Set (ℕ → ℤ)) : Prop := ∀ x y, (∀ i < t, x i = y i) → (x ∈ A ↔ y ∈ A)

/-- The steps before time `t` generate this σ-algebra. -/
abbrev past (t : ℕ) : MeasurableSpace (ℕ → ℤ) :=
  ⨆ i ∈ Iio t, MeasurableSpace.comap (fun x : ℕ → ℤ => x i) inferInstance

lemma Dep.measurableSet_past {t : ℕ} {A : Set (ℕ → ℤ)} (h : Dep t A) : MeasurableSet[past t] A := by
  let r : (ℕ → ℤ) → (Fin t → ℤ) := fun x i => x i
  have hr : @Measurable _ _ (past t) _ r := by
    refine @Measurable.of_eval _ _ _ (past t) _ _ fun i => ?_
    refine Measurable.mono (comap_measurable fun x : ℕ → ℤ => x i) ?_ le_rfl
    exact le_iSup₂ (f := fun (i : ℕ) (_ : i ∈ Iio t) =>
      MeasurableSpace.comap (fun x : ℕ → ℤ => x i) inferInstance) (i : ℕ) i.2
  have : A = r ⁻¹' (r '' A) := by
    ext x
    refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hxy⟩
    exact (h y x fun i hi => congrFun hxy ⟨i, hi⟩).1 hy
  rw [this]
  exact hr (Set.to_countable _).measurableSet

lemma past_le (t : ℕ) : past t ≤ (inferInstance : MeasurableSpace (ℕ → ℤ)) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma Dep.measurableSet {t : ℕ} {A : Set (ℕ → ℤ)} (h : Dep t A) : MeasurableSet A :=
  past_le t _ h.measurableSet_past

lemma Dep.mono {s t : ℕ} (hst : s ≤ t) {A : Set (ℕ → ℤ)} (h : Dep s A) : Dep t A :=
  fun x y hxy => h x y fun i hi => hxy i (hi.trans_le hst)

lemma Dep.inter {t : ℕ} {A A' : Set (ℕ → ℤ)} (h : Dep t A) (h' : Dep t A') : Dep t (A ∩ A') :=
  fun x y hxy => and_congr (h x y hxy) (h' x y hxy)

lemma measurable_shift (t : ℕ) : Measurable (shift t) :=
  Measurable.of_eval fun i => measurable_pi_apply (t + i)

lemma map_shift (t : ℕ) : W.map (shift t) = W :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin) (add_right_injective t)

/-- The Markov property at a fixed time. -/
lemma W_restart_past {t : ℕ} {A C : Set (ℕ → ℤ)} (hA : MeasurableSet[past t] A)
    (hC : MeasurableSet C) : W (A ∩ shift t ⁻¹' C) = W A * W C := by
  have hi : iIndepFun (fun i (x : ℕ → ℤ) => x i) W :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ x => x) fun _ => measurable_id
  have h1 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi
    (S := Iio t) (T := Ici t) (Set.disjoint_left.2 fun i (hi : i < t) (hi' : t ≤ i) => by omega)
  have h2 : MeasurableSet[⨆ i ∈ Ici t, MeasurableSpace.comap (fun x : ℕ → ℤ => x i) inferInstance]
      (shift t ⁻¹' C) := by
    have : @Measurable _ _ (⨆ i ∈ Ici t,
        MeasurableSpace.comap (fun x : ℕ → ℤ => x i) inferInstance) _ (shift t) := by
      refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
      refine Measurable.mono (comap_measurable fun x : ℕ → ℤ => x (t + i)) ?_ le_rfl
      exact le_iSup₂ (f := fun (i : ℕ) (_ : i ∈ Ici t) =>
        MeasurableSpace.comap (fun x : ℕ → ℤ => x i) inferInstance) (t + i) (Nat.le_add_right t i)
    exact this hC
  rw [Indep_iff] at h1
  rw [h1 _ _ hA h2, ← Measure.map_apply (measurable_shift t) hC, map_shift]

lemma W_restart {t : ℕ} {A C : Set (ℕ → ℤ)} (hA : Dep t A) (hC : MeasurableSet C) :
    W (A ∩ shift t ⁻¹' C) = W A * W C := W_restart_past hA.measurableSet_past hC

lemma ae_step : ∀ᵐ x ∂W, ∀ i, x i = 1 ∨ x i = -1 := by
  rw [ae_all_iff]; intro i
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) i)
  have h1 : ∀ᵐ a ∂coin, a = 1 ∨ a = -1 := by
    rw [ae_iff, ← Set.biUnion_of_singleton {a : ℤ | ¬(a = 1 ∨ a = -1)}]
    refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun a ha => ?_
    rw [coin_singleton, ite_eq_right ha]
  exact h.quasiMeasurePreserving.ae h1

lemma W_step (a : ℤ) : W {x | x 0 = a} = if a = 1 ∨ a = -1 then 1 / 2 else 0 := by
  rw [← coin_singleton, ← (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) 0).measure_preimage
    (measurableSet_singleton a).nullMeasurableSet]
  rfl

lemma bounds_of_step {x : ℕ → ℤ} (h : ∀ i, x i = 1 ∨ x i = -1) (n : ℕ) :
    |S x n| ≤ n ∧ (S x n - n) % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [abs_le] at *
    rw [S_succ]; push_cast
    rcases h n with h | h <;> rw [h] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

lemma dep_S {n : ℕ} (p : ℤ → Prop) : Dep n {x | p (S x n)} := fun x y h => by
  simp only [mem_ofPred_eq, S_congr h]

lemma dep_noRet (n : ℕ) : Dep n {x | NoRet x n} := fun x y h => by
  simp only [mem_ofPred_eq, NoRet]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [S_congr fun j hj => h j (by omega)]

lemma dep_firstRet (n : ℕ) : Dep n {x | FirstRet x n} := fun x y h => by
  simp only [mem_ofPred_eq, FirstRet, S_congr h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [S_congr fun j hj => h j (by omega)]

lemma dep_pieces (n : ℕ) (p : Multiset ℕ → Prop) : Dep n {x | p (pieces x n)} := fun x y h => by
  simp only [mem_ofPred_eq, pieces_congr h]

/-- Splitting an event according to the first return in `[1, n]`. -/
lemma W_split (n : ℕ) {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
    W A = W ({x | NoRet x n} ∩ A) + ∑ t ∈ Finset.Icc 1 n, W ({x | FirstRet x t} ∩ A) := by
  have hm : ∀ t, MeasurableSet ({x | FirstRet x t} ∩ A) :=
    fun t => (dep_firstRet t).measurableSet.inter hA
  rw [← measure_biUnion_finset _ fun t _ => hm t, ← measure_union _ (Finset.measurableSet_biUnion _
    fun t _ => hm t)]
  · congr 1
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · intro hx
      by_cases h : NoRet x n
      · exact Or.inl ⟨h, hx⟩
      · right
        have h' : ∃ i, 1 ≤ i ∧ i ≤ n ∧ S x i = 0 := by
          simpa [NoRet] using h
        classical
        have hs := Nat.find_spec h'
        refine ⟨Nat.find h', ⟨hs.1, hs.2.1⟩, ⟨hs.1, hs.2.2, fun i hi hi' h0 => ?_⟩, hx⟩
        exact Nat.find_min h' hi' ⟨hi, by omega, h0⟩
    · rintro (h | ⟨t, -, h⟩) <;> exact h.2
  · rw [Set.disjoint_left]
    rintro x ⟨h1, -⟩ h2
    simp only [mem_iUnion, Finset.mem_Icc, exists_prop] at h2
    obtain ⟨t, ht, h2, -⟩ := h2
    exact h1 t ht.1 ht.2 h2.2.1
  · intro s _ t _ hst
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, -⟩ ⟨h2, -⟩
    rcases lt_trichotomy s t with h | h | h
    · exact h2.2.2 s h1.1 h h1.2.1
    · exact hst h
    · exact h1.2.2 t h2.1 h h2.2.1

/-- `U m = 4^{-m} binom(2m, m)`. -/
noncomputable def U (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4 ^ m

@[simp] lemma U_zero : U 0 = 1 := by simp [U]

lemma U_pos (m : ℕ) : 0 < U m := by
  have := Nat.centralBinom_pos m
  unfold U; positivity

lemma U_succ (m : ℕ) : (2 * m + 2) * U (m + 1) = (2 * m + 1) * U m := by
  have h : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold U
  rw [pow_succ]; field_simp; linear_combination 2 * h

lemma U_succ_le (m : ℕ) : U (m + 1) ≤ U m := by
  have h := U_succ m
  have := U_pos m
  have := U_pos (m + 1)
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma U_anti : Antitone U := antitone_nat_of_succ_le U_succ_le

lemma U_conv (m : ℕ) : ∑ p ∈ Finset.antidiagonal m, U p.1 * U p.2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    set c := ∑ p ∈ Finset.antidiagonal (m + 1), U p.1 * U p.2 with hc
    have h1 : ((m : ℝ) + 1) * c = 2 * ∑ p ∈ Finset.antidiagonal (m + 1), (p.1 : ℝ) * (U p.1 * U p.2) := by
      have e1 : ∑ p ∈ Finset.antidiagonal (m + 1), (p.1 : ℝ) * (U p.1 * U p.2) =
          ∑ p ∈ Finset.antidiagonal (m + 1), (p.2 : ℝ) * (U p.1 * U p.2) := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        exact Finset.sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]; ring
      rw [two_mul]; nth_rw 2 [e1]
      rw [← Finset.sum_add_distrib, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have : (p.1 : ℝ) + p.2 = m + 1 := by exact_mod_cast Finset.mem_antidiagonal.1 hp
      rw [← this]; ring
    have h2 : 2 * ∑ p ∈ Finset.antidiagonal (m + 1), (p.1 : ℝ) * (U p.1 * U p.2) =
        ∑ p ∈ Finset.antidiagonal m, (2 * (p.1 : ℝ) + 1) * (U p.1 * U p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := U_succ p.1
      push_cast
      linear_combination U p.2 * this
    have h3 : ∑ p ∈ Finset.antidiagonal m, (2 * (p.1 : ℝ) + 1) * (U p.1 * U p.2) = m + 1 := by
      have e1 : ∑ p ∈ Finset.antidiagonal m, (p.1 : ℝ) * (U p.1 * U p.2) =
          ∑ p ∈ Finset.antidiagonal m, (p.2 : ℝ) * (U p.1 * U p.2) := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        exact Finset.sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]; ring
      have e2 : ∑ p ∈ Finset.antidiagonal m, (2 * (p.1 : ℝ) + 1) * (U p.1 * U p.2) =
          ∑ p ∈ Finset.antidiagonal m, (p.1 : ℝ) * (U p.1 * U p.2) +
          ∑ p ∈ Finset.antidiagonal m, (p.1 : ℝ) * (U p.1 * U p.2) +
          ∑ p ∈ Finset.antidiagonal m, U p.1 * U p.2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [e2, ih]; nth_rw 2 [e1]
      rw [← Finset.sum_add_distrib]
      have : ∀ p ∈ Finset.antidiagonal m, (p.1 : ℝ) * (U p.1 * U p.2) + (p.2 : ℝ) * (U p.1 * U p.2)
          = m * (U p.1 * U p.2) := fun p hp => by
        have : (p.1 : ℝ) + p.2 = m := by exact_mod_cast Finset.mem_antidiagonal.1 hp
        rw [← this]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih, mul_one]
    have : ((m : ℝ) + 1) * c = (m + 1) * 1 := by rw [h1, h2, h3, mul_one]
    exact mul_left_cancel₀ (by positivity) this

lemma W_S (n i : ℕ) : W {x | S x n = 2 * (i : ℤ) - n} = ENNReal.ofReal ((n.choose i : ℝ) / 2 ^ n) := by
  induction n generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have : {x : ℕ → ℤ | S x 0 = 2 * (i : ℤ) - (0 : ℕ)} = ∅ := by
        ext x; simp; omega
      rw [this, Nat.choose_eq_zero_of_lt hi]; simp
  | succ n ih =>
    have hm : MeasurableSet {x | S x (n + 1) = 2 * (i : ℤ) - (n + 1 : ℕ)} :=
      (dep_S fun j => j = 2 * (i : ℤ) - (n + 1 : ℕ)).measurableSet
    have hd : ∀ a : ℤ, Dep 1 {x : ℕ → ℤ | x 0 = a} := fun a x y h => by
      simp only [mem_ofPred_eq, h 0 (by omega)]
    have e : W {x | S x (n + 1) = 2 * (i : ℤ) - (n + 1 : ℕ)} =
        W {x | x 0 = 1} * W {x | S x n = 2 * (i : ℤ) - 2 - n} +
        W {x | x 0 = -1} * W {x | S x n = 2 * (i : ℤ) - n} := by
      rw [← W_restart (hd 1) (dep_S fun j => j = 2 * (i : ℤ) - 2 - n).measurableSet,
        ← W_restart (hd (-1)) (dep_S fun j => j = 2 * (i : ℤ) - n).measurableSet,
        ← measure_union _ ((hd (-1)).measurableSet.inter
          (measurable_shift 1 (dep_S fun j => j = 2 * (i : ℤ) - n).measurableSet))]
      · refine measure_congr ?_
        filter_upwards [ae_step] with x hx
        have h1 := S_add (x := x) 1 n
        have h2 : S x 1 = x 0 := by simp [S]
        rw [add_comm 1 n, h2] at h1
        refine propext ?_
        change S x (n + 1) = _ ↔ (x 0 = 1 ∧ S (shift 1 x) n = _) ∨ (x 0 = -1 ∧ S (shift 1 x) n = _)
        rw [h1]; push_cast
        rcases hx 0 with h | h <;> rw [h]
        · constructor
          · intro h; exact Or.inl ⟨rfl, by omega⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> omega
        · constructor
          · intro h; exact Or.inr ⟨rfl, by omega⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> omega
      · rw [Set.disjoint_left]
        rintro x ⟨h1, -⟩ ⟨h2, -⟩
        simp only [mem_ofPred_eq] at h1 h2
        omega
    rw [e, W_step, W_step, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), ih]
    have e2 : W {x | S x n = 2 * (i : ℤ) - 2 - n} =
        ENNReal.ofReal ((if i = 0 then 0 else n.choose (i - 1) : ℝ) / 2 ^ n) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [ite_true, zero_div, ENNReal.ofReal_zero]
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [ae_step] with x hx h
        have := (bounds_of_step hx n).1
        rw [abs_le] at this
        change S x n = 2 * ((0 : ℕ) : ℤ) - 2 - n at h
        omega
      · rw [ite_eq_right hi.ne', ← ih]
        congr 1; ext x
        change S x n = _ ↔ S x n = _
        rw [Nat.cast_sub hi]; push_cast
        constructor <;> intro h <;> omega
    rw [e2, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add]
    · congr 1
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [pow_succ]
      · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [ite_eq_right (by omega), Nat.choose_succ_succ]
        push_cast
        rw [pow_succ]; ring
    · split_ifs <;> positivity
    · positivity

lemma W_S_even (m : ℕ) : W {x | S x (2 * m) = 0} = ENNReal.ofReal (U m) := by
  have := W_S (2 * m) m
  rw [show (2 * (m : ℤ) - (2 * m : ℕ)) = 0 by push_cast; ring] at this
  rw [this, U, Nat.centralBinom, pow_mul]; norm_num

lemma W_S_odd (m : ℕ) : W {x | S x (2 * m + 1) = 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_step] with x hx h
  have := (bounds_of_step hx (2 * m + 1)).2
  change S x (2 * m + 1) = 0 at h
  rw [h] at this; push_cast at this; omega

/-- The law of the first return. -/
noncomputable def fr (t : ℕ) : ℝ := W.real {x | FirstRet x t}

lemma fr_nonneg (t : ℕ) : 0 ≤ fr t := measureReal_nonneg

lemma fr_odd (m : ℕ) : fr (2 * m + 1) = 0 := by
  rw [fr, measureReal_def, measure_mono_null _ (W_S_odd m)]; · rfl
  exact fun x hx => hx.2.1

lemma renewal (m : ℕ) (hm : 1 ≤ m) : U m = ∑ j ∈ Finset.Icc 1 m, fr (2 * j) * U (m - j) := by
  have h := W_split (2 * m) (dep_S (n := 2 * m) fun j => j = 0).measurableSet
  have h0 : W ({x | NoRet x (2 * m)} ∩ {x | S x (2 * m) = 0}) = 0 := by
    convert measure_empty (μ := W)
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => h.1 (2 * m) (by omega) le_rfl h.2
  rw [h0, zero_add, W_S_even] at h
  have h1 : ∀ t ∈ Finset.Icc 1 (2 * m), W ({x | FirstRet x t} ∩ {x | S x (2 * m) = 0}) =
      W {x | FirstRet x t} * W {x | S x (2 * m - t) = 0} := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [← W_restart (dep_firstRet t) (dep_S (n := 2 * m - t) fun j => j = 0).measurableSet]
    congr 1; ext x
    refine and_congr_right fun hx => ?_
    have := S_add (x := x) t (2 * m - t)
    rw [show t + (2 * m - t) = 2 * m by omega, hx.2.1, zero_add] at this
    simp only [mem_ofPred_eq, mem_preimage, this]
  rw [Finset.sum_congr rfl h1] at h
  have h2 : U m = ∑ t ∈ Finset.Icc 1 (2 * m), fr t * W.real {x | S x (2 * m - t) = 0} := by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (U_pos m).le, ENNReal.toReal_sum
      fun t _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)] at this
    rw [this]
    exact Finset.sum_congr rfl fun t _ => by rw [ENNReal.toReal_mul]; rfl
  rw [h2]
  symm
  refine Finset.sum_of_injOn (fun j => 2 * j) (fun a _ b _ h => by simpa using h) ?_ ?_ ?_
  · intro j hj; simp only [Finset.coe_Icc, mem_Icc] at *; omega
  · intro t ht hnt
    rw [Finset.mem_Icc] at ht
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
    · exact absurd ⟨j, by simp; omega, rfl⟩ hnt
    · rw [fr_odd, zero_mul]
  · intro j hj
    rw [show 2 * m - 2 * j = 2 * (m - j) by omega, measureReal_def, W_S_even,
      ENNReal.toReal_ofReal (U_pos _).le]

lemma sum_Icc_eq (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, g j = ∑ j ∈ Finset.range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

lemma fr_even (m : ℕ) : fr (2 * (m + 1)) = U m - U (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := renewal (m + 1) (by omega)
    have key : U (m + 1) = ∑ j ∈ Finset.range (m + 1), (U j - U (j + 1)) * U (m + 1 - (j + 1)) := by
      have e1 := U_conv m
      have e2 := U_conv (m + 1)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => U a * U b)] at e1 e2
      rw [Finset.sum_range_succ', U_zero, one_mul, Nat.sub_zero] at e2
      have : ∑ j ∈ Finset.range (m + 1), (U j - U (j + 1)) * U (m + 1 - (j + 1)) =
          ∑ k ∈ Finset.range m.succ, U k * U (m - k) -
            ∑ k ∈ Finset.range (m + 1), U (k + 1) * U (m + 1 - (k + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.add_sub_add_right]; ring
      rw [this, e1]; linarith
    rw [sum_Icc_eq, Finset.sum_range_succ] at h
    rw [Finset.sum_range_succ] at key
    have : ∑ j ∈ Finset.range m, fr (2 * (j + 1)) * U (m + 1 - (j + 1)) =
        ∑ j ∈ Finset.range m, (U j - U (j + 1)) * U (m + 1 - (j + 1)) :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.1 hj)]
    rw [this] at h
    simp only [Nat.sub_self, U_zero, mul_one] at h key
    linarith

lemma noRet_sum (n : ℕ) : W.real {x | NoRet x n} = 1 - ∑ t ∈ Finset.range n, fr (t + 1) := by
  have h := W_split n (MeasurableSet.univ)
  simp only [inter_univ, measure_univ] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _)
    (ENNReal.sum_ne_top.2 fun t _ => measure_ne_top _ _),
    ENNReal.toReal_sum fun t _ => measure_ne_top _ _] at this
  have e : ∑ t ∈ Finset.Icc 1 n, (W {x | FirstRet x t}).toReal = ∑ t ∈ Finset.range n, fr (t + 1) :=
    sum_Icc_eq fr n
  rw [e] at this
  rw [measureReal_def]; simp at this; linarith

/-- The walk avoids zero through time `2m` with probability `U m`. -/
lemma noRet_even (m : ℕ) : W.real {x | NoRet x (2 * m)} = U m := by
  rw [noRet_sum]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      fr_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, fr_even]
    linarith

lemma fr_mul (m : ℕ) : (2 * (m : ℝ) + 1) * fr (2 * (m + 1)) = U (m + 1) := by
  rw [fr_even]; have := U_succ m; linarith

end ExcursionCoverage

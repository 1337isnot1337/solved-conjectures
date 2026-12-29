import Conjectures.PisotRajchmanNormality.Basic
import Conjectures.EffectiveSelfSimilarNormality.Majorant

/-!
# Discrepancy and exponential sums

A form of the multidimensional Erdős–Turán–Koksma inequality with the error `H ^ (-1/3)` in place of
`1 / H`.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped Finset

namespace EffectiveSelfSimilarNormality

variable {ι : Type*} [Fintype ι]

/-- The indices `1 ≤ n ≤ N` for which the fractional parts of `y n` lie in the box `∏ [a i, b i)`. -/
noncomputable def hits (y : ℕ → ι → ℝ) (N : ℕ) (a b : ι → ℝ) : Finset ℕ := by
  classical exact {n ∈ Icc 1 N | ∀ i, a i ≤ Int.fract (y n i) ∧ Int.fract (y n i) < b i}

/-- The error for one box. -/
noncomputable def boxErr (y : ℕ → ι → ℝ) (N : ℕ) (a b : ι → ℝ) : ℝ :=
  |(#(hits y N a b) : ℝ) / N - ∏ i, (b i - a i)|

/-- The discrepancy of the first `N` points `y 1, …, y N` modulo one: the supremum of the errors over
the half-open boxes `∏ [a i, b i)` in the unit cube. -/
noncomputable def disc (y : ℕ → ι → ℝ) (N : ℕ) : ℝ :=
  sSup {e | ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧ e = boxErr y N a b}

lemma boxErr_le_one (y : ℕ → ι → ℝ) (N : ℕ) {a b : ι → ℝ}
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) : boxErr y N a b ≤ 1 := by
  have h1 : (#(hits y N a b) : ℝ) / N ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have : #(hits y N a b) ≤ N := by
      unfold hits
      exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have h2 : 0 ≤ (#(hits y N a b) : ℝ) / N := by positivity
  have h3 : 0 ≤ ∏ i, (b i - a i) := prod_nonneg fun i _ => by linarith [h i]
  have h4 : ∏ i, (b i - a i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [h i]) fun i _ => by linarith [h i]
  unfold boxErr
  rw [abs_le]; constructor <;> linarith

lemma disc_nonempty (y : ℕ → ι → ℝ) (N : ℕ) :
    {e | ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧ e = boxErr y N a b}.Nonempty :=
  ⟨_, fun _ => 0, fun _ => 0, fun _ => by norm_num, rfl⟩

/-- Every box error is at most the discrepancy. -/
lemma boxErr_le_disc (y : ℕ → ι → ℝ) (N : ℕ) {a b : ι → ℝ}
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) : boxErr y N a b ≤ disc y N := by
  refine le_csSup ⟨1, ?_⟩ ⟨a, b, h, rfl⟩
  rintro e ⟨a, b, h, rfl⟩
  exact boxErr_le_one y N h

lemma disc_le {y : ℕ → ι → ℝ} {N : ℕ} {D : ℝ}
    (h : ∀ a b : ι → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) → boxErr y N a b ≤ D) : disc y N ≤ D := by
  refine csSup_le (disc_nonempty y N) ?_
  rintro e ⟨a, b, hab, rfl⟩
  exact h a b hab

lemma disc_nonneg (y : ℕ → ι → ℝ) (N : ℕ) : 0 ≤ disc y N :=
  (abs_nonneg _).trans (boxErr_le_disc y N (a := fun _ => 0) (b := fun _ => 0) fun _ => by norm_num)

/-- The product of slightly enlarged numbers in `[0, 1]`. -/
lemma prod_add_le {κ : Type*} (s : Finset κ) {x : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 3)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    ∏ i ∈ s, (x i + η) ≤ ∏ i ∈ s, x i + #s * 4 ^ #s * η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih := ih fun i hi => hx i (mem_insert_of_mem hi)
    have hxj := hx j (mem_insert_self _ _)
    have h1 : ∏ i ∈ s, (x i + η) ≤ 4 ^ #s := by
      refine (prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_).trans (le_of_eq (prod_const _))
      · linarith [hx i (mem_insert_of_mem hi)]
      · linarith [hx i (mem_insert_of_mem hi)]
    have h2 : 0 ≤ (#s * 4 ^ #s * η : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ 4 ^ #s := by positivity
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj, pow_succ]
    push_cast
    calc (x j + η) * ∏ i ∈ s, (x i + η) = x j * ∏ i ∈ s, (x i + η) + η * ∏ i ∈ s, (x i + η) := by ring
      _ ≤ x j * (∏ i ∈ s, x i + #s * 4 ^ #s * η) + η * 4 ^ #s := by
          gcongr
          exact hxj.1
      _ ≤ x j * ∏ i ∈ s, x i + #s * 4 ^ #s * η + η * 4 ^ #s := by
          have := mul_le_of_le_one_left h2 hxj.2
          linarith
      _ ≤ _ := by
          have h4 : 0 ≤ (4 : ℝ) ^ #s * η := by positivity
          have h5 : 0 ≤ (#s : ℝ) * (4 ^ #s * η) := by positivity
          linarith

/-- The upper estimate for a product of functions with trigonometric majorants. -/
lemma avg_prod_le {y : ℕ → ι → ℝ} {N H : ℕ} (hH : 0 < H) {ε : ℝ} (hε : 0 ≤ ε)
    (hy : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| < H) →
      ‖avg (fun n => ex (∑ i, (k i : ℝ) * y n i)) N‖ ≤ ε)
    {w : ι → ℝ → ℝ} (hw0 : ∀ i x, 0 ≤ w i x) {α β : ι → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hαβ : ∀ i, α i ≤ β i) (hS : ∀ i, β i - α i + η ≤ 4)
    (hw : ∀ i x, w i x ≤ (∫ y in (α i)..(β i), fejer H (x - y)) + η) :
    avg (fun n => ∏ i, w i (y n i)) N
      ≤ ∏ i, (β i - α i + η) + ε * (6 * (1 + Real.log H)) ^ Fintype.card ι := by
  classical
  let T : ι → ℝ → ℝ := fun i x => (∫ y in (α i)..(β i), fejer H (x - y)) + η
  let P : Finset (ℕ × ℕ) := range H ×ˢ range H
  let c : ι → ℕ × ℕ → ℂ := fun i => majCoef H (α i) (β i) η
  have h1 : avg (fun n => ∏ i, w i (y n i)) N ≤ avg (fun n => ∏ i, T i (y n i)) N :=
    avg_mono fun n _ => prod_le_prod₀ (fun i _ => hw0 i _) fun i _ => hw i _
  refine h1.trans ?_
  -- the expansion
  have hexp : ∀ n, ((∏ i, T i (y n i) : ℝ) : ℂ)
      = ∑ z ∈ Fintype.piFinset fun _ : ι => P,
          (∏ i, c i (z i)) * ex (∑ i, ((((z i).1 - (z i).2 : ℤ)) : ℝ) * y n i) := by
    intro n
    rw [Complex.ofReal_prod]
    have e1 : ∀ i, ((T i (y n i) : ℝ) : ℂ) = ∑ z ∈ P, c i z * ex (((z.1 - z.2 : ℤ) : ℝ) * y n i) :=
      fun i => maj_eq hH _ _ _ _
    rw [prod_congr rfl fun i _ => e1 i, prod_univ_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, ex_sum]
  have havg : ((avg (fun n => ∏ i, T i (y n i)) N : ℝ) : ℂ)
      = ∑ z ∈ Fintype.piFinset fun _ : ι => P,
          (∏ i, c i (z i)) * avg (fun n => ex (∑ i, ((((z i).1 - (z i).2 : ℤ)) : ℝ) * y n i)) N := by
    have e1 : ((avg (fun n => ∏ i, T i (y n i)) N : ℝ) : ℂ)
        = avg (fun n => ((∏ i, T i (y n i) : ℝ) : ℂ)) N := by
      unfold avg; rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, Complex.real_smul]
    rw [e1]
    simp only [hexp]
    unfold avg
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, mul_smul_comm]
  have hnn : 0 ≤ avg (fun n => ∏ i, T i (y n i)) N := by
    unfold avg
    exact smul_nonneg (by positivity) (sum_nonneg fun n _ => prod_nonneg fun i _ =>
      maj_nonneg (hαβ i) hη _)
  have hnorm : avg (fun n => ∏ i, T i (y n i)) N
      = ‖((avg (fun n => ∏ i, T i (y n i)) N : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm, havg, ← sum_filter_add_sum_filter_not _ fun z : ι → ℕ × ℕ =>
    ∀ i, ((z i).1 - (z i).2 : ℤ) = 0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the diagonal terms
    have e1 : (Fintype.piFinset fun _ : ι => P).filter (fun z => ∀ i, ((z i).1 - (z i).2 : ℤ) = 0)
        = Fintype.piFinset fun _ : ι => P.filter fun z => (z.1 - z.2 : ℤ) = 0 := by
      ext z; simp only [mem_filter, Fintype.mem_piFinset]; exact ⟨fun h i => ⟨h.1 i, h.2 i⟩,
        fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [e1]
    have e2 : ∑ z ∈ Fintype.piFinset fun _ : ι => P.filter fun z => (z.1 - z.2 : ℤ) = 0,
        (∏ i, c i (z i)) * avg (fun n => ex (∑ i, ((((z i).1 - (z i).2 : ℤ)) : ℝ) * y n i)) N
        = (∑ z ∈ Fintype.piFinset fun _ : ι => P.filter fun z => (z.1 - z.2 : ℤ) = 0, ∏ i, c i (z i))
          * avg (fun _ => (1 : ℂ)) N := by
      rw [sum_mul]
      refine sum_congr rfl fun z hz => ?_
      congr 2; ext n
      have h2 : ∀ i, ((z i).1 - (z i).2 : ℤ) = 0 := fun i =>
        (mem_filter.1 (Fintype.mem_piFinset.1 hz i)).2
      simp only [h2]; simp
    have e3 : ∑ z ∈ Fintype.piFinset fun _ : ι => P.filter fun z => (z.1 - z.2 : ℤ) = 0, ∏ i, c i (z i)
        = ((∏ i, (β i - α i + η) : ℝ) : ℂ) := by
      rw [← prod_univ_sum, Complex.ofReal_prod]
      exact prod_congr rfl fun i _ => sum_majCoef_diag hH _ _ _
    rw [e2, e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (prod_nonneg fun i _ => by linarith [hαβ i])]
    refine mul_le_of_le_one_right (prod_nonneg fun i _ => by linarith [hαβ i]) ?_
    exact norm_avg_le_const zero_le_one (fun _ _ => by simp) N
  · -- the other terms
    calc _ ≤ ∑ z ∈ (Fintype.piFinset fun _ : ι => P).filter
            (fun z => ¬ ∀ i, ((z i).1 - (z i).2 : ℤ) = 0), (∏ i, ‖c i (z i)‖) * ε := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left (hy (fun i => ((z i).1 - (z i).2 : ℤ)) (fun h => hz2
            fun i => congrFun h i) fun i => ?_) (prod_nonneg fun _ _ => norm_nonneg _)
          have h3 := mem_product.1 (Fintype.mem_piFinset.1 hz1 i)
          have h4 := mem_range.1 h3.1
          have h5 := mem_range.1 h3.2
          rw [abs_lt]; constructor <;> omega
      _ ≤ ∑ z ∈ Fintype.piFinset fun _ : ι => P, (∏ i, ‖c i (z i)‖) * ε :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) hε
      _ = ε * ∏ i, ∑ z ∈ P, ‖c i z‖ := by
          rw [← sum_mul, mul_comm, prod_univ_sum (t := fun _ => P) (f := fun i z => ‖c i z‖)]
      _ ≤ ε * ∏ _i : ι, 6 * (1 + Real.log H) := by
          gcongr with i
          exact sum_norm_majCoef_le hH (hαβ i) hη (hS i)
      _ = _ := by rw [prod_const, card_univ]

/-- **Discrepancy and exponential sums.** If the exponential sums with nonzero coefficient vectors
of sup norm below `H` are at most `ε`, then the discrepancy is
`O(H ^ (-1/3) + ε (1 + log H) ^ d)`. -/
theorem disc_le_of_sums {y : ℕ → ι → ℝ} {N H : ℕ} (hN : 1 ≤ N) (hH : 8 ≤ H) {ε : ℝ} (hε : 0 ≤ ε)
    (hy : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| < H) →
      ‖avg (fun n => ex (∑ i, (k i : ℝ) * y n i)) N‖ ≤ ε) :
    disc y N ≤ 2 ^ Fintype.card ι * (Fintype.card ι * 4 ^ Fintype.card ι * (3 * (H : ℝ) ^ (-(1 / 3) : ℝ))
      + ε * (6 * (1 + Real.log H)) ^ Fintype.card ι) := by
  classical
  have hH0 : 0 < H := by omega
  have hHr : (8 : ℝ) ≤ H := by exact_mod_cast hH
  have hHr0 : (0 : ℝ) < H := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set d := Fintype.card ι
  set δ := (H : ℝ) ^ (-(1 / 3) : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    calc δ ≤ (8 : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hHr (by norm_num)
      _ = 1 / 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  set η := 1 / (4 * H * δ ^ 2) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηδ : η ≤ δ := by
    have h1 : δ ^ 3 * H = 1 := by
      rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hHr0.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hHr0.ne']
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith
  set Er := d * 4 ^ d * (3 * δ) + ε * (6 * (1 + Real.log H)) ^ d with hEr
  -- products of indicators
  let χ : (ι → ℝ) → (ι → ℝ) → ι → ℝ → ℝ := fun a b i x =>
    if a i ≤ Int.fract x ∧ Int.fract x < b i then 1 else 0
  refine disc_le fun a b hab => ?_
  have hχ : ∀ i x, χ a b i x = 0 ∨ χ a b i x = 1 := fun i x => by
    simp only [χ]; split_ifs <;> simp
  have hcount : (#(hits y N a b) : ℝ) / N = avg (fun n => ∏ i, χ a b i (y n i)) N := by
    unfold avg hits
    rw [smul_eq_mul, div_eq_inv_mul, card_filter]
    push_cast
    congr 1
    refine sum_congr rfl fun n _ => ?_
    by_cases h : ∀ i, a i ≤ Int.fract (y n i) ∧ Int.fract (y n i) < b i
    · rw [ite_eq_left h, prod_eq_one fun i _ => ite_eq_left (h i)]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      refine (prod_eq_zero (mem_univ i) (ite_eq_right fun h => ?_)).symm
      exact absurd h.2 (not_lt.2 (hi h.1))
  -- the majorants of an arc and of its complement
  have hmaj1 : ∀ i x, χ a b i x ≤ (∫ y in (a i - δ)..(b i + δ), fejer H (x - y)) + η := by
    intro i x
    simp only [χ]
    split_ifs with h
    · refine one_le_maj hH0 hδ0 hδ1 (k := -⌊x⌋) ?_ ?_
      · push_cast; rw [← sub_eq_add_neg]; exact h.1
      · push_cast; rw [← sub_eq_add_neg]; exact h.2.le
    · exact maj_nonneg (by linarith [hab i]) hη0 x
  have hmaj2 : ∀ i x, 1 - χ a b i x ≤ (∫ y in (b i - δ)..(1 + a i + δ), fejer H (x - y)) + η := by
    intro i x
    simp only [χ]
    split_ifs with h
    · rw [sub_self]; exact maj_nonneg (by linarith [hab i]) hη0 x
    · rw [sub_zero]
      have h0 := Int.fract_nonneg x
      have h1 := Int.fract_lt_one x
      have h2 : x - ⌊x⌋ = Int.fract x := rfl
      rcases lt_or_ge (Int.fract x) (a i) with h3 | h3
      · refine one_le_maj hH0 hδ0 hδ1 (k := 1 - ⌊x⌋) ?_ ?_ <;> push_cast <;> linarith [hab i]
      · have h4 : b i ≤ Int.fract x := not_lt.1 fun h4 => h ⟨h3, h4⟩
        refine one_le_maj hH0 hδ0 hδ1 (k := -⌊x⌋) ?_ ?_ <;> push_cast <;> linarith [hab i]
  -- the upper estimate for every choice of arcs and complements
  have hup : ∀ s : Finset ι, avg (fun n => ∏ i, if i ∈ s then χ a b i (y n i) else 1 - χ a b i (y n i)) N
      ≤ (∏ i, if i ∈ s then b i - a i else 1 - (b i - a i)) + Er := by
    intro s
    have h1 := avg_prod_le hH0 hε hy (w := fun i x => if i ∈ s then χ a b i x else 1 - χ a b i x)
      (α := fun i => if i ∈ s then a i - δ else b i - δ)
      (β := fun i => if i ∈ s then b i + δ else 1 + a i + δ) (η := η)
      (fun i x => by
        rcases hχ i x with h | h <;> simp only [h] <;> split_ifs <;> norm_num) hη0
      (fun i => by have := hab i; split_ifs <;> linarith)
      (fun i => by have := hab i; split_ifs <;> linarith)
      (fun i x => by split_ifs with h
                     · exact hmaj1 i x
                     · exact hmaj2 i x)
    refine h1.trans ?_
    rw [hEr, ← add_assoc]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (prod_add_le univ (x := fun i => if i ∈ s then b i - a i else 1 - (b i - a i))
      (η := 3 * δ) (by positivity) (by linarith) fun i _ => by
        have := hab i; split_ifs <;> constructor <;> linarith)
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := hab i; split_ifs <;> linarith
    · have := hab i; split_ifs <;> linarith
  have hEr0 : 0 ≤ Er := by
    have : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    positivity
  -- all the choices add up to one
  have hsum1 : ∑ s ∈ (univ : Finset ι).powerset,
      avg (fun n => ∏ i, if i ∈ s then χ a b i (y n i) else 1 - χ a b i (y n i)) N = 1 := by
    have e1 : ∀ n, ∑ s ∈ (univ : Finset ι).powerset,
        ∏ i, (if i ∈ s then χ a b i (y n i) else 1 - χ a b i (y n i)) = 1 := by
      intro n
      have h1 := prod_add (fun i => χ a b i (y n i)) (fun i => 1 - χ a b i (y n i)) (univ : Finset ι)
      have h2 : ∏ i, (χ a b i (y n i) + (1 - χ a b i (y n i))) = 1 := prod_eq_one fun i _ => by ring
      rw [h2] at h1
      refine Eq.trans (sum_congr rfl fun s _ => ?_) h1.symm
      rw [prod_ite]
      congr 1
      · exact prod_congr (by ext; simp) fun _ _ => rfl
      · exact prod_congr (by ext; simp) fun _ _ => rfl
    unfold avg
    rw [← smul_sum, sum_comm, sum_congr rfl fun n _ => e1 n]
    simp [hN0.ne']
  have hsum2 : ∑ s ∈ (univ : Finset ι).powerset, ∏ i, (if i ∈ s then b i - a i else 1 - (b i - a i)) = 1 := by
    have h1 := prod_add (fun i => b i - a i) (fun i => 1 - (b i - a i)) (univ : Finset ι)
    have h2 : ∏ i, (b i - a i + (1 - (b i - a i))) = 1 := prod_eq_one fun i _ => by ring
    rw [h2] at h1
    refine Eq.trans (sum_congr rfl fun s _ => ?_) h1.symm
    rw [prod_ite]
    congr 1
    · exact prod_congr (by ext; simp) fun _ _ => rfl
    · exact prod_congr (by ext; simp) fun _ _ => rfl
  have hu : (univ : Finset ι) ∈ (univ : Finset ι).powerset := mem_powerset_self _
  have e1 := hup univ
  simp only [mem_univ, ite_true] at e1
  rw [← hcount] at e1
  have hcard : (1 : ℝ) + #((univ : Finset ι).powerset.erase univ) = 2 ^ d := by
    have h1 : #((univ : Finset ι).powerset.erase univ) + 1 = 2 ^ d := by
      rw [card_erase_add_one hu, card_powerset, card_univ]
    rw [add_comm]; exact_mod_cast h1
  have hlow : ∏ i, (b i - a i) - #((univ : Finset ι).powerset.erase univ) * Er
      ≤ (#(hits y N a b) : ℝ) / N := by
    rw [← add_sum_erase _ _ hu] at hsum1 hsum2
    simp only [mem_univ, ite_true] at hsum1 hsum2
    rw [← hcount] at hsum1
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset ι).powerset.erase univ) => hup s
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
    linarith
  have hc0 : (0 : ℝ) ≤ #((univ : Finset ι).powerset.erase univ) := Nat.cast_nonneg _
  have h3 : 2 ^ d * Er = Er + #((univ : Finset ι).powerset.erase univ) * Er := by
    rw [← hcard]; ring
  have h4 : 0 ≤ #((univ : Finset ι).powerset.erase univ) * Er := by positivity
  unfold boxErr
  rw [h3, abs_le]
  constructor <;> linarith

end EffectiveSelfSimilarNormality

import Conjectures.ExcursionCoverage.OneLower

/-! # Failures at two times -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- The first zero at or after `n` is `t`. -/
def FZ (n t : ℕ) : Set (ℕ → ℤ) := {x | n ≤ t ∧ S x t = 0 ∧ ∀ u, n ≤ u → u < t → S x u ≠ 0}

lemma dep_FZ (n t : ℕ) : Dep t (FZ n t) := fun x y h => by
  simp only [FZ, mem_ofPred_eq, S_congr h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [S_congr fun j hj => h j (by omega)]

lemma FZ_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (FZ n)) := by
  intro s t hst
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  rcases lt_trichotomy s t with h | h | h
  · exact h3' s h1 h h2
  · exact hst h
  · exact h3 t h1' h h2'

/-- The restart inequality (10), in terms of probabilities. -/
lemma restart {n m k i j : ℕ} (hnm : n ≤ m) {α β γ : ℝ} (hγ : γ ≤ β) :
    W (Ev k n α ∩ Ev (i + j + 1) m β) ≤
      W (Ev k n α ∩ Ev i n γ) + W (Ev k n α) * W (Ev j (m - n) (β - γ)) := by
  have hsub : Ev k n α ∩ Ev (i + j + 1) m β ⊆ (Ev k n α ∩ Ev i n γ) ∪
      ⋃ t ∈ Finset.Icc n m, (Ev k n α ∩ FZ n t) ∩ shift t ⁻¹' Ev j (m - n) (β - γ) := by
    rintro x ⟨h1, h2⟩
    by_cases h3 : x ∈ Ev i n γ
    · exact Or.inl ⟨h1, h3⟩
    right
    have h3' : (Rn x i n : ℝ) ≤ γ := not_lt.1 h3
    have h2' : β < (Rn x (i + j + 1) m : ℝ) := h2
    by_cases hz : ∀ u, n ≤ u → u ≤ m → S x u ≠ 0
    · have h4 : (Rn x (i + j + 1) m : ℝ) ≤ Rn x i n := by exact_mod_cast Rn_noRestart i j hnm hz
      linarith
    · push Not at hz
      obtain ⟨h5, h6, h7⟩ := Nat.find_spec hz
      set t := Nat.find hz
      have hfirst : ∀ u, n ≤ u → u < t → S x u ≠ 0 := fun u hu hut h0 =>
        Nat.find_min hz hut ⟨hu, by omega, h0⟩
      have h8 : (Rn x (i + j + 1) m : ℝ) ≤ Rn x i n + Rn (shift t x) j (m - t) := by
        exact_mod_cast Rn_restart i j h5 h6 h7 hfirst
      have h9 : (Rn (shift t x) j (m - t) : ℝ) ≤ Rn (shift t x) j (m - n) := by
        exact_mod_cast Rn_mono j (by omega)
      refine mem_biUnion (x := t) (by simpa using ⟨h5, h6⟩) ⟨⟨h1, h5, h7, hfirst⟩, ?_⟩
      change β - γ < (Rn (shift t x) j (m - n) : ℝ)
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ t ∈ Finset.Icc n m, W ((Ev k n α ∩ FZ n t) ∩ shift t ⁻¹' Ev j (m - n) (β - γ)) =
      W (Ev k n α ∩ FZ n t) * W (Ev j (m - n) (β - γ)) := fun t ht =>
    W_restart (((dep_Ev k n α).mono (Finset.mem_Icc.1 ht).1).inter (dep_FZ n t)) (meas_Ev _ _ _)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← measure_biUnion_finset]
  · gcongr
    exact iUnion₂_subset fun t _ => inter_subset_left
  · intro s _ t _ hst
    exact ((FZ_disjoint n hst).mono inter_subset_right inter_subset_right)
  · exact fun t _ => (meas_Ev k n α).inter (dep_FZ n t).measurableSet

lemma Ev_zero (n : ℕ) : Ev 0 n n = ∅ := by
  ext x; simp [Ev]

lemma w_pos (x : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < w x k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rw [w]; positivity

/-- The weight of a larger rank. -/
lemma w_add_le {x : ℝ} {k j : ℕ} (hk : 1 ≤ k) : w x (k + j) ≤ w x k * Real.exp (-(j * rate x)) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  rw [w, w, mul_assoc, ← Real.exp_add]
  have e : -((k + j : ℕ) * rate x) = -(k * rate x) + -(j * rate x) := by push_cast; ring
  rw [e]
  gcongr
  linarith

lemma w_le_exp {x : ℝ} {k : ℕ} (hk : 1 ≤ k) : w x k ≤ Real.exp (-(k * rate x)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [w]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1))

lemma w_succ_le {x : ℝ} {k : ℕ} (hk : 1 ≤ k) : w x k ≤ √2 * Real.exp (rate x) * w x (k + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have h1 : (√(k : ℝ))⁻¹ ≤ √2 * (√((k + 1 : ℕ) : ℝ))⁻¹ := by
    have h3 : √((k + 1 : ℕ) : ℝ) ≤ √2 * √k := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by push_cast; linarith)
    have h4 : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h5 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkp
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h5 h4]; linarith
  have h2 : Real.exp (-(k * rate x)) = Real.exp (rate x) * Real.exp (-((k + 1 : ℕ) * rate x)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [w, w, h2]
  calc _ ≤ √2 * (√((k + 1 : ℕ) : ℝ))⁻¹ * (Real.exp (rate x) * Real.exp (-((k + 1 : ℕ) * rate x))) := by
        gcongr
    _ = _ := by ring

/-- Display (11): times far apart. -/
lemma far_pair {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ C > 0, ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧
    ∀ k l n m : ℕ, 1 ≤ k → 1 ≤ l → K * k ^ 4 ≤ n → K * l ^ 4 ≤ m → 2 * n ≤ x * m →
      W (Ev k n (x * n) ∩ Ev l m (x * m)) ≤ ENNReal.ofReal
        (C * w x k * (w x l + if (m : ℝ) < l * n then Real.exp (-(c * l)) else 0)) := by
  have h0' : 0 < x / 2 := by positivity
  have h01 : x / 2 ≤ x := by linarith
  obtain ⟨C1, hC1, K, hK, hup⟩ := one_upper h0' h01 h1
  obtain ⟨C2, hC2, hsh⟩ := w_shift h0' h01 h1 1
  obtain ⟨c3, C3, hc3, -, hr⟩ := rate_sub h0' h01 h1
  have hI2 := rate_pos h0' (by linarith : x / 2 < 1)
  have hI := rate_pos h0 h1
  set c := rate (x / 2) with hc
  set e1 := Real.exp (rate x) with he1
  set e2 := Real.exp c with he2
  have hxI : x ∈ Icc (x / 2) x := ⟨h01, le_rfl⟩
  refine ⟨C1 * e1 + C1 * e2 + C1 * (C1 * C2 * (√2 * e1)) + C1 * (C1 * e2), by positivity, c, hI2, K, hK,
    fun k l n m hk hl hn hm hnm => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hmp : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hnp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hwk := w_pos x hk
  have hwl := w_pos x hl
  have hA := hup x hxI k hk n hn
  have hcase : ∀ X : ℝ, 0 ≤ X → X ≤ (e1 + C1 * C2 * (√2 * e1)) * w x l ∨
      ((m : ℝ) < l * n ∧ X ≤ (e2 + C1 * e2) * Real.exp (-(c * l))) →
      C1 * w x k * X ≤ (C1 * e1 + C1 * e2 + C1 * (C1 * C2 * (√2 * e1)) + C1 * (C1 * e2)) * w x k *
        (w x l + if (m : ℝ) < l * n then Real.exp (-(c * l)) else 0) := by
    intro X _ h
    have hq : 0 ≤ (if (m : ℝ) < l * n then Real.exp (-(c * l)) else 0) := by split_ifs <;> positivity
    rcases h with h | ⟨h, h'⟩
    · calc _ ≤ C1 * w x k * ((e1 + C1 * C2 * (√2 * e1)) * w x l) := by gcongr
        _ = (C1 * e1 + C1 * (C1 * C2 * (√2 * e1))) * w x k * w x l := by ring
        _ ≤ _ := by
            have : 0 ≤ C1 * e2 + C1 * (C1 * e2) := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hwk.le) (by linarith) hwl.le
              (by positivity)
    · rw [ite_eq_left h]
      calc _ ≤ C1 * w x k * ((e2 + C1 * e2) * Real.exp (-(c * l))) := by gcongr
        _ = (C1 * e2 + C1 * (C1 * e2)) * w x k * Real.exp (-(c * l)) := by ring
        _ ≤ _ := by
            have : 0 ≤ C1 * e1 + C1 * (C1 * C2 * (√2 * e1)) := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hwk.le) (by linarith)
              (Real.exp_pos _).le (by positivity)
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine (measure_mono inter_subset_left).trans (hA.trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 := hcase 1 zero_le_one (Or.inl ?_)
    · rw [mul_one] at h2; exact h2
    · have h3 : e1 * w x (0 + 1) = 1 := by rw [w, he1]; simp [← Real.exp_add]
      have h4 : 0 ≤ C1 * C2 * (√2 * e1) * w x (0 + 1) := by positivity
      rw [add_mul, h3]; linarith
  have hnm' : n ≤ m := by
    have : (n : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hr1 := restart (k := k) (i := 0) (j := j) hnm' (α := x * n) (β := x * m) (γ := n) (by linarith)
  rw [Ev_zero, inter_empty, measure_empty, zero_add, zero_add] at hr1
  set y := x - n / m with hy
  have hnm2 : (n : ℝ) / m ≤ x / 2 := by rw [div_le_iff₀ hmp]; linarith
  have hyI : y ∈ Icc (x / 2) x := ⟨by rw [hy]; linarith, by rw [hy]; linarith [div_pos hnp hmp]⟩
  have hjm : K * (j : ℝ) ^ 4 ≤ m := by
    refine le_trans ?_ hm
    gcongr; linarith
  have hB : W (Ev j (m - n) (x * m - n)) ≤ ENNReal.ofReal (C1 * w y j) := by
    refine (measure_mono (Ev_mono le_rfl (Nat.sub_le m n) (le_of_eq ?_))).trans (hup y hyI j hj m hjm)
    rw [hy]; field_simp
  have hwj := w_pos y hj
  refine hr1.trans ((mul_le_mul' hA hB).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hcase _ (by positivity) ?_)
  by_cases hlt : (m : ℝ) < (j + 1 : ℕ) * n
  · right
    refine ⟨hlt, ?_⟩
    have h2 : w y j ≤ e2 * Real.exp (-(c * (j + 1 : ℕ))) := by
      refine (w_le_exp hj).trans ?_
      rw [he2, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : c ≤ rate y := by
        have := (hr (x / 2) ⟨le_rfl, h01⟩ y hyI hyI.1).1
        have h4 : 0 ≤ c3 * (y - x / 2) := mul_nonneg hc3.le (by linarith [hyI.1])
        linarith
      have h5 : (j : ℝ) * c ≤ j * rate y := by gcongr
      push_cast; linarith
    calc _ ≤ C1 * (e2 * Real.exp (-(c * (j + 1 : ℕ)))) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ e2 * Real.exp (-(c * (j + 1 : ℕ))) := by positivity
        rw [add_mul]; linarith
  · left
    push Not at hlt
    have hjp : (0 : ℝ) < j := by exact_mod_cast hj
    have h2 := hsh y hyI x hxI j hj (by
      rw [hy, abs_sub_comm, show x - (x - (n : ℝ) / m) = n / m by ring, abs_of_pos (by positivity),
        div_le_div_iff₀ hmp hjp]
      push_cast at hlt; nlinarith)
    calc _ ≤ C1 * (C2 * (√2 * e1 * w x (j + 1))) := by gcongr; exact h2.trans (by gcongr; exact w_succ_le hj)
      _ ≤ _ := by
        have : 0 ≤ e1 * w x (j + 1) := by positivity
        rw [add_mul]; linarith

end ExcursionCoverage

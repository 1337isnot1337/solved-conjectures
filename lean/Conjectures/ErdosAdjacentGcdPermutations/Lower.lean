import Conjectures.ErdosAdjacentGcdPermutations.Scale
import Conjectures.ErdosAdjacentGcdPermutations.Finite

/-!
# Lower bound of Appendix B.1

A partition of the smooth numbers up to `M` is copied to all rough multiples, and the remaining
integers are singletons.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology
open scoped ENNReal

open Classical in
/-- The set `S` of integers from `1` to `M` with no prime factor greater than `j`. -/
noncomputable def sset (j M : ℕ) : Finset ℕ := (Icc 1 M).filter (Smooth j)

/-- The density `τ` of the integers whose smooth part is not in `S`. -/
noncomputable def tauB (j M : ℕ) : ℝ := 1 - delta j * ∑ s ∈ sset j M, 1 / (s : ℝ)

/-- `Q = δ * F` with `F` the least cost of a partition of `S`. -/
noncomputable def QB (j M : ℕ) : ℝ := delta j * minCost (sset j M)

/-- `C = Q + 2 * τ`. -/
noncomputable def CB (j M : ℕ) : ℝ := QB j M + 2 * tauB j M

lemma mem_sset {j M s : ℕ} : s ∈ sset j M ↔ s ≤ M ∧ Smooth j s := by
  classical
  simp only [sset, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩

lemma zero_notMem_sset (j M : ℕ) : 0 ∉ sset j M := fun h =>
  absurd (mem_sset.1 h).2.1 (lt_irrefl 0)

/-- Extension of successor data on `S` to all rough multiples. -/
noncomputable def lift {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) : Part := by
  classical
  have hpos : ∀ n, 0 < sp j n := fun n => (sp_smooth j n).1
  have hnx : ∀ n, sp j n ∈ sset j M → P.nx (sp j n) ≠ 0 → 0 < n →
      sp j (rp j n * P.nx (sp j n)) = P.nx (sp j n) ∧ rp j (rp j n * P.nx (sp j n)) = rp j n :=
    fun n hn h hn0 =>
      have h1 := (mem_sset.1 (P.mem _ hn h)).2
      ⟨sp_mul (rp_rough j hn0) h1, rp_mul (rp_rough j hn0) h1⟩
  have hzero : rp j 0 = 0 := by simp [rp]
  have key : ∀ n, (if sp j n ∈ sset j M then rp j n * P.nx (sp j n) else 0) ≠ 0 →
      0 < n ∧ sp j n ∈ sset j M ∧ P.nx (sp j n) ≠ 0 := by
    intro n h
    by_cases hs : sp j n ∈ sset j M
    · rw [ite_eq_left hs] at h
      refine ⟨Nat.pos_of_ne_zero ?_, hs, right_ne_zero_of_mul h⟩
      rintro rfl
      exact left_ne_zero_of_mul h hzero
    · exact absurd (ite_eq_right hs) h
  have hle : ∀ n, n ≤ M * (if sp j n ∈ sset j M then rp j n * P.lab (sp j n) else n) := by
    intro n
    by_cases hs : sp j n ∈ sset j M
    · rw [ite_eq_left hs]
      calc n = rp j n * sp j n := (rp_mul_sp j n).symm
        _ ≤ rp j n * (M * P.lab (sp j n)) := by
            refine Nat.mul_le_mul_left _ ((mem_sset.1 hs).1.trans ?_)
            exact Nat.le_mul_of_pos_right _ (P.lab_pos _ hs)
        _ = _ := by ring
    · rw [ite_eq_right hs]
      exact Nat.le_mul_of_pos_left _ hM
  exact
  { nxt := fun n => if sp j n ∈ sset j M then rp j n * P.nx (sp j n) else 0
    lab := fun n => if sp j n ∈ sset j M then rp j n * P.lab (sp j n) else n
    rk := fun n => P.rk (sp j n)
    zero := by simp [hzero]
    inj := by
      intro m n h e
      obtain ⟨a1, a2, a3⟩ := key m h
      obtain ⟨b1, b2, b3⟩ := key n (e ▸ h)
      rw [ite_eq_left a2, ite_eq_left b2] at e
      obtain ⟨c1, c2⟩ := hnx m a2 a3 a1
      obtain ⟨d1, d2⟩ := hnx n b2 b3 b1
      rw [e, d1] at c1
      rw [e, d2] at c2
      have h1 := P.inj _ a2 _ b2 a3 c1.symm
      rw [← rp_mul_sp j m, ← rp_mul_sp j n, h1, c2]
    rk_nxt := by
      intro n h
      obtain ⟨a1, a2, a3⟩ := key n h
      simp only [a2, ite_true]
      rw [(hnx n a2 a3 a1).1]
      exact P.rk_nx _ a2 a3
    lab_nxt := by
      intro n h
      obtain ⟨a1, a2, a3⟩ := key n h
      simp only [a2, ite_true]
      rw [(hnx n a2 a3 a1).1, (hnx n a2 a3 a1).2, ite_eq_left (P.mem _ a2 a3), P.lab_nx _ a2 a3]
    gcd_ge := by
      intro n _ h
      obtain ⟨a1, a2, a3⟩ := key n h
      simp only [a2, ite_true]
      conv_rhs => rw [← rp_mul_sp j n]
      rw [sp_mul (rp_rough j a1) (sp_smooth j n), rp_mul (rp_rough j a1) (sp_smooth j n),
        Nat.gcd_mul_left]
      exact Nat.mul_le_mul_left _ (P.gcd_ge _ a2 a3)
    lab_le := by
      intro n _
      by_cases hs : sp j n ∈ sset j M
      · simp only [hs, ite_true]
        conv_rhs => rw [← rp_mul_sp j n]
        exact Nat.mul_le_mul_left _ (P.lab_le _ hs)
      · simp only [hs, ite_false, le_refl]
    fin := fun u => (Set.finite_Iic (M * u)).subset fun n hn =>
      (hle n).trans (Nat.mul_le_mul_left _ hn.2) }

lemma lift_nxt {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) {n : ℕ} (hn : sp j n ∈ sset j M) :
    (lift P hM).nxt n = rp j n * P.nx (sp j n) := ite_eq_left hn

lemma lift_nxt' {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) {n : ℕ} (hn : sp j n ∉ sset j M) :
    (lift P hM).nxt n = 0 := ite_eq_right hn

lemma lift_lab {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) {n : ℕ} (hn : sp j n ∈ sset j M) :
    (lift P hM).lab n = rp j n * P.lab (sp j n) := ite_eq_left hn

lemma lift_lab' {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) {n : ℕ} (hn : sp j n ∉ sset j M) :
    (lift P hM).lab n = n := ite_eq_right hn

lemma lift_scaled {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) : (lift P hM).Scaled j M where
  rp_nxt n h := by
    by_cases hs : sp j n ∈ sset j M
    · rw [lift_nxt P hM hs] at h ⊢
      have hn : 0 < n := by
        refine Nat.pos_of_ne_zero ?_
        rintro rfl
        exact left_ne_zero_of_mul h (by simp [rp])
      exact rp_mul (rp_rough j hn) (mem_sset.1 (P.mem _ hs (right_ne_zero_of_mul h))).2
    · exact absurd (lift_nxt' P hM hs) h
  nxt_mul r s hr hs := by
    have h1 := sp_rough_mul hr hs
    by_cases h : sp j s ∈ sset j M
    · rw [lift_nxt P hM h, lift_nxt P hM (h1.symm ▸ h), h1, rp_rough_mul hr hs, mul_assoc]
    · rw [lift_nxt' P hM h, lift_nxt' P hM (h1.symm ▸ h), mul_zero]
  lab_mul r s hr hs := by
    have h1 := sp_rough_mul hr hs
    by_cases h : sp j s ∈ sset j M
    · rw [lift_lab P hM h, lift_lab P hM (h1.symm ▸ h), h1, rp_rough_mul hr hs, mul_assoc]
    · rw [lift_lab' P hM h, lift_lab' P hM (h1.symm ▸ h)]
  bound n _ := by
    by_cases h : sp j n ∈ sset j M
    · rw [lift_lab P hM h]
      calc n = rp j n * sp j n := (rp_mul_sp j n).symm
        _ ≤ rp j n * (M * P.lab (sp j n)) := by
            refine Nat.mul_le_mul_left _ ((mem_sset.1 h).1.trans ?_)
            exact Nat.le_mul_of_pos_right _ (P.lab_pos _ h)
        _ = _ := by ring
    · rw [lift_lab' P hM h]
      exact Nat.le_mul_of_pos_left _ hM

lemma rough_one (j : ℕ) : Rough j 1 :=
  ⟨one_pos, fun _ hp _ hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)⟩

lemma smooth_sp {j s : ℕ} (hs : Smooth j s) : sp j s = s ∧ rp j s = 1 := by
  have h1 := sp_mul (rough_one j) hs
  have h2 := rp_mul (rough_one j) hs
  rw [one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Limiting cost of the extended partition. -/
lemma lift_dens {j M : ℕ} (P : SPart (sset j M)) (hM : 1 ≤ M) :
    (lift P hM).dens j = delta j * P.cost + 2 * tauB j M := by
  classical
  have h1 : HasSum (fun s => if s ∈ sset j M then (wn (P.nx s) : ℝ) / P.lab s - 2 * (1 / s) else 0)
      (∑ s ∈ sset j M, ((wn (P.nx s) : ℝ) / P.lab s - 2 * (1 / s))) := by
    have h2 := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := sset j M)
      (f := fun s => if s ∈ sset j M then (wn (P.nx s) : ℝ) / P.lab s - 2 * (1 / s) else 0)
      fun s hs => ite_eq_right hs
    convert h2 using 1
    exact Finset.sum_congr rfl fun s hs => (ite_eq_left hs).symm
  have h3 := ((hasSum_smooth j).mul_left 2).add h1
  have h4 : (lift P hM).mass j =
      2 * (1 / delta j) + ∑ s ∈ sset j M, ((wn (P.nx s) : ℝ) / P.lab s - 2 * (1 / s)) := by
    rw [Part.mass, ← h3.tsum_eq]
    refine tsum_congr fun s => ?_
    by_cases hs : Smooth j s
    · obtain ⟨e1, e2⟩ := smooth_sp hs
      simp only [Set.indicator, Set.mem_ofPred_eq, hs, ite_true]
      by_cases hS : s ∈ sset j M
      · have hS' : sp j s ∈ sset j M := e1.symm ▸ hS
        rw [ite_eq_left hS, Part.w, lift_nxt P hM hS', lift_lab P hM hS', e1, e2, one_mul, one_mul,
          wn]
        ring
      · have hS' : sp j s ∉ sset j M := e1.symm ▸ hS
        rw [ite_eq_right hS, Part.w, lift_nxt' P hM hS', lift_lab' P hM hS']
        simp [div_eq_mul_inv]
    · have hS : s ∉ sset j M := fun h => hs (mem_sset.1 h).2
      simp [Set.indicator, hs, hS]
  have h5 := (delta_pos j).ne'
  rw [Part.dens, h4, Finset.sum_sub_distrib, ← Finset.mul_sum, tauB, SPart.cost]
  field_simp
  ring

lemma tauB_nonneg (j M : ℕ) : 0 ≤ tauB j M := by
  classical
  have h1 := sum_le_hasSum (sset j M) (fun s _ => Set.indicator_nonneg
    (fun s _ => by positivity) s) (hasSum_smooth j)
  have h2 : ∑ s ∈ sset j M, Set.indicator {s | Smooth j s} (fun s : ℕ => 1 / (s : ℝ)) s =
      ∑ s ∈ sset j M, 1 / (s : ℝ) :=
    Finset.sum_congr rfl fun s hs => Set.indicator_of_mem
      (show s ∈ {s | Smooth j s} from (mem_sset.1 hs).2) _
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (delta_pos j).le
  rw [mul_one_div_cancel (delta_pos j).ne'] at h3
  unfold tauB
  linarith

/-- `1 - τ ≤ Q`. -/
lemma le_QB (j M : ℕ) : 1 - tauB j M ≤ QB j M := by
  obtain ⟨ℬ, h1, h2⟩ := exists_minCost (sset j M)
  obtain ⟨P, hP⟩ := exists_spart ℬ _ h1 (zero_notMem_sset j M)
  have h3 : ∑ s ∈ sset j M, 1 / (s : ℝ) ≤ minCost (sset j M) := by
    rw [← h2, ← hP]
    refine Finset.sum_le_sum fun s hs => ?_
    have h4 : (0 : ℝ) < P.lab s := by exact_mod_cast P.lab_pos s hs
    have h5 : (P.lab s : ℝ) ≤ s := by exact_mod_cast P.lab_le s hs
    have h6 : (1 : ℝ) ≤ wn (P.nx s) := by
      unfold wn
      split_ifs <;> norm_num
    exact div_le_div₀ (by linarith) h6 h4 h5
  have := mul_le_mul_of_nonneg_left h3 (delta_pos j).le
  unfold tauB QB
  linarith

/-- `Q ≤ 2 * (1 - τ)`. -/
lemma QB_le (j M : ℕ) : QB j M ≤ 2 * (1 - tauB j M) := by
  have h1 := minCost_le (singletons_partition (sset j M))
  have h2 : cost ((sset j M).toList.map fun s => [s]) = 2 * ∑ s ∈ sset j M, 1 / (s : ℝ) := by
    rw [cost, List.map_map, Finset.mul_sum, ← Finset.sum_map_toList]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp, List.length_singleton, blockGcd]
    push_cast
    ring
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h1 (delta_pos j).le
  unfold tauB QB
  linarith

lemma one_le_CB (j M : ℕ) : 1 ≤ CB j M := by
  have h1 := le_QB j M
  have h2 := tauB_nonneg j M
  unfold CB
  linarith

lemma CB_le {j M : ℕ} : CB j M ≤ 2 := by
  have := QB_le j M
  unfold CB
  linarith

/-- A scaled partition with limiting cost `C`. -/
lemma exists_scaled (j : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ P : Part, P.Scaled j M ∧ P.dens j = CB j M := by
  obtain ⟨ℬ, h1, h2⟩ := exists_minCost (sset j M)
  obtain ⟨P, hP⟩ := exists_spart ℬ _ h1 (zero_notMem_sset j M)
  exact ⟨lift P hM, lift_scaled P hM, by rw [lift_dens, hP, h2]; rfl⟩

/-- **Appendix B.1, lower bound**: `1 / C ≤ γ`. -/
theorem lower_bound (j : ℕ) {M : ℕ} (hM : 1 ≤ M) : ENNReal.ofReal (1 / CB j M) ≤ gam := by
  obtain ⟨P, h1, h2⟩ := exists_scaled j hM
  have hlim := h1.H_tendsto
  rw [h2] at hlim
  obtain ⟨π, hπ⟩ := P.realize (lt_of_lt_of_le one_pos (one_le_CB j M)) fun β hβ => by
    filter_upwards [hlim.eventually_lt_const hβ, eventually_gt_atTop 0] with u h3 h4
    exact ((div_lt_iff₀ (by exact_mod_cast h4)).1 h3).le
  exact hπ.trans (le_iSup L π)

end ErdosAdjacentGcdPermutations

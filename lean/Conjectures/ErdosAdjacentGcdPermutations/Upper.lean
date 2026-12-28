import Conjectures.ErdosAdjacentGcdPermutations.Basic
import Conjectures.ErdosAdjacentGcdPermutations.ListIneq
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The universal upper bound `13 / 24`

Appendix A.4: the finite inequality is applied to consecutive lists of a fixed length, and the
reciprocals of all integers up to `c * N` are compared with a harmonic sum.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology
open scoped ENNReal

/-- A permutation of the positive integers written as a function on `ℕ` (with `0 ↦ 0`), whose
adjacent gcds satisfy `c * i ≤ gcd` from index `I` on. -/
structure LowSeq (A : ℕ → ℕ) (c : ℝ) (I : ℕ) : Prop where
  inj : Function.Injective A
  pos : ∀ i, 0 < i → 0 < A i
  surj : ∀ n, 0 < n → ∃ i, 0 < i ∧ A i = n
  hI : 1 ≤ I
  hc : 0 < c
  low : ∀ i, I ≤ i → c * i ≤ Nat.gcd (A i) (A (i + 1))

lemma exists_lowSeq {a : Equiv.Perm ℕ+} {c : ℝ} (hc : 0 < c) (h : ENNReal.ofReal c < L a) (J : ℕ) :
    ∃ A I, J ≤ I ∧ LowSeq A c I := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_of_lt_L h)
  let A : ℕ → ℕ := fun i => if h : 0 < i then (a ⟨i, h⟩ : ℕ) else 0
  have hA : ∀ i (h : 0 < i), A i = a ⟨i, h⟩ := fun i h => dite_eq_left h
  have hA0 : A 0 = 0 := dite_eq_right (lt_irrefl 0)
  have hpos : ∀ i, 0 < i → 0 < A i := fun i hi => by rw [hA i hi]; exact PNat.pos _
  refine ⟨A, max J N, le_max_left _ _, ⟨fun i j hij => ?_, hpos, fun n hn => ?_,
    le_trans N.pos (le_max_right _ _), hc, fun i hi => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · have := hpos j hj
      omega
    · have := hpos i hi
      omega
    · rw [hA i hi, hA j hj] at hij
      exact congrArg PNat.val (a.injective (PNat.eq hij))
  · refine ⟨a.symm ⟨n, hn⟩, PNat.pos _, ?_⟩
    rw [hA _ (PNat.pos _)]
    exact congrArg PNat.val (a.apply_symm_apply (⟨n, hn⟩ : ℕ+))
  · have h1 : (N : ℕ) ≤ i := (le_max_right _ _).trans hi
    have h0 : 0 < i := lt_of_lt_of_le N.pos h1
    have h2 := hN (⟨i, h0⟩ : ℕ+) h1
    rw [hA i h0, hA (i + 1) (by omega)]
    exact h2.le

/-- To bound `L` above it suffices to bound `c` in every eventual inequality `c * i ≤ gcd`. -/
lemma L_le_of_lowSeq {β : ℝ} (hβ : 0 ≤ β) (J : ℕ)
    (h : ∀ A c I, J ≤ I → LowSeq A c I → c ≤ β) (a : Equiv.Perm ℕ+) : L a ≤ ENNReal.ofReal β := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, h1, h2⟩ := exists_between hlt
  have hyt : y ≠ ∞ := ne_top_of_lt h2
  have h3 : β < y.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hβ hyt).1 h1
  rw [← ENNReal.ofReal_toReal hyt] at h2
  obtain ⟨A, I, hI, hA⟩ := exists_lowSeq (lt_of_le_of_lt hβ h3) h2 J
  exact absurd (h A _ I hI hA) (not_le.2 h3)

namespace LowSeq

variable {A : ℕ → ℕ} {c : ℝ} {I : ℕ}

lemma le_val (h : LowSeq A c I) {i : ℕ} (hi : I ≤ i) : c * i ≤ A i := by
  refine (h.low i hi).trans ?_
  exact_mod_cast Nat.le_of_dvd (h.pos i (h.hI.trans hi)) (Nat.gcd_dvd_left _ _)

/-- Every integer up to `c * N` occurs by position `N`. -/
lemma occurs (h : LowSeq A c I) {N n : ℕ} (hN : I ≤ N) (hn : 0 < n) (hnN : (n : ℝ) ≤ c * N) :
    ∃ i, 0 < i ∧ i ≤ N ∧ A i = n := by
  obtain ⟨i, hi, rfl⟩ := h.surj n hn
  refine ⟨i, hi, ?_, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 := h.le_val (hN.trans hlt.le)
  have h2 : (N : ℝ) < i := by exact_mod_cast hlt
  have := mul_lt_mul_of_pos_left h2 h.hc
  linarith

end LowSeq

lemma harmonic_eq_sum (n : ℕ) : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Icc 1 n, 1 / (i : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

lemma sum_Icc_one (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_inv_le (n : ℕ) : ∑ i ∈ Icc 1 n, 1 / (i : ℝ) ≤ 1 + Real.log n := by
  rw [← harmonic_eq_sum]
  exact harmonic_le_one_add_log n

lemma log_le_sum_inv {x : ℝ} (hx : 0 < x) : Real.log x ≤ ∑ i ∈ Icc 1 ⌊x⌋₊, 1 / (i : ℝ) := by
  rw [← harmonic_eq_sum]
  refine le_trans (Real.log_le_log hx ?_) (log_add_one_le_harmonic ⌊x⌋₊)
  push_cast
  exact (Nat.lt_floor_add_one x).le

/-- Comparison of the coefficients of `log K`. -/
lemma coeff_le {C β γ : ℝ} {K₀ : ℕ} (h : ∀ K : ℕ, K₀ ≤ K → γ * Real.log K ≤ C + β * Real.log K) : γ ≤ β := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK1, hK2⟩ := ((h1.eventually_gt_atTop (C / (γ - β))).and (eventually_ge_atTop K₀)).exists
  have h2 := h K hK2
  have h3 := (div_lt_iff₀ (sub_pos.2 hlt)).1 hK1
  linarith

/-- The finite inequality for `b` consecutive entries starting at position `i`. -/
lemma block_sum {A : ℕ → ℕ} {c : ℝ} {I : ℕ} (h : LowSeq A c I) {i : ℕ} (hi : I ≤ i) (b : ℕ) :
    ∑ k ∈ range b, 1 / (A (i + k) : ℝ) ≤ 13 / 24 * (b + 1) / c * (1 / i) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast h.hI.trans hi
  have hci : 0 < c * i := mul_pos h.hc hi0
  set d := ⌈c * i⌉₊ with hd
  have hd0 : 0 < d := Nat.ceil_pos.2 hci
  have hle : ∀ k, c * i ≤ c * ((i + k : ℕ) : ℝ) := fun k => by
    have := h.hc
    gcongr
    omega
  have hgood : Good d ((List.range b).map fun k => A (i + k)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Lk, List.isChain_map]
      refine (List.isChain_range (fun m n => d ≤ Nat.gcd (A (i + m)) (A (i + n))) b).2 fun m _ => ?_
      exact Nat.ceil_le.2 ((hle m).trans (h.low _ (by omega)))
    · exact List.Nodup.map (fun m n hmn => by have := h.inj hmn; omega) List.nodup_range
    · intro v hv
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
      exact Nat.ceil_le.2 ((hle k).trans (h.le_val (by omega)))
  have h1 := good_sum hd0 _ hgood
  have h2 : wsum d ((List.range b).map fun k => A (i + k)) =
      d * ∑ k ∈ range b, 1 / (A (i + k) : ℝ) := by
    rw [wsum, List.map_map, Finset.mul_sum, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [wt, div_eq_mul_inv]
  rw [h2, List.length_map, List.length_range] at h1
  have h3 : (0 : ℝ) ≤ ∑ k ∈ range b, 1 / (A (i + k) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h4 : c * i * ∑ k ∈ range b, 1 / (A (i + k) : ℝ) ≤ 13 / 24 * (b + 1) :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) h3).trans h1
  have hc := h.hc
  rw [div_mul_div_comm, mul_one, le_div_iff₀ hci]
  linarith

lemma LowSeq.le_upper {A : ℕ → ℕ} {c : ℝ} {I : ℕ} (h : LowSeq A c I) : c ≤ 13 / 24 := by
  have hc := h.hc
  -- the estimate for a fixed block length `b`
  have key : ∀ b : ℕ, 1 ≤ b → 1 ≤ 13 / 24 * ((b : ℝ) + 1) / c * (1 / b) := by
    intro b hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    set β := 13 / 24 * ((b : ℝ) + 1) / c with hβ
    have hβ0 : 0 < β := by positivity
    set C0 := ∑ i ∈ range I, 1 / (A i : ℝ) with hC0
    refine coeff_le (K₀ := 1) (C := C0 + β * (1 + 1 / b) - Real.log c) fun K hK => ?_
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    -- all integers up to `c * K` occur among the first `I + K * b` positions
    have h1 : ∑ n ∈ Icc 1 ⌊c * K⌋₊, 1 / (n : ℝ) ≤ ∑ i ∈ range (I + b * K), 1 / (A i : ℝ) := by
      have h2 : Icc 1 ⌊c * K⌋₊ ⊆ (range (I + b * K)).image A := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
        have hKb : K ≤ b * K := Nat.le_mul_of_pos_left K hb
        have h3 : (n : ℝ) ≤ c * ((I + b * K - 1 : ℕ) : ℝ) := by
          refine ((Nat.le_floor_iff (by positivity)).1 hn2).trans ?_
          have := h.hI
          gcongr
          omega
        obtain ⟨i, -, hi, rfl⟩ := h.occurs (N := I + b * K - 1) (by omega) hn1 h3
        have := h.hI
        exact mem_image_of_mem _ (mem_range.2 (by omega))
      calc _ ≤ ∑ n ∈ (range (I + b * K)).image A, 1 / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity
        _ = _ := Finset.sum_image fun _ _ _ _ hxy => h.inj hxy
    have h2 : ∑ i ∈ range (I + b * K), 1 / (A i : ℝ) =
        C0 + ∑ k ∈ range K, ∑ l ∈ range b, 1 / (A (I + b * k + l) : ℝ) := by
      clear h1 hK hK0
      induction K with
      | zero => simp [hC0]
      | succ K ih =>
        rw [Finset.sum_range_succ (n := K), ← add_assoc, ← ih, mul_add, mul_one, ← add_assoc,
          Finset.sum_range_add]
    have h3 : ∀ k ∈ range K, ∑ l ∈ range b, 1 / (A (I + b * k + l) : ℝ) ≤
        β * (1 / ((I + b * k : ℕ) : ℝ)) := fun k _ => block_sum h (by omega) b
    have h4 : ∑ k ∈ range K, 1 / ((I + b * k : ℕ) : ℝ) ≤ 1 + 1 / b * (1 + Real.log K) := by
      obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
      rw [Finset.sum_range_succ', add_comm]
      have h5 : (1 : ℝ) / ((I + b * 0 : ℕ) : ℝ) ≤ 1 := by
        have : (1 : ℝ) ≤ I := by exact_mod_cast h.hI
        rw [mul_zero, add_zero]
        exact (div_le_one (by linarith)).2 this
      have h6 : ∑ k ∈ range J, 1 / ((I + b * (k + 1) : ℕ) : ℝ) ≤
          1 / b * ∑ i ∈ Icc 1 J, 1 / (i : ℝ) := by
        rw [sum_Icc_one, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_div_comm, one_mul]
        gcongr
        push_cast
        have : (0 : ℝ) ≤ I := Nat.cast_nonneg _
        linarith
      have h7 : ∑ i ∈ Icc 1 J, 1 / (i : ℝ) ≤ 1 + Real.log ((J + 1 : ℕ) : ℝ) := by
        refine le_trans ?_ (sum_inv_le (J + 1))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
          fun _ _ _ => by positivity
      have h8 : 1 / (b : ℝ) * ∑ i ∈ Icc 1 J, 1 / (i : ℝ) ≤
          1 / b * (1 + Real.log ((J + 1 : ℕ) : ℝ)) := by gcongr
      linarith
    have h5 := Finset.sum_le_sum h3
    rw [← Finset.mul_sum] at h5
    have h6 := mul_le_mul_of_nonneg_left h4 hβ0.le
    have h7 := log_le_sum_inv (mul_pos hc hK0)
    rw [Real.log_mul hc.ne' hK0.ne'] at h7
    rw [h2] at h1
    have h8 : β * (1 + 1 / b * (1 + Real.log K)) = β * (1 + 1 / b) + β * (1 / b) * Real.log K := by
      ring
    linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb⟩ := exists_nat_gt (13 / 24 / (c - 13 / 24))
  have hb0 : (0 : ℝ) < b := lt_trans (div_pos (by norm_num) (by linarith)) hb
  have h1 := key b (by exact_mod_cast hb0)
  have h2 := (div_lt_iff₀ (by linarith : 0 < c - 13 / 24)).1 hb
  rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)] at h1
  linarith

/-- **Appendix A.**  Every permutation of the positive integers satisfies `L a ≤ 13 / 24`. -/
theorem L_le_upper (a : Equiv.Perm ℕ+) : L a ≤ 13 / 24 := by
  have := L_le_of_lowSeq (by norm_num : (0 : ℝ) ≤ 13 / 24) 0 (fun A c I _ h => h.le_upper) a
  rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at this

end ErdosAdjacentGcdPermutations

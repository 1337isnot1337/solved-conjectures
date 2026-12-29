import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compatible division on the circle

Section 3 of the proof. Let `x n` be real numbers, for positive integers `n`, with
`m x (m n) ≡ x n (mod 1)` for all positive `m, n`. If no `x n` lies in a fixed nonempty open
interval modulo one, then `x n ≡ s / n (mod 1)` for a single real `s`.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology

local notation "𝕋" => UnitAddCircle

theorem coe_eq_coe_iff' {x y : ℝ} : (x : 𝕋) = (y : 𝕋) ↔ ∃ k : ℤ, x - y = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

/-- A point all of whose positive multiples avoid an interval of length `b - a` is a torsion
point of order at most `⌈1 / (b - a)⌉`. -/
theorem torsion_of_avoid {a b : ℝ} (hab : a < b) (ξ : ℝ)
    (h : ∀ m : ℕ, 0 < m → ∀ k : ℤ, (m : ℝ) * ξ + k ∉ Ioo a b) :
    ∃ q : ℕ, 0 < q ∧ q ≤ ⌈1 / (b - a)⌉₊ ∧ ∃ j : ℤ, (q : ℝ) * ξ = j := by
  set Q := ⌈1 / (b - a)⌉₊ with hQ
  have hba : 0 < b - a := by linarith
  have hQpos : 0 < Q := Nat.ceil_pos.2 (by positivity)
  obtain ⟨j, k, hk0, hkQ, hd⟩ := Real.exists_int_int_abs_mul_sub_le ξ hQpos
  have hsmall : |(k : ℝ) * ξ - j| < b - a := by
    refine hd.trans_lt ?_
    have h1 : 1 / (b - a) ≤ Q := Nat.le_ceil _
    rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ hba] at h1
    nlinarith
  lift k to ℕ using hk0.le
  have hsmall' : |(k : ℝ) * ξ - j| < b - a := by exact_mod_cast hsmall
  clear hsmall hd
  set d := (k : ℝ) * ξ - j with hdd
  rcases lt_trichotomy d 0 with hneg | hzero | hpos
  · exfalso
    set c : ℤ := -⌈b⌉ - 1
    have hc : b + c < 0 := by
      have := Int.le_ceil b; push_cast [c]; linarith
    set l : ℕ := ⌊(b + c) / d⌋₊ + 1
    have hq : 0 < (b + c) / d := div_pos_of_neg_of_neg hc hneg
    have hl1 : (b + c) / d < l := by
      have := Nat.lt_floor_add_one ((b + c) / d); push_cast [l]; exact this
    have hl2 : ((l : ℝ) - 1) ≤ (b + c) / d := by
      have := Nat.floor_le hq.le; push_cast [l]; linarith
    have e1 : (l : ℝ) * d < b + c := by
      rwa [div_lt_iff_of_neg hneg] at hl1
    have e2 : b + c ≤ ((l : ℝ) - 1) * d := by
      rwa [le_div_iff_of_neg hneg] at hl2
    have habs : -d < b - a := by rw [abs_of_neg hneg] at hsmall'; exact hsmall'
    refine h (l * k) (Nat.mul_pos (Nat.succ_pos _) (by exact_mod_cast hk0)) (-(l * j) - c) ?_
    push_cast
    constructor <;> nlinarith
  · refine ⟨k, by exact_mod_cast hk0, by exact_mod_cast hkQ, j, by linarith⟩
  · exfalso
    set c : ℤ := ⌊-a⌋ + 1
    have hc : 0 < a + c := by
      have := Int.lt_floor_add_one (-a); push_cast [c]; linarith
    set l : ℕ := ⌊(a + c) / d⌋₊ + 1
    have hq : 0 < (a + c) / d := div_pos hc hpos
    have hl1 : (a + c) / d < l := by
      have := Nat.lt_floor_add_one ((a + c) / d); push_cast [l]; exact this
    have hl2 : ((l : ℝ) - 1) ≤ (a + c) / d := by
      have := Nat.floor_le hq.le; push_cast [l]; linarith
    have e1 : a + c < (l : ℝ) * d := by
      rwa [div_lt_iff₀ hpos] at hl1
    have e2 : ((l : ℝ) - 1) * d ≤ a + c := by
      rwa [le_div_iff₀ hpos] at hl2
    have habs : d < b - a := by rw [abs_of_pos hpos] at hsmall'; exact hsmall'
    refine h (l * k) (Nat.mul_pos (Nat.succ_pos _) (by exact_mod_cast hk0)) (-(l * j) - c) ?_
    push_cast
    constructor <;> nlinarith

/-- **Section 3.** Compatible division on the circle. -/
theorem circle_division (x : ℕ → ℝ)
    (hc : ∀ m n : ℕ, 0 < m → 0 < n → ∃ k : ℤ, (m : ℝ) * x (m * n) - x n = k)
    {a b : ℝ} (hab : a < b) (hav : ∀ n : ℕ, 0 < n → ∀ k : ℤ, x n + k ∉ Ioo a b) :
    ∃ s : ℝ, ∀ n : ℕ, 0 < n → ∃ k : ℤ, x n - s / n = k := by
  set y : ℕ → 𝕋 := fun n => (x n : 𝕋) with hy
  have comp : ∀ m n : ℕ, 0 < m → 0 < n → m • y (m * n) = y n := by
    intro m n hm hn
    obtain ⟨k, hk⟩ := hc m n hm hn
    simp only [hy, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    exact coe_eq_coe_iff'.2 ⟨k, hk⟩
  set O : Set 𝕋 := (fun r : ℝ => (r : 𝕋)) '' Ioo a b with hO
  have hOo : IsOpen O := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hOy : ∀ n, 0 < n → y n ∉ O := by
    rintro n hn ⟨r, hr, e⟩
    obtain ⟨k, hk⟩ := coe_eq_coe_iff'.1 e
    exact hav n hn k (by rw [show x n + k = r by linarith]; exact hr)
  set F : ℕ → Set 𝕋 := fun N => {z | ∃ n, 0 < n ∧ N.factorial ∣ n ∧ z = y n} with hF
  set E : Set 𝕋 := ⋂ N, closure (F N) with hE
  have Fanti : ∀ N, F (N + 1) ⊆ F N := by
    rintro N z ⟨n, hn, hd, rfl⟩
    exact ⟨n, hn, (Nat.factorial_dvd_factorial (Nat.le_succ N)).trans hd, rfl⟩
  have Fanti' : Antitone F := antitone_nat_of_succ_le Fanti
  have closF : ∀ N, closure (F N) ⊆ Oᶜ := by
    intro N
    refine closure_minimal ?_ hOo.isClosed_compl
    rintro z ⟨n, hn, -, rfl⟩
    exact hOy n hn
  -- multiplication by `m` maps `E` into itself
  have smulE : ∀ m : ℕ, 0 < m → ∀ e ∈ E, m • e ∈ E := by
    intro m hm e he
    simp only [hE, mem_iInter] at he ⊢
    intro N
    have hcont : Continuous fun z : 𝕋 => m • z := continuous_const_smul _
    have hsub : (fun z : 𝕋 => m • z) '' F (N + m) ⊆ F N := by
      rintro _ ⟨z, ⟨n, hn, hd, rfl⟩, rfl⟩
      have h1 : N.factorial * m ∣ (N + m).factorial :=
        (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hm le_rfl)).trans
          (Nat.factorial_mul_factorial_dvd_factorial_add N m)
      obtain ⟨r, rfl⟩ := h1.trans hd
      have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hNr : 0 < N.factorial * r := Nat.mul_pos (Nat.factorial_pos N) hr0
      refine ⟨N.factorial * r, hNr, dvd_mul_right _ _, ?_⟩
      have := comp m (N.factorial * r) hm hNr
      rw [← this]; congr 2; ring
    exact closure_mono hsub (map_mem_closure hcont (he (N + m)) fun z hz => mem_image_of_mem _ hz)
  -- every point of `E` is torsion of bounded order
  set Q := ⌈1 / (b - a)⌉₊
  set K := Q.factorial with hK
  have hKpos : 0 < K := Nat.factorial_pos _
  have torsE : ∀ e ∈ E, K • e = 0 := by
    intro e he
    obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective e
    have avoid : ∀ m : ℕ, 0 < m → ∀ k : ℤ, (m : ℝ) * ξ + k ∉ Ioo a b := by
      intro m hm k hk
      have hme := smulE m hm _ he
      have : (m • (ξ : 𝕋)) ∈ O := by
        refine ⟨m * ξ + k, hk, ?_⟩
        show ((m * ξ + k : ℝ) : 𝕋) = m • (ξ : 𝕋)
        have hk0 : ((k : ℝ) : 𝕋) = 0 := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨k, by simp⟩
        rw [AddCircle.coe_add, hk0, add_zero, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      rw [hE, mem_iInter] at hme
      exact closF 0 (hme 0) this
    obtain ⟨q, hq0, hqQ, j, hj⟩ := torsion_of_avoid hab ξ avoid
    obtain ⟨r, hr⟩ := Nat.dvd_factorial hq0 hqQ
    have hqe : q • (ξ : 𝕋) = 0 := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hj]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨j, by simp⟩
    have hKr : K = q * r := hr
    rw [hKr, mul_nsmul, hqe, nsmul_zero]
  -- some factorial tail has `K • y n` close to zero
  have tail : ∃ N, Q ≤ N ∧ ∀ n, 0 < n → N.factorial ∣ n → ‖K • y n‖ < 1 / 10 := by
    by_contra hno
    push Not at hno
    set G : ℕ → Set 𝕋 := fun N => closure (F (N + Q)) ∩ {z | 1 / 10 ≤ ‖K • z‖}
    have hGc : ∀ N, IsClosed (G N) := fun N => isClosed_closure.inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_const_smul _)))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed G
      (fun N => inter_subset_inter_left _ (closure_mono (by rw [Nat.add_right_comm]; exact Fanti (N + Q))))
      (fun N => by
        obtain ⟨n, hn, hd, hle⟩ := hno (N + Q) (Nat.le_add_left _ _)
        exact ⟨y n, subset_closure ⟨n, hn, hd, rfl⟩, hle⟩)
      (hGc 0).isCompact (fun N => hGc N)
    simp only [mem_iInter] at hz
    have hzE : z ∈ E := by
      simp only [hE, mem_iInter]
      intro N
      exact closure_mono (Fanti' (Nat.le_add_right N Q)) (hz N).1
    have := (hz 0).2
    rw [Set.mem_ofPred_eq, torsE z hzE, norm_zero] at this
    norm_num at this
  obtain ⟨N, hQN, hN⟩ := tail
  obtain ⟨M, hM⟩ : K ∣ N.factorial := Nat.factorial_dvd_factorial hQN
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hM; exact (Nat.factorial_pos N).ne' hM
  have small : ∀ n, 0 < n → ‖y (M * n)‖ < 1 / 10 := by
    intro n hn
    have hMn : 0 < M * n := Nat.mul_pos hMpos hn
    rw [← comp K (M * n) hKpos hMn, ← mul_assoc, ← hM]
    exact hN _ (Nat.mul_pos (Nat.factorial_pos N) hn) (dvd_mul_right _ _)
  -- real representatives
  set r : ℕ → ℝ := fun n => x (M * n) - round (x (M * n)) with hr
  have hr_small : ∀ n, 0 < n → |r n| < 1 / 10 := by
    intro n hn
    have := small n hn
    rwa [UnitAddCircle.norm_eq] at this
  have hrc : ∀ m n : ℕ, 0 < m → 0 < n → ∃ k : ℤ, (m : ℝ) * r (m * n) - r n = k := by
    intro m n hm hn
    obtain ⟨k, hk⟩ := hc m (M * n) hm (Nat.mul_pos hMpos hn)
    refine ⟨k - m * round (x (M * (m * n))) + round (x (M * n)), ?_⟩
    simp only [hr]
    rw [show M * (m * n) = m * (M * n) by ring]
    push_cast
    linarith
  have int_zero : ∀ (k : ℤ) (t : ℝ), |t| < 1 → t = k → t = 0 := by
    intro k t ht e
    rw [e] at ht ⊢
    have : |k| < 1 := by exact_mod_cast ht
    have : k = 0 := Int.abs_lt_one_iff.1 this
    simp [this]
  have half : ∀ n, 0 < n → r (2 * n) = r n / 2 := by
    intro n hn
    obtain ⟨k, hk⟩ := hrc 2 n two_pos hn
    have h1 := hr_small (2 * n) (by positivity)
    have h2 := hr_small n hn
    have : (2 : ℝ) * r (2 * n) - r n = 0 := by
      refine int_zero k _ ?_ (by exact_mod_cast hk)
      rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
    linarith
  have pow2 : ∀ k n, 0 < n → r (2 ^ k * n) = r n / 2 ^ k := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, half _ (by positivity), ih n hn, pow_succ]
      field_simp
  have key : ∀ m : ℕ, 0 < m → (m : ℝ) * r m = r 1 := by
    intro m hm
    have bound : |(m : ℝ) * r m - r 1| ≤ m + 1 := by
      have h1 := hr_small m hm
      have h2 := hr_small 1 one_pos
      rw [abs_lt] at h1 h2
      rw [abs_le]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      constructor <;> nlinarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (m : ℝ) + 1 < 2 ^ k := pow_unbounded_of_one_lt _ one_lt_two
    obtain ⟨j, hj⟩ := hrc m (2 ^ k) hm (by positivity)
    have e : (m : ℝ) * r (m * 2 ^ k) - r (2 ^ k) = ((m : ℝ) * r m - r 1) / 2 ^ k := by
      have h1 := pow2 k m hm
      have h2 := pow2 k 1 one_pos
      rw [mul_one] at h2
      rw [mul_comm m (2 ^ k), h1, h2]
      ring
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have habs : |((m : ℝ) * r m - r 1) / 2 ^ k| < 1 := by
      rw [abs_div, abs_of_pos h2, div_lt_one h2]
      linarith
    have := int_zero j _ habs (by rw [← e]; exact hj)
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · linarith
  refine ⟨M * r 1, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := hc M n hMpos hn
  refine ⟨M * round (x (M * n)) - k, ?_⟩
  have e1 : (M : ℝ) * r 1 / n = M * r n := by
    rw [← key n hn]; field_simp
  rw [e1]
  simp only [hr] at *
  push_cast
  linarith

end ContinuedFractionPatternsMultiples

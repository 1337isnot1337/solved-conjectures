import Mathlib.Tactic
import Conjectures.Erdos301Density.Decomp
import Conjectures.Erdos301Density.ComparisonReal

/-!
# Erdős 301: sharp divisor bounds for extremal unit-fraction-free sets

Formalization of `results/erdos-301-density/proof.md`.

For an admissibility condition `P` on finite sets of positive integers that holds for the empty
set and is preserved by subsets and by division by a common positive divisor (`Hereditary P`),
let `fmax P x` be the largest size of an admissible subset of `[1,x]`, and let `Cinf P` be the
infimum over `M ≥ 1` of the finite divisor bounds
`B_M = D_M ∑_{a ∣ M} (g*_M(a) - g*_M(a-1))/a` (`Bbound`). We prove

* `limsup_{n→∞} f(n)/n = C` (`limsup_fmax_div_eq_Cinf`);
* `(1/log N) ∑_{n ≤ N} |f(n)/n - C|/n → 0` (`log_mean_abs_dev_tendsto_zero`);
* `∑_{2 ≤ n ≤ N} (C - f(n)/n)₊/(n log n) ≤ K` with an absolute constant `K`
  (`sum_pos_dev_le`), hence for every `ε > 0` the series of `1/(n log n)` over the
  `n ≥ 2` with `|f(n)/n - C| ≥ ε` converges (`summable_exceptional`);
* the explicit comparison function `B(x)` (`Bfun`) is nonincreasing, tends to `C`, equals a finite
  sum at integers, and `∑_{2 ≤ n ≤ N} |f(n)/n - B(n)|/(n log n) ≤ 2 K + 2`
  (`comparison_function`, `sum_abs_sub_Bfun_le`, `summable_abs_sub_Bfun`);

and instantiate them for Erdős problem 301 (`unitFree`). Avoiding dilates of finite patterns is
also hereditary (`avoidsDilates_hereditary`).
-/

namespace Erdos301Density

open Finset Filter Topology

section General

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

include hP in
/-- `fmax P x` is the largest size of an admissible subset of `{1, …, x}`. -/
theorem fmax_spec (x : ℕ) :
    (∃ A ⊆ Finset.Icc 1 x, P A ∧ A.card = fmax P x) ∧
      ∀ A ⊆ Finset.Icc 1 x, P A → A.card ≤ fmax P x := by
  classical
  constructor
  · obtain ⟨A, hA, hPA, hc⟩ := exists_G hP (fun _ => True) x
    refine ⟨A, fun a ha => ?_, hPA, by rw [hc, fmax_eq_G]⟩
    have h := hA ha
    simp only [Finset.mem_filter] at h
    exact h.1
  · intro A hA hPA
    rw [fmax_eq_G]
    apply card_le_G
    · simpa using hA
    · exact hPA

include hP in
/-- **Theorem (i).** `limsup_{n → ∞} f(n)/n = C`, where `C` is the infimum of the finite
divisor bounds `B_M`. -/
theorem limsup_fmax_div_eq_Cinf :
    Filter.limsup (fun n : ℕ => (fmax P n : ℝ) / n) atTop = Cinf P :=
  limsup_eq hP

include hP in
/-- **Logarithmic mean.** `(1/log N) ∑_{n ≤ N} |f(n)/n - C|/n → 0`. -/
theorem log_mean_abs_dev_tendsto_zero :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n) /
      Real.log N) atTop (𝓝 0) :=
  log_mean_tendsto hP

include hP in
/-- **Summability with an absolute constant.** For every `N₀`,
`∑_{2 ≤ n ≤ N₀} (C - f(n)/n)₊ / (n log n) ≤ Kker`, where `Kker` does not depend on `P`. -/
theorem sum_pos_dev_le (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 2 N₀, max 0 (Cinf P - (fmax P n : ℝ) / n) / (n * Real.log n) ≤ Kker := by
  classical
  have hK0 : 0 ≤ Kker := by
    unfold Kker; have := Zc_nonneg; positivity
  rcases Nat.lt_or_ge N₀ 1 with hN₀ | hN₀
  · have : Finset.Icc 2 N₀ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; exact hK0
  set W : ℕ → ℝ := fun n => ∑ p ∈ Nat.primesLE N₀, ∑ t ∈ Finset.Icc 1 N₀,
    hR P p t * phi p n t with hW
  have hterm : ∀ p ∈ Nat.primesLE N₀, ∀ t, 0 ≤ hR P p t * phi p N₀ t := by
    intro p hp t
    exact mul_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (phi_nonneg _ _ _)
  have hW0 : ∀ n, 0 ≤ W n := by
    intro n
    apply Finset.sum_nonneg; intro p hp; apply Finset.sum_nonneg; intro t _
    exact mul_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (phi_nonneg _ _ _)
  have hpt : ∀ n ∈ Finset.Icc 2 N₀, max 0 (Cinf P - (fmax P n : ℝ) / n) ≤ W n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    apply max_le (hW0 n)
    refine (dev_le hP n (by omega)).trans ?_
    calc ∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t * phi p n t
        ≤ ∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 N₀, hR P p t * phi p n t := by
          apply Finset.sum_le_sum
          intro p hp
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
          · intro t _ _
            exact mul_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (phi_nonneg _ _ _)
      _ ≤ W n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hn.2)
          intro p hp _
          apply Finset.sum_nonneg; intro t _
          exact mul_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (phi_nonneg _ _ _)
  have hlog : ∀ n ∈ Finset.Icc 2 N₀, (0 : ℝ) < n * Real.log n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have := Real.log_pos (show (1 : ℝ) < n by linarith)
    positivity
  calc ∑ n ∈ Finset.Icc 2 N₀, max 0 (Cinf P - (fmax P n : ℝ) / n) / (n * Real.log n)
      ≤ ∑ n ∈ Finset.Icc 2 N₀, W n / (n * Real.log n) :=
        Finset.sum_le_sum (fun n hn => div_le_div_of_nonneg_right (hpt n hn) (hlog n hn).le)
    _ = ∑ p ∈ Nat.primesLE N₀, ∑ t ∈ Finset.Icc 1 N₀,
          hR P p t * ∑ n ∈ Finset.Icc 2 N₀, phi p n t / (n * Real.log n) := by
        simp only [hW, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ ≤ ∑ p ∈ Nat.primesLE N₀, ∑ t ∈ Finset.Icc 1 N₀,
          hR P p t * (Kker * (dprod p / ((t : ℝ) * (t + 1)))) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro t _
        have hpr := Nat.prime_of_mem_primesLE hp
        rcases Nat.lt_or_ge t p with htp | htp
        · rw [hR_eq_zero hpr htp]; simp
        · exact mul_le_mul_of_nonneg_left (kernel p t N₀ hpr htp) (hR_nonneg hP hpr t)
    _ = Kker * ∑ p ∈ Nat.primesLE N₀,
          dprod p * ∑ t ∈ Finset.Icc 1 N₀, hR P p t / ((t : ℝ) * (t + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ ≤ Kker * (Bbound P 1 - Cinf P) :=
        mul_le_mul_of_nonneg_left (chain_total hP N₀ hN₀) hK0
    _ ≤ Kker * 1 := by
        apply mul_le_mul_of_nonneg_left _ hK0
        have h1 : Bbound P 1 ≤ 1 := by
          rw [Bbound_one]
          have := G_le hP (· ∣ 1) 1
          unfold gM
          exact_mod_cast this
        have h2 := Cinf_nonneg hP
        linarith
    _ = Kker := mul_one _

include hP in
/-- `∑_{n ≥ 2} (C - f(n)/n)₊ / (n log n)` converges. -/
theorem summable_pos_dev :
    Summable (fun n : ℕ =>
      if 2 ≤ n then max 0 (Cinf P - (fmax P n : ℝ) / n) / (n * Real.log n) else 0) := by
  classical
  have hnn : ∀ n : ℕ, 0 ≤ (if 2 ≤ n then max 0 (Cinf P - (fmax P n : ℝ) / n) /
      (n * Real.log n) else 0) := by
    intro n
    split_ifs with h
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      have := Real.log_pos (show (1 : ℝ) < n by linarith)
      apply div_nonneg (le_max_left _ _); positivity
    · exact le_rfl
  apply summable_of_sum_range_le hnn (c := Kker)
  intro n
  rw [← Finset.sum_filter]
  refine le_trans ?_ (sum_pos_dev_le hP n)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
    omega
  · intro m hm _
    simp only [Finset.mem_Icc] at hm
    have h := hnn m
    simp only [show 2 ≤ m from hm.1, ↓reduceIte] at h
    exact h

include hP in
/-- **Theorem (ii).** For every `ε > 0`, the series of `1/(n log n)` over the integers
`n ≥ 2` with `|f(n)/n - C| ≥ ε` converges. -/
theorem summable_exceptional {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ =>
      if 2 ≤ n ∧ ε ≤ |(fmax P n : ℝ) / n - Cinf P| then 1 / (n * Real.log n) else 0) := by
  classical
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    (eventually_le_and_frequently_ge hP (ε := ε / 2) (by positivity)).1
  set D : ℕ → ℝ := fun n =>
    if 2 ≤ n then max 0 (Cinf P - (fmax P n : ℝ) / n) / (n * Real.log n) else 0 with hD
  have hDs : Summable D := summable_pos_dev hP
  have hfin : Summable (fun n : ℕ => if n < n₀ then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range n₀)
    intro n hn
    simp only [Finset.mem_range] at hn
    simp [hn]
  have hbound := hfin.add (hDs.mul_left (1 / ε))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbound
  · split_ifs with h
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h.1
      have := Real.log_pos (show (1 : ℝ) < n by linarith)
      positivity
    · exact le_rfl
  · have hD0 : 0 ≤ D n := by
      simp only [hD]
      split_ifs with h
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h
        have := Real.log_pos (show (1 : ℝ) < n by linarith)
        apply div_nonneg (le_max_left _ _); positivity
      · exact le_rfl
    split_ifs with h hlt
    · -- small n
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h.1
      have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : 1 ≤ (n : ℝ) * Real.log n := by nlinarith
      have : 1 / ((n : ℝ) * Real.log n) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact h1
      have : 0 ≤ 1 / ε * D n := by positivity
      linarith
    · -- large n
      push Not at hlt
      have hup := hn₀ n hlt
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h.1
      have hlpos := Real.log_pos (show (1 : ℝ) < n by linarith)
      have hneg : ε ≤ Cinf P - (fmax P n : ℝ) / n := by
        rcases le_or_gt 0 ((fmax P n : ℝ) / n - Cinf P) with hs | hs
        · rw [abs_of_nonneg hs] at h; linarith [h.2]
        · rw [abs_of_neg hs] at h; linarith [h.2]
      have hDn : D n = max 0 (Cinf P - (fmax P n : ℝ) / n) / (n * Real.log n) := by
        simp only [hD, h.1, ↓reduceIte]
      rw [hDn, max_eq_right (by linarith)]
      have : 1 / ε * ((Cinf P - (fmax P n : ℝ) / n) / (n * Real.log n)) =
          ((Cinf P - (fmax P n : ℝ) / n) / ε) * (1 / (n * Real.log n)) := by
        field_simp
      rw [this, zero_add]
      have h1 : 1 ≤ (Cinf P - (fmax P n : ℝ) / n) / ε := by rw [le_div_iff₀ hε]; linarith
      have h0 : 0 ≤ 1 / ((n : ℝ) * Real.log n) := by positivity
      nlinarith
    all_goals
      have := mul_nonneg (show (0 : ℝ) ≤ 1 / ε by positivity) hD0
      linarith

include hP in
/-- **The comparison function.** `B(x) = c₁ - ∑_{p ≤ x} d_p ∫_1^x h_p(t) dt/t²` is nonincreasing,
tends to `C`, and at an integer `N` is the finite sum
`c₁ - ∑_{p ≤ N} d_p ∑_{1 ≤ t < N} h_p(t)/(t(t+1))`. -/
theorem comparison_function :
    Antitone (Bfun P) ∧ Tendsto (Bfun P) atTop (𝓝 (Cinf P)) ∧
      ∀ N : ℕ, Bfun P N = Bbound P 1 - ∑ p ∈ Nat.primesLE N,
        dprod p * ∑ t ∈ Finset.Ico 1 N, hR P p t / ((t : ℝ) * (t + 1)) :=
  ⟨Bfun_antitone hP, tendsto_Bfun hP, Bfun_natCast⟩

include hP in
/-- **Two-sided bound with an absolute constant.** For every `N₀`,
`∑_{2 ≤ n ≤ N₀} |f(n)/n - B(n)| / (n log n) ≤ 2 Kker + 2`, and `Kker` does not depend on `P`. -/
theorem sum_abs_sub_Bfun_le (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 2 N₀, |(fmax P n : ℝ) / n - Bfun P n| / (n * Real.log n) ≤
      2 * Kker + 2 := by
  simp only [Bfun_natCast]
  exact sum_abs_Bcmp_le hP N₀

include hP in
/-- `∑_{n ≥ 2} |f(n)/n - B(n)| / (n log n)` converges. -/
theorem summable_abs_sub_Bfun :
    Summable (fun n : ℕ =>
      if 2 ≤ n then |(fmax P n : ℝ) / n - Bfun P n| / (n * Real.log n) else 0) := by
  simp only [Bfun_natCast]
  exact summable_abs_Bcmp hP

end General

/-! ## Avoiding dilates of finite patterns -/

/-- `A` contains no dilate `k • S`, `k ≥ 1`, of a pattern `S ∈ F`. -/
def avoidsDilates (F : Set (Finset ℕ)) (A : Finset ℕ) : Prop :=
  ∀ S ∈ F, ∀ k : ℕ, 0 < k → ¬ S.image (k * ·) ⊆ A

/-- Avoiding all positive integer dilates of a collection of nonempty finite patterns is a
hereditary condition, so every general theorem above applies to it. -/
theorem avoidsDilates_hereditary (F : Set (Finset ℕ)) (hF : ∀ S ∈ F, S.Nonempty) :
    Hereditary (avoidsDilates F) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S hS k _ h
    obtain ⟨s, hs⟩ := hF S hS
    simpa using h (Finset.mem_image_of_mem _ hs)
  · intro A B hA hBA S hS k hk h
    exact hA S hS k hk (h.trans hBA)
  · intro A d _ hA hd hdvd S hS k hk h
    apply hA S hS (d * k) (Nat.mul_pos hd hk)
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, haA, ha⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem _ hs))
    have : d * k * s = a := by
      rw [mul_assoc, ← ha]; exact Nat.mul_div_cancel' (hdvd a haA)
    show d * k * s ∈ A
    rw [this]; exact haA

/-! ## Erdős problem 301 -/

/-- A finite set `A` is *unit-fraction-free* if no member's reciprocal is the sum of the
reciprocals of two or more other distinct members:
there is no `a ∈ A` and `B ⊆ A \ {a}` with `|B| ≥ 2` and `1/a = ∑_{b ∈ B} 1/b`. -/
def unitFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ B ⊆ A.erase a, 2 ≤ B.card → (1 / (a : ℚ)) ≠ ∑ b ∈ B, 1 / (b : ℚ)

/-- The unit-fraction-free condition is hereditary: it holds for `∅`, passes to subsets, and is
preserved by dividing all members by a common positive divisor. -/
theorem unitFree_hereditary : Hereditary unitFree := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; simp at ha
  · intro A B hA hBA a ha C hC hC2
    exact hA a (hBA ha) C (hC.trans (Finset.erase_subset_erase a hBA)) hC2
  · intro A d hpos hA hd hdvd a' ha' B' hB' hB2 heq
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 ha'
    have hda : a / d * d = a := Nat.div_mul_cancel (hdvd a haA)
    set B := B'.image (· * d) with hB
    have hinj : Set.InjOn (· * d) (B' : Set ℕ) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right hd hxy
    have hBA : B ⊆ A.erase a := by
      intro b hb
      obtain ⟨b', hb'B, rfl⟩ := Finset.mem_image.1 hb
      have hb'' := hB' hb'B
      rw [Finset.mem_erase] at hb''
      obtain ⟨c, hcA, hc⟩ := Finset.mem_image.1 hb''.2
      have hcd : c / d * d = c := Nat.div_mul_cancel (hdvd c hcA)
      rw [Finset.mem_erase]
      constructor
      · intro hba
        apply hb''.1
        rw [← hda] at hba
        exact Nat.eq_of_mul_eq_mul_right hd hba
      · rw [← hc, hcd]; exact hcA
    have hcard : B.card = B'.card := Finset.card_image_of_injOn hinj
    apply hA a haA B hBA (by rw [hcard]; exact hB2)
    rw [hB, Finset.sum_image hinj]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have : ∑ b ∈ B', 1 / ((b * d : ℕ) : ℚ) = (1 / (d : ℚ)) * ∑ b ∈ B', 1 / (b : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      push_cast
      rw [one_div_mul_one_div, mul_comm]
    rw [this, ← heq]
    conv_lhs => rw [← hda]
    push_cast
    rw [one_div_mul_one_div, mul_comm]

/-- **Erdős 301, upper limit.** For unit-fraction-free sets,
`limsup_{N→∞} f(N)/N = C`, where `C` is the infimum of the finite divisor bounds. -/
theorem erdos301_limsup :
    Filter.limsup (fun n : ℕ => (fmax unitFree n : ℝ) / n) atTop = Cinf unitFree :=
  limsup_fmax_div_eq_Cinf unitFree_hereditary

/-- **Erdős 301, logarithmic mean.** -/
theorem erdos301_log_mean :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
      |(fmax unitFree n : ℝ) / n - Cinf unitFree| / n) / Real.log N) atTop (𝓝 0) :=
  log_mean_abs_dev_tendsto_zero unitFree_hereditary

/-- **Erdős 301, exceptional set.** For every `ε > 0`,
`∑_{N ≥ 2, |f(N)/N - C| ≥ ε} 1/(N log N) < ∞`. -/
theorem erdos301_summable_exceptional {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ =>
      if 2 ≤ n ∧ ε ≤ |(fmax unitFree n : ℝ) / n - Cinf unitFree| then
        1 / (n * Real.log n) else 0) :=
  summable_exceptional unitFree_hereditary hε

/-- **Erdős 301, absolute summability bound.** -/
theorem erdos301_sum_pos_dev_le (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 2 N₀,
      max 0 (Cinf unitFree - (fmax unitFree n : ℝ) / n) / (n * Real.log n) ≤ Kker :=
  sum_pos_dev_le unitFree_hereditary N₀

/-- **Erdős 301, comparison function.** `B` is nonincreasing and tends to `C`. -/
theorem erdos301_comparison_function :
    Antitone (Bfun unitFree) ∧ Tendsto (Bfun unitFree) atTop (𝓝 (Cinf unitFree)) :=
  ⟨Bfun_antitone unitFree_hereditary, tendsto_Bfun unitFree_hereditary⟩

/-- **Erdős 301, two-sided summability bound.** -/
theorem erdos301_sum_abs_sub_Bfun_le (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 2 N₀, |(fmax unitFree n : ℝ) / n - Bfun unitFree n| / (n * Real.log n) ≤
      2 * Kker + 2 :=
  sum_abs_sub_Bfun_le unitFree_hereditary N₀

end Erdos301Density


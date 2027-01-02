import Conjectures.GilbreathPrimeWindowSieve.Counting
import Conjectures.GilbreathPrimeWindowSieve.Singular
import Conjectures.GilbreathPrimeWindowSieve.Spans

/-!
# The sieve upper bound at distinct right endpoints

`sieve_bound`: assuming the Selberg upper-bound sieve for prime tuples, for every `k` there
are `C, X₀` such that for `X ≥ X₀`, `2 ≤ H ≤ X` and any `s` conditions with distinct right
endpoints and targets of sizes `≤ T_j`,
`N(X) ≤ C (X/H + √X + X H^{k-s} (log X)^{-(k+1)} (1 + log log (3H))^{k+1} ∏ T_j)`.
-/

namespace GilbreathPrimeWindowSieve

open Finset Real
open scoped Classical

/-- Partial sums `b_u = ∑_{v<u} 2 (g v + 1)`: the offsets of the primes of a template. -/
def offsetsN (g : ℕ → ℕ) (u : ℕ) : ℕ := ∑ v ∈ range u, 2 * (g v + 1)

/-- The gap template of the window at start `i` (zero from position `k` on). -/
noncomputable def tmpl (k i : ℕ) : ℕ → ℕ := fun u => if u < k then (gap (i + u)).toNat else 0

theorem offsetsN_mono (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : offsetsN g a ≤ offsetsN g b :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => Nat.zero_le _

theorem offsetsN_succ (g : ℕ → ℕ) (u : ℕ) :
    offsetsN g (u + 1) = offsetsN g u + 2 * (g u + 1) := sum_range_succ _ _

theorem offsetsN_strictMono (g : ℕ → ℕ) : StrictMono (offsetsN g) := by
  intro a b hab
  calc offsetsN g a < offsetsN g (a + 1) := by rw [offsetsN_succ]; omega
    _ ≤ offsetsN g b := offsetsN_mono g hab

theorem term_le_offsetsN (g : ℕ → ℕ) {t k : ℕ} (h : t < k) :
    2 * (g t + 1) ≤ offsetsN g k := by
  have := offsetsN_mono g (show t + 1 ≤ k by omega)
  rw [offsetsN_succ] at this; omega

/-- The primes of the window at start `i` are `p_i + b_u`. -/
theorem nthPrime_eq_add_offsetsN {i : ℕ} (hi : 1 ≤ i) (k : ℕ) :
    ∀ u, u ≤ k → nthPrime (i + u) = nthPrime i + offsetsN (tmpl k i) u := by
  intro u
  induction u with
  | zero => intro _; simp [offsetsN]
  | succ u ih =>
    intro hu
    have ih' := ih (by omega)
    have h := (gap_spec (show 1 ≤ i + u by omega))
    have h0 : ((gap (i + u)).toNat : ℤ) = gap (i + u) := Int.toNat_of_nonneg h.2
    have ht : tmpl k i u = (gap (i + u)).toNat := by simp [tmpl, show u < k by omega]
    rw [offsetsN_succ, ht, show i + (u + 1) = i + u + 1 by omega]
    have h1 := h.1
    omega

/-- **Sieve bound at distinct right endpoints** (first theorem of the written proof).
Assuming the Selberg upper-bound sieve for prime tuples: for every number `k` of gaps there
are constants `C, X₀` (depending only on `k`) such that for all `X ≥ X₀`, `2 ≤ H ≤ X`, and
all conditions `cs j` (`j < s`) on windows of `k` gaps whose right endpoints are distinct and
whose targets (which may depend on `X` and on the earlier gaps) have at most `T j` elements,
`N(X) ≤ C (X/H + √X + X H^{k-s} / (log X)^{k+1} · (1 + log log (3H))^{k+1} · ∏ T_j)`. -/
theorem sieve_bound (hSel : SelbergPrimeTupleUpperBound) (k : ℕ) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℝ, 2 ≤ H → H ≤ X →
    ∀ (s : ℕ) (cs : Fin s → Cond k), Function.Injective (fun j => (cs j).endpoint) →
    ∀ T : Fin s → ℕ, (∀ j l, ((cs j).target l).card ≤ T j) →
      (startCount cs X : ℝ) ≤ C * (X / H + √X + X * H ^ (k - s) / Real.log X ^ (k + 1) *
        (1 + Real.log (Real.log (3 * H))) ^ (k + 1) * ∏ j, (T j : ℝ)) := by
  obtain ⟨CS, X0S, hS⟩ := hSel (k + 1) (by omega)
  obtain ⟨CK, hCK0, hsing⟩ := singular_series_bound (k + 1)
  set C1 := max CS 0
  have hC1 : 0 ≤ C1 := le_max_right _ _
  set D : ℝ := 2 ^ k * 2 ^ (k * k) * C1 * CK
  have hD : 0 ≤ D := by positivity
  refine ⟨2 + k * 2 ^ (k + 1) + D, max X0S 2, ?_⟩
  intro X hX H hH2 hHX s cs hinj T hT
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hXS : X0S ≤ X := le_trans (le_max_left _ _) hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set ll := Real.log (Real.log (3 * H))
  have hll : 0 ≤ ll := Real.log_nonneg (one_le_log_three_mul hH2)
  set PT := ∏ j, (T j : ℝ)
  have hPT : 0 ≤ PT := prod_nonneg fun _ _ => by positivity
  have hsk : s ≤ k := by
    have := Fintype.card_le_of_injective
      (fun j : Fin s => (⟨(cs j).endpoint, (cs j).endpoint_lt⟩ : Fin k))
      (fun a b h => hinj (by simpa using congrArg Fin.val h))
    simpa using this
  set Sall := (Icc 1 ⌊X⌋₊).filter fun i =>
    (nthPrime i : ℝ) ≤ X ∧ ∀ j, (cs j).holds fun t => gap (i + t)
  have hcount : startCount cs X = Sall.card := by unfold startCount; rfl
  set R := Sall.filter fun i => ¬ (nthPrime i : ℝ) < √X
  set A1 := Sall.filter fun i => (nthPrime i : ℝ) < √X
  set A2 := R.filter fun i => H < (nthPrime (i + k) : ℝ) - nthPrime i
  set A3 := R.filter fun i => ¬ H < (nthPrime (i + k) : ℝ) - nthPrime i
  have hsplit : Sall.card = A1.card + A2.card + A3.card := by
    have h1 : A1.card + R.card = Sall.card := card_filter_add_card_filter_not _
    have h2 : A2.card + A3.card = R.card := card_filter_add_card_filter_not _
    omega
  -- small starts
  have hA1 : (A1.card : ℝ) ≤ √X + 1 := by
    have h : A1.card ≤ (range ⌈√X⌉₊).card := by
      apply card_le_card_of_injOn nthPrime
      · intro i hi
        exact mem_range.2 (Nat.lt_ceil.2 (mem_filter.1 hi).2)
      · intro a _ b _ h; exact nthPrime_strictMono.injective h
    rw [card_range] at h
    have h2 := Nat.ceil_lt_add_one (sqrt_nonneg X)
    have : (A1.card : ℝ) ≤ ⌈√X⌉₊ := by exact_mod_cast h
    linarith
  -- long spans
  have hA2 : (A2.card : ℝ) ≤ k * 2 ^ (k + 1) * X / H := by
    apply card_long_span_le hX2 (by linarith) k A2
    intro i hi
    have hiR := (mem_filter.1 hi)
    exact ⟨((mem_filter.1 (mem_filter.1 hiR.1).1).2).1, hiR.2⟩
  -- the main term
  obtain ⟨S, hScard, hSmem⟩ := template_count cs hinj T hT ⌊H⌋₊
  set S' := S.filter fun g => (offsetsN g k : ℝ) ≤ H
  set tup : (ℕ → ℕ) → Finset ℕ := fun g =>
    (Icc ⌈√X⌉₊ ⌊X⌋₊).filter fun n => ∀ j : Fin (k + 1), (n + offsetsN g j).Prime
  have hmaps : ∀ i ∈ A3, tmpl k i ∈ S' ∧ nthPrime i ∈ tup (tmpl k i) := by
    intro i hi
    have hiR := (mem_filter.1 hi).1
    have hspan : (nthPrime (i + k) : ℝ) - nthPrime i ≤ H := not_lt.1 (mem_filter.1 hi).2
    have hiS := (mem_filter.1 hiR).1
    have hsq : √X ≤ nthPrime i := not_lt.1 (mem_filter.1 hiR).2
    have hIcc := (mem_filter.1 hiS).1
    have hpX := (mem_filter.1 hiS).2.1
    have hconds := (mem_filter.1 hiS).2.2
    have hi1 : 1 ≤ i := (mem_Icc.1 hIcc).1
    have hoff := nthPrime_eq_add_offsetsN hi1 k
    have hoffH : (offsetsN (tmpl k i) k : ℝ) ≤ H := by
      have : (nthPrime (i + k) : ℝ) = nthPrime i + offsetsN (tmpl k i) k := by
        exact_mod_cast hoff k le_rfl
      linarith
    refine ⟨mem_filter.2 ⟨hSmem _ ?_ ?_ ?_, hoffH⟩, ?_⟩
    · intro u hu; simp [tmpl, show ¬ u < k by omega]
    · intro t ht
      have h1 := term_le_offsetsN (tmpl k i) ht
      have h2 : ((2 * (tmpl k i t + 1) : ℕ) : ℝ) ≤ H := le_trans (by exact_mod_cast h1) hoffH
      push_cast at h2
      exact Nat.le_floor (by linarith)
    · intro j
      refine (cs j).holds_congr (fun u hu => ?_) (hconds j)
      have hu' : u < k := lt_of_le_of_lt hu (cs j).endpoint_lt
      simp only [toZ, tmpl, hu', ↓reduceIte]
      rw [Int.toNat_of_nonneg (gap_spec (show 1 ≤ i + u by omega)).2]
    · rw [mem_filter, mem_Icc]
      refine ⟨⟨Nat.ceil_le.2 hsq, Nat.le_floor hpX⟩, fun j => ?_⟩
      rw [← hoff j (Nat.lt_succ_iff.1 j.2)]; exact nthPrime_prime _
  have hA3sum : A3.card ≤ ∑ g ∈ S', (tup g).card := by
    rw [card_eq_sum_card_fiberwise (f := tmpl k) (t := S') (fun i hi => (hmaps i hi).1)]
    apply sum_le_sum; intro g _
    apply card_le_card_of_injOn nthPrime
    · intro i hi
      rw [Finset.mem_coe, mem_filter] at hi
      rw [Finset.mem_coe, ← hi.2]; exact (hmaps i hi.1).2
    · intro a _ b _ h; exact nthPrime_strictMono.injective h
  set B0 := C1 * (CK * (1 + ll) ^ (k + 1)) * X / Real.log X ^ (k + 1)
  have hB0 : 0 ≤ B0 := by positivity
  have htup : ∀ g ∈ S', ((tup g).card : ℝ) ≤ B0 := by
    intro g hg
    have hgH : (offsetsN g k : ℝ) ≤ H := (mem_filter.1 hg).2
    set b : Fin (k + 1) → ℕ := fun j => offsetsN g j
    have hbinj : Function.Injective b :=
      fun a c h => Fin.ext ((offsetsN_strictMono g).injective h)
    have hbH : ∀ j, (b j : ℝ) ≤ H := fun j =>
      le_trans (by exact_mod_cast offsetsN_mono g (Nat.lt_succ_iff.1 j.2)) hgH
    have h1 := hS X hXS b hbinj (fun j => le_trans (hbH j) hHX)
      (pairDiscriminant b + (k + 1)) le_rfl
    obtain ⟨h2, h3⟩ := hsing H hH2 b hbinj hbH (pairDiscriminant b + (k + 1)) (by omega)
    have hpow : 0 < Real.log X ^ (k + 1) := pow_pos hlogX _
    have hX0 : (0 : ℝ) ≤ X := by linarith
    calc ((tup g).card : ℝ)
        ≤ CS * partialSingularSeries b (pairDiscriminant b + (k + 1)) * X /
            Real.log X ^ (k + 1) := h1
      _ ≤ C1 * partialSingularSeries b (pairDiscriminant b + (k + 1)) * X /
            Real.log X ^ (k + 1) := by
          gcongr; exact le_max_left _ _
      _ ≤ B0 := by
          simp only [B0]
          gcongr
  have hSreal : (S.card : ℝ) ≤ 2 ^ k * 2 ^ (k * k) * H ^ (k - s) * PT := by
    have h1 : (S.card : ℝ) ≤ ((⌊H⌋₊ + 1) ^ (k - s) * ∏ j, (2 ^ (cs j).depth * T j) : ℕ) := by
      exact_mod_cast hScard
    push_cast at h1
    have hM : ((⌊H⌋₊ : ℝ) + 1) ^ (k - s) ≤ 2 ^ k * H ^ (k - s) := by
      have hf : (⌊H⌋₊ : ℝ) + 1 ≤ 2 * H := by
        have := Nat.floor_le (show (0 : ℝ) ≤ H by linarith); linarith
      calc ((⌊H⌋₊ : ℝ) + 1) ^ (k - s) ≤ (2 * H) ^ (k - s) :=
            pow_le_pow_left₀ (by positivity) hf _
        _ = 2 ^ (k - s) * H ^ (k - s) := mul_pow _ _ _
        _ ≤ 2 ^ k * H ^ (k - s) := by
            gcongr
            · norm_num
            · omega
    have hP : ∏ j, ((2 : ℝ) ^ (cs j).depth * T j) ≤ 2 ^ (k * k) * PT := by
      rw [prod_mul_distrib]
      gcongr
      calc ∏ j, (2 : ℝ) ^ (cs j).depth ≤ ∏ _j : Fin s, (2 : ℝ) ^ k := by
            apply prod_le_prod₀
            · intro _ _; positivity
            · intro j _
              have := (cs j).depth_le; have := (cs j).endpoint_lt
              exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 ^ (k * s) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
        _ ≤ 2 ^ (k * k) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hsk)
    calc (S.card : ℝ) ≤ ((⌊H⌋₊ : ℝ) + 1) ^ (k - s) * ∏ j, ((2 : ℝ) ^ (cs j).depth * T j) := h1
      _ ≤ (2 ^ k * H ^ (k - s)) * (2 ^ (k * k) * PT) := by
          apply mul_le_mul hM hP (prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 ^ k * 2 ^ (k * k) * H ^ (k - s) * PT := by ring
  have hA3 : (A3.card : ℝ) ≤ D * (X * H ^ (k - s) / Real.log X ^ (k + 1) *
      (1 + ll) ^ (k + 1) * PT) := by
    calc (A3.card : ℝ) ≤ ∑ g ∈ S', ((tup g).card : ℝ) := by exact_mod_cast hA3sum
      _ ≤ ∑ _g ∈ S', B0 := sum_le_sum htup
      _ = S'.card * B0 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.card * B0 := by
          gcongr; exact filter_subset _ _
      _ ≤ (2 ^ k * 2 ^ (k * k) * H ^ (k - s) * PT) * B0 := by gcongr
      _ = D * (X * H ^ (k - s) / Real.log X ^ (k + 1) * (1 + ll) ^ (k + 1) * PT) := by
          simp only [B0, D]; ring
  -- assemble
  have hsqrt1 : 1 ≤ √X := by rw [Real.one_le_sqrt]; linarith
  have hXH : 0 ≤ X / H := by positivity
  have hmain : 0 ≤ X * H ^ (k - s) / Real.log X ^ (k + 1) * (1 + ll) ^ (k + 1) * PT := by
    have : 0 ≤ H ^ (k - s) := by positivity
    positivity
  have hk0 : (0 : ℝ) ≤ k * 2 ^ (k + 1) := by positivity
  rw [hcount, hsplit]
  push_cast
  have e2 : (k : ℝ) * 2 ^ (k + 1) * X / H = k * 2 ^ (k + 1) * (X / H) := by ring
  rw [e2] at hA2
  nlinarith

end GilbreathPrimeWindowSieve

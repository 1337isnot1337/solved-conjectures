import Conjectures.NemethSeberryShuNearFull
import Conjectures.NemethSeberryShuExchangeCount

/-! The near-full permanent count from a uniform logarithmic approximation rate. -/

namespace NemethSeberryShu

open Finset

/-- A uniform inverse-order error bound for the normalized log permanent on all
supports in the near-full row interval. -/
def NearFullLogPermanentDeterminantRate : Prop :=
  ∃ D > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ S : Finset (ZMod q.val), S.card ∈ nearFullRowSums q.val →
      |normalizedLogPermanent S.card S - logDeterminantCorrection S| ≤ D / q.val

/-- The rate gives linearly many distinct permanent values in each near-full row. -/
theorem nearFull_permanent_families_of_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : nearFullRowSums q.val, ∃ U : Fin (q.val / W) → Finset (ZMod q.val),
        (∀ j, (U j).card = k.val) ∧
        Function.Injective (fun j => (binaryCirculant (U j)).permanent) := by
  obtain ⟨D, hD, N₁, hN₁⟩ := hrate
  obtain ⟨δ, hδ, N₀, hN₀⟩ := nearFull_logDeterminant_endpoints
  let C : ℝ := 24 + 2 * D
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨W, hW⟩ := exists_nat_gt (2 * C / (δ / 2))
  have hW' : (0 : ℝ) < W := (by positivity : 0 < 2 * C / (δ / 2)).trans hW
  have hWpos : 0 < W := by exact_mod_cast hW'
  have hgrid : 2 * C / W ≤ δ / 2 := by
    apply (div_le_iff₀ hW').2
    rw [mul_comm (δ / 2)]
    exact ((div_lt_iff₀ (by positivity : 0 < δ / 2)).1 hW).le
  obtain ⟨P, hP⟩ := exists_nat_ge (4 * D / δ)
  refine ⟨W, hWpos, max (max N₀ N₁) P, fun q hq k => ?_⟩
  have hp : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hPq : (P : ℝ) ≤ q.val := by exact_mod_cast (show P ≤ q.val by omega)
  have hsmall : D / (q.val : ℝ) ≤ δ / 4 := by
    have h := (div_le_iff₀ hδ).1 (hP.trans hPq)
    exact (div_le_iff₀ hp).2 (by nlinarith only [h])
  obtain ⟨S, T, hS, hT, hgap⟩ := hN₀ q (by omega) k.val k.property
  let f (A : Finset (ZMod q.val)) := normalizedLogPermanent k.val A
  have herr {A : Finset (ZMod q.val)} (hA : A.card = k.val) :
      |f A - logDeterminantCorrection A| ≤ D / q.val := by
    have hk : A.card ∈ nearFullRowSums q.val := hA.symm ▸ k.property
    simpa only [f, hA] using hN₁ q (by omega) A hk
  have hgap' : δ / 2 ≤ f T - f S := by
    linarith [(abs_le.mp (herr hS)).2, (abs_le.mp (herr hT)).1]
  have hstep {A B : Finset (ZMod q.val)} {a b : ZMod q.val}
      (hA : A.card = k.val) (hB : B.card = k.val) (ha : a ∈ A) (hb : b ∈ B)
      (hexchange : A.erase a = B.erase b) : |f A - f B| ≤ C / q.val := by
    have hρ := (le_div_iff₀ hp).1 (nearFullRowDensity q.property.pos k.property).1
    have hdense : (q.val : ℝ) ≤ 3 * A.card := by rw [hA]; linarith
    have hdet := logDeterminantCorrection_dense_exchange_bound ha hb hexchange hdense
      (nearFull_centeredFourier_bound A (hA.symm ▸ k.property))
      (nearFull_centeredFourier_bound B (hB.symm ▸ k.property))
    obtain ⟨hA₁, hA₂⟩ := abs_le.mp (herr hA)
    obtain ⟨hB₁, hB₂⟩ := abs_le.mp (herr hB)
    obtain ⟨hdet₁, hdet₂⟩ := abs_le.mp hdet
    dsimp only [C]
    rw [add_div, mul_div_assoc]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨U, hcard, hinj⟩ := exchange_distinct_values_nat_div
    q.property.pos hWpos hC hstep hS hT (hgrid.trans hgap')
  refine ⟨U, hcard, fun i j hij => hinj ?_⟩
  exact congrArg (fun n : ℕ => Real.log (((q.val : ℝ) ^ q.val * (n : ℝ)) /
    ((q.val.factorial : ℝ) * (k.val : ℝ) ^ q.val))) hij

/-- The prime-order congruence adds the counts from separate near-full rows. -/
theorem nearFull_permanent_count_of_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      (q.val / W) * (nearFullRowSums q.val).card ≤ primePermanentCount q := by
  obtain ⟨W, hW, N, hN⟩ := nearFull_permanent_families_of_rate hrate
  refine ⟨W, hW, N, fun q hq => ?_⟩
  have family := hN q hq
  choose U hcard hsep using family
  exact row_family_count q.property (nearFullRowSums q.val) (q.val / W)
    (fun _ hk => nearFullRowSums_lt q.property.pos hk) U hcard hsep

/-- The uniform rate implies an eventual quadratic lower bound, in natural
numbers after scaling the count by one fixed positive integer. -/
theorem scaled_quadratic_lower_bound_of_nearFull_rate
    (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      q.val ^ 2 ≤ K * primePermanentCount q := by
  obtain ⟨W, hW, N, hN⟩ := nearFull_permanent_count_of_rate hrate
  refine ⟨65536 * W, by positivity, max (max W N) 65536, fun q hq => ?_⟩
  have hfloor : 1 ≤ q.val / W := (Nat.le_div_iff_mul_le hW).2 (by rw [one_mul]; omega)
  have hrem : q.val % W ≤ W * (q.val / W) :=
    (Nat.mod_lt _ hW).le.trans (by simpa using Nat.mul_le_mul_left W hfloor)
  have hdiv : q.val ≤ 2 * W * (q.val / W) := by
    have hdecomp := Nat.mod_add_div q.val W
    rw [mul_assoc, two_mul]
    omega
  have hrow := nearFullRowSums_card_lower (p := q.val) (by omega)
  calc
    q.val ^ 2 ≤ (2 * W * (q.val / W)) * (32768 * (nearFullRowSums q.val).card) := by
      simpa only [pow_two] using Nat.mul_le_mul hdiv hrow
    _ = (65536 * W) * ((q.val / W) * (nearFullRowSums q.val).card) := by ring
    _ ≤ (65536 * W) * primePermanentCount q := Nat.mul_le_mul_left _ (hN q (by omega))

/-- The number of distinct permanent values is eventually bounded below by a
positive constant times the square of the prime order. -/
theorem quadratic_lower_bound_of_nearFull_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) := by
  obtain ⟨K, hK, N, hN⟩ := scaled_quadratic_lower_bound_of_nearFull_rate hrate
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (K : ℝ), by positivity, N, fun q hq => ?_⟩
  have hcount : (q.val : ℝ) ^ 2 ≤ (K : ℝ) * (primePermanentCount q : ℝ) := by
    exact_mod_cast hN q hq
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hK').2 (hcount.trans_eq (mul_comm _ _))

theorem eventually_superlinear_of_nearFull_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      B * q.val < primePermanentCount q := by
  obtain ⟨K, hK, N, hN⟩ := scaled_quadratic_lower_bound_of_nearFull_rate hrate
  refine fun B => ⟨max N (K * B + 1), fun q hq => ?_⟩
  have hgap : K * (B * q.val) < q.val ^ 2 := by
    rw [← mul_assoc, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) q.property.pos
  exact lt_of_not_ge fun h =>
    (not_lt_of_ge ((hN q (by omega)).trans (Nat.mul_le_mul_left K h))) hgap

/-- The near-full rate rules out the conjectured eventual linear bound. -/
theorem no_eventual_linear_bound_of_nearFull_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      primePermanentCount q ≤ B * q.val := by
  rintro ⟨B, N, hbound⟩
  obtain ⟨M, hM⟩ := eventually_superlinear_of_nearFull_rate hrate B
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N M)
  let q : Nat.Primes := ⟨p, hprime⟩
  exact (not_lt_of_ge (hbound q (by dsimp [q]; omega))) (hM q (by dsimp [q]; omega))

end NemethSeberryShu

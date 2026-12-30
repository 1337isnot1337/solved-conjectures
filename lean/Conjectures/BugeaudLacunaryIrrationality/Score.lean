import Conjectures.BugeaudLacunaryIrrationality.Basic
import Conjectures.BugeaudLacunaryIrrationality.Groups

/-!
# Reading an approximation off a gap (`PROOF.md`, Section 2)

Auxiliary estimates: a finite geometric bound, the leading-part bound `|Q₀| ≥ 1/4`,
integrality of dyadic sums, the bound `∑ |c_s| ≤ H²`, and the splitting of `ξ` at the
window.
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset
open scoped Classical

/-- Distinct exponents at least `k₀` contribute at most `2 * 2⁻¹ ^ k₀`. -/
theorem sum_half_pow_le {ι : Type*} (A : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f A) (k₀ : ℕ)
    (hk : ∀ a ∈ A, k₀ ≤ f a) : ∑ a ∈ A, (2 : ℝ)⁻¹ ^ f a ≤ 2 * (2⁻¹) ^ k₀ := by
  rw [← Finset.sum_image (f := fun k => (2 : ℝ)⁻¹ ^ k) hf]
  set B := A.image f
  have hB : ∀ k ∈ B, k₀ ≤ k := by
    intro k hk'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk'; exact hk a ha
  have e : ∑ k ∈ B, (2 : ℝ)⁻¹ ^ k = (2⁻¹) ^ k₀ * ∑ k ∈ B, (2⁻¹) ^ (k - k₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [← pow_add]; congr 1; have := hB k hk'; omega
  rw [e]
  have hinj : Set.InjOn (fun k => k - k₀) B := by
    intro a ha b hb h; have := hB a ha; have := hB b hb; simp only at h; omega
  have h2 : ∑ k ∈ B, (2 : ℝ)⁻¹ ^ (k - k₀) ≤ 2 := by
    rw [← Finset.sum_image (f := fun i => (2 : ℝ)⁻¹ ^ i) hinj]
    calc _ ≤ ∑' i, (2 : ℝ)⁻¹ ^ i :=
          Summable.sum_le_tsum _ (fun i _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 2 := tsum_geometric_inv_two
  have : (0 : ℝ) ≤ (2⁻¹) ^ k₀ := by positivity
  nlinarith

theorem inv_pow_eq_mul {s H : ℕ} (h : s ≤ H) : (2 : ℝ)⁻¹ ^ s = 2⁻¹ ^ H * 2 ^ (H - s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]; norm_num

theorem two_mul_sq_le_two_pow {H : ℕ} (hH : 8 ≤ H) : 2 * H ^ 2 ≤ 2 ^ H := by
  induction H, hH using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    omega

/-- The leading-part check of Step 2 gives `|Q₀| ≥ 1/4` (`PROOF.md`, Section 2). -/
theorem quarter_le_abs_Q {S : Finset ℕ} {c : ℕ → ℤ} {H : ℕ} (hH : 8 ≤ H) (hcard : S.card ≤ H)
    (hc : ∀ s ∈ S, (c s).natAbs ≤ H)
    (hlead : (2 : ℤ) ^ (H - 1) ≤ |∑ s ∈ S.filter (· ≤ H), c s * 2 ^ (H - s)|) :
    1 / 4 ≤ |∑ s ∈ S, (c s : ℝ) * (2⁻¹) ^ s| := by
  rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ H)]
  have h1 : ∑ s ∈ S.filter (· ≤ H), (c s : ℝ) * (2⁻¹) ^ s
      = (2⁻¹) ^ H * ((∑ s ∈ S.filter (· ≤ H), c s * 2 ^ (H - s) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsH : s ≤ H := (Finset.mem_filter.1 hs).2
    rw [inv_pow_eq_mul hsH]; ring
  have h1' : 1 / 2 ≤ |∑ s ∈ S.filter (· ≤ H), (c s : ℝ) * (2⁻¹) ^ s| := by
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ H)]
    have : ((2 : ℤ) ^ (H - 1) : ℝ) ≤ |((∑ s ∈ S.filter (· ≤ H), c s * 2 ^ (H - s) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hlead
    push_cast at this
    have e : (2 : ℝ)⁻¹ ^ H * 2 ^ (H - 1) = 1 / 2 := by
      obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm ((2 : ℝ)⁻¹ ^ d), mul_assoc, ← mul_pow]
      norm_num
    calc (1 : ℝ) / 2 = 2⁻¹ ^ H * 2 ^ (H - 1) := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by push_cast at this ⊢; exact this) (by positivity)
  have h2 : |∑ s ∈ S.filter (fun s => ¬ s ≤ H), (c s : ℝ) * (2⁻¹) ^ s| ≤ 1 / 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ S.filter (fun s => ¬ s ≤ H), |(c s : ℝ) * (2⁻¹) ^ s|
        ≤ ∑ s ∈ S.filter (fun s => ¬ s ≤ H), (H : ℝ) * (2⁻¹) ^ (H + 1) := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hsS, hsH⟩ := Finset.mem_filter.1 hs
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ s)]
          apply mul_le_mul _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (by positivity) (by positivity)
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hc s hsS
      _ ≤ (H : ℝ) * ((H : ℝ) * (2⁻¹) ^ (H + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans hcard
      _ ≤ 1 / 4 := by
          have h := two_mul_sq_le_two_pow hH
          have h' : (2 : ℝ) * H ^ 2 ≤ 2 ^ H := by exact_mod_cast h
          have hp : (2 : ℝ)⁻¹ ^ (H + 1) * 2 ^ H = 1 / 2 := by
            rw [pow_succ, mul_comm ((2 : ℝ)⁻¹ ^ H), mul_assoc, ← mul_pow]; norm_num
          have hq : (0 : ℝ) < 2⁻¹ ^ (H + 1) := by positivity
          nlinarith
  have := abs_add_le (∑ s ∈ S.filter (· ≤ H), (c s : ℝ) * (2⁻¹) ^ s +
    ∑ s ∈ S.filter (fun s => ¬ s ≤ H), (c s : ℝ) * (2⁻¹) ^ s)
    (-∑ s ∈ S.filter (fun s => ¬ s ≤ H), (c s : ℝ) * (2⁻¹) ^ s)
  rw [abs_neg] at this
  simp only [add_neg_cancel_right] at this
  linarith

/-- A dyadic sum with exponents at most `D`, times `2 ^ D`, is an integer. -/
theorem dyadic_sum_int {ι : Type*} (A : Finset ι) (a : ι → ℤ) (e : ι → ℕ) (D : ℕ)
    (h : ∀ i ∈ A, e i ≤ D) : ∃ z : ℤ, (2 : ℝ) ^ D * ∑ i ∈ A, (a i : ℝ) * (2⁻¹) ^ e i = z := by
  refine ⟨∑ i ∈ A, a i * ((2 ^ (D - e i) : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := two_pow_mul_inv_pow (h i hi)
  push_cast at this
  rw [← this]; ring

/-- Sum of `|c s|` over the shifts is at most `H ^ 2`. -/
theorem sum_abs_c_le {S : Finset ℕ} {c : ℕ → ℤ} {H : ℕ} (hcard : S.card ≤ H)
    (hc : ∀ s ∈ S, (c s).natAbs ≤ H) : ∑ s ∈ S, |(c s : ℝ)| ≤ (H : ℝ) ^ 2 := by
  calc ∑ s ∈ S, |(c s : ℝ)| ≤ ∑ s ∈ S, (H : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hc s hs
    _ ≤ (H : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-! ### Splitting `ξ` at the window -/

theorem exists_index_gt (n : ℕ → ℕ) (hn : StrictMono n) (M : ℕ) : ∃ j, M < n j :=
  ⟨M + 1, lt_of_lt_of_le (Nat.lt_succ_self M) (hn.id_le _)⟩

/-- `ξ = E + ∑_{x ∈ W} 2⁻¹ ^ x + (tail from `K`)` where `E` collects the early terms
`H n_j ≤ m` and `n K > H m`. -/
theorem split_window {n : ℕ → ℕ} (hn : StrictMono n) (m H : ℕ) :
    ∃ K : ℕ, H * m < n K ∧
      binarySum n = ∑ j ∈ (range K).filter (fun j => ¬ m < H * n j), (2 : ℝ)⁻¹ ^ n j
        + ∑ x ∈ window n m H, (2 : ℝ)⁻¹ ^ x + ∑' j, (2 : ℝ)⁻¹ ^ n (j + K) := by
  set K := Nat.find (exists_index_gt n hn (H * m))
  have hK : H * m < n K := Nat.find_spec (exists_index_gt n hn (H * m))
  have hlt : ∀ j, j < K ↔ n j ≤ H * m := by
    intro j
    constructor
    · intro h; exact not_lt.1 (Nat.find_min (exists_index_gt n hn (H * m)) h)
    · intro h; by_contra h'; have := hn.monotone (not_lt.1 h'); omega
  refine ⟨K, hK, ?_⟩
  rw [binarySum_split hn K, ← Finset.sum_filter_add_sum_filter_not (range K)
    (fun j => ¬ m < H * n j)]
  have hW : window n m H = ((range K).filter fun j => ¬ ¬ m < H * n j).image n := by
    ext x
    simp only [window, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Set.mem_range,
      not_not]
    constructor
    · rintro ⟨hx, hmx, j, rfl⟩
      exact ⟨j, ⟨(hlt j).2 (by omega), hmx⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hmj⟩, rfl⟩
      exact ⟨by have := (hlt j).1 hj; omega, hmj, j, rfl⟩
  rw [hW, Finset.sum_image (fun a _ b _ h => hn.injective h)]

end BugeaudLacunaryIrrationality

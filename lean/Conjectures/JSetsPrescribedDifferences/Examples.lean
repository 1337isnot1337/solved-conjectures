import Conjectures.JSetsPrescribedDifferences.Patterns
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Combinatorics.Colex

/-!
# The two sets of forbidden differences

`bands` is the set of Section 4 of `PROOF.md`. It contains all subsums of arbitrarily long finite
sequences, but no translate of those of an infinite sequence. `shifted` is the sum-free set of
Section 4 of `PATTERNS.md`. For every `d > 0` it contains the subsums of an infinite sequence
translated by `d`.
-/

open Finset

namespace JSetsPrescribedDifferences

/-- The positive integers outside `E`. -/
def posCompl (E : Set ℕ) : Set ℕ := {n | 0 < n ∧ n ∉ E}

/-! ### Bands of multiples -/

/-- The moduli `16, 16 ^ 2, 16 ^ 4, …`, each the square of the previous one. -/
def modulus (j : ℕ) : ℕ := 16 ^ 2 ^ j

/-- The multiples `i * modulus j` with `1 ≤ i ≤ j + 1`. -/
def bands : Set ℕ := {n | ∃ j i, 1 ≤ i ∧ i ≤ j + 1 ∧ n = i * modulus j}

theorem modulus_zero : modulus 0 = 16 := rfl

theorem modulus_succ (j : ℕ) : modulus (j + 1) = modulus j ^ 2 := by
  rw [modulus, modulus, ← pow_mul, pow_succ]

theorem modulus_large (j : ℕ) : j + 3 ≤ modulus j := by
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j < 2 ^ 2 ^ j := Nat.lt_two_pow_self
  have h3 : 8 * 2 ^ 2 ^ j ≤ 16 ^ 2 ^ j := by
    have : (16 : ℕ) ^ 2 ^ j = 8 ^ 2 ^ j * 2 ^ 2 ^ j := by
      rw [← mul_pow]
      norm_num
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) 8)
  unfold modulus
  omega

theorem modulus_mono : Monotone modulus := fun i j h =>
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem modulus_sq_le {i j : ℕ} (h : i < j) : modulus i * modulus i ≤ modulus j := by
  rw [← sq, ← modulus_succ]
  exact modulus_mono h

theorem thick_bands : Thick (posCompl bands) := by
  intro L
  have h1 := modulus_large L
  refine ⟨(L + 1) * modulus L + 1, by omega, fun n h2 h3 => ⟨by omega, ?_⟩⟩
  rintro ⟨j, i, hi, hij, rfl⟩
  rcases le_or_gt j L with h | h
  · have := Nat.mul_le_mul (show i ≤ L + 1 by omega) (modulus_mono h)
    omega
  · have h4 := modulus_sq_le h
    have h5 : (L + 2) * modulus L ≤ modulus L * modulus L := Nat.mul_le_mul_right _ (by omega)
    have h6 : 1 * modulus j ≤ i * modulus j := Nat.mul_le_mul_right _ hi
    have h7 : (L + 2) * modulus L = (L + 1) * modulus L + modulus L := by ring
    omega

/-- No integer translate of the subsums of an infinite sequence lies in the bands. -/
theorem not_containsTranslate_bands (c : ℤ) (x : ℕ → ℕ) (hx : ∀ i, 0 < x i) :
    ¬ ContainsTranslate bands c x := by
  intro h
  let K := c.natAbs + x 0 * x 0 + 1
  obtain ⟨e, ⟨j, i, hi, hij, rfl⟩, he⟩ := h (Icc 1 K) ⟨1, by simp [K]⟩
  obtain ⟨e', ⟨j', i', hi', hij', rfl⟩, he'⟩ := h (insert 0 (Icc 1 K)) (insert_nonempty _ _)
  rw [sum_insert (by simp)] at he'
  have hK : K ≤ ∑ i ∈ Icc 1 K, x i := by
    calc K = ∑ i ∈ Icc 1 K, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hx i
  rw [← Nat.cast_sum] at he he'
  obtain ⟨h1, h2⟩ : x 0 * x 0 < i * modulus j ∧ i' * modulus j' = i * modulus j + x 0 := by
    have hK' : c.natAbs + x 0 * x 0 + 1 ≤ ∑ i ∈ Icc 1 K, x i := hK
    generalize ∑ i ∈ Icc 1 K, x i = t at he he' hK'
    generalize i * modulus j = u at he ⊢
    generalize i' * modulus j' = u' at he' ⊢
    generalize x 0 * x 0 = v at hK' ⊢
    omega
  have h0 := hx 0
  have h3 : i * modulus j ≤ (j + 1) * modulus j := Nat.mul_le_mul_right _ hij
  have h4 : (j + 2) * modulus j ≤ modulus j * modulus j :=
    Nat.mul_le_mul_right _ (by have := modulus_large j; omega)
  have h5 : (j + 2) * modulus j = (j + 1) * modulus j + modulus j := by ring
  have h6 : x 0 < modulus j := by
    by_contra hcon
    have := Nat.mul_le_mul (not_lt.1 hcon) (not_lt.1 hcon)
    omega
  rcases lt_trichotomy j j' with h | rfl | h
  · have := modulus_sq_le h
    have : 1 * modulus j' ≤ i' * modulus j' := Nat.mul_le_mul_right _ hi'
    omega
  · have : modulus j ∣ x 0 :=
      (Nat.dvd_add_right (Dvd.intro_left i rfl)).1 (h2 ▸ Dvd.intro_left i' rfl)
    exact absurd (Nat.le_of_dvd h0 this) (by omega)
  · have h7 := modulus_sq_le h
    have h8 : i' * modulus j' ≤ modulus j' * modulus j' :=
      Nat.mul_le_mul_right _ (by have := modulus_large j'; omega)
    have : 1 * modulus j ≤ i * modulus j := Nat.mul_le_mul_right _ hi
    omega

/-- For every `r` the bands contain all nonempty subsums of `r` positive integers, and different
index sets have different sums. -/
theorem exists_sums_bands (r : ℕ) : ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧
    (Function.Injective fun I : Finset (Fin r) => ∑ i ∈ I, x i) ∧
    ∀ I : Finset (Fin r), I.Nonempty → ∑ i ∈ I, x i ∈ bands := by
  have hM : 0 < modulus (2 ^ r) := (Nat.succ_pos _).trans_le (modulus_large _)
  have key : ∀ I : Finset (Fin r), ∑ i ∈ I, 2 ^ (i : ℕ) * modulus (2 ^ r) =
      (∑ i ∈ I.map Fin.valEmbedding, 2 ^ i) * modulus (2 ^ r) := fun I => by
    rw [sum_map, sum_mul]
    rfl
  refine ⟨fun i => 2 ^ (i : ℕ) * modulus (2 ^ r), fun i => by positivity, fun I J h => ?_,
    fun I hI => ⟨2 ^ r, _, ?_, ?_, key I⟩⟩
  · dsimp only at h
    rw [key, key] at h
    exact map_injective _ (geomSum_injective le_rfl (Nat.eq_of_mul_eq_mul_right hM h))
  · exact Nat.succ_le_of_lt (sum_pos (fun i _ => Nat.two_pow_pos i) hI.map)
  · have : ∑ i ∈ I.map Fin.valEmbedding, 2 ^ i < 2 ^ r := by
      refine Nat.geomSum_lt le_rfl fun k hk => ?_
      obtain ⟨i, -, rfl⟩ := mem_map.1 hk
      exact i.2
    omega

/-! ### Shifted sums of powers of four -/

/-- The exponents belonging to the shift `d`. For `d ≥ 1` these sets partition the positive
integers. -/
def exps (d : ℕ) : Set ℕ := {i | ∃ j, i = 2 ^ (d - 1) * (2 * j + 1)}

/-- The numbers `d + ∑ i ∈ s, 4 ^ i` for `d ≥ 1` and a finite nonempty set `s` of exponents
belonging to `d`. -/
def shifted : Set ℕ :=
  {n | ∃ d ≥ 1, ∃ s : Finset ℕ, s.Nonempty ∧ (∀ i ∈ s, i ∈ exps d) ∧ n = d + ∑ i ∈ s, 4 ^ i}

theorem two_pow_mul_odd_inj {a b j k : ℕ} (h : 2 ^ a * (2 * j + 1) = 2 ^ b * (2 * k + 1)) :
    a = b := by
  wlog hab : a ≤ b generalizing a b j k
  · exact (this h.symm (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_assoc] at h
  have h := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rcases c with _ | c
  · rfl
  · rw [pow_succ, show 2 ^ c * 2 * (2 * k + 1) = 2 * (2 ^ c * (2 * k + 1)) by ring] at h
    omega

theorem exps_inj {d d' i : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') (h : i ∈ exps d) (h' : i ∈ exps d') :
    d = d' := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨k, hk⟩ := h'
  have := two_pow_mul_odd_inj hk
  omega

theorem le_of_mem_exps {d i : ℕ} (h : i ∈ exps d) : 2 ^ (d - 1) ≤ i := by
  obtain ⟨j, rfl⟩ := h
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem three_mul_sum_lt {s : Finset ℕ} {r : ℕ} (h : ∀ i ∈ s, i < r) :
    3 * ∑ i ∈ s, 4 ^ i < 4 ^ r := by
  have h1 : ∀ r, 3 * ∑ i ∈ range r, 4 ^ i + 1 = 4 ^ r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [sum_range_succ, pow_succ]; omega
  have h2 : ∑ i ∈ s, 4 ^ i ≤ ∑ i ∈ range r, 4 ^ i :=
    sum_le_sum_of_subset fun i hi => mem_range.2 (h i hi)
  have := h1 r
  omega

/-- The largest exponent `m` locates a member of `shifted` between `4 ^ m` and `(19 / 12) 4 ^ m`. -/
theorem shifted_bounds {d : ℕ} (hd : 1 ≤ d) {s : Finset ℕ} (hs : s.Nonempty)
    (hsd : ∀ i ∈ s, i ∈ exps d) : 4 ^ s.max' hs ≤ d + ∑ i ∈ s, 4 ^ i ∧
      12 * (d + ∑ i ∈ s, 4 ^ i) < 19 * 4 ^ s.max' hs := by
  have hm := s.max'_mem hs
  have h1 : 4 ^ s.max' hs ≤ ∑ i ∈ s, 4 ^ i :=
    single_le_sum (f := fun i => 4 ^ i) (fun _ _ => Nat.zero_le _) hm
  have h2 := three_mul_sum_lt (r := s.max' hs + 1) fun i hi => Nat.lt_succ_of_le (s.le_max' i hi)
  have h3 := le_of_mem_exps (hsd _ hm)
  have h4 : d - 1 < 2 ^ (d - 1) := Nat.lt_two_pow_self
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s.max' hs by omega)
  have h5 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
  rw [pow_succ] at h2
  have h6 : 4 ^ s.max' hs = 4 ^ k * 4 := by rw [hk, pow_succ]
  omega

theorem exponent_unique {m m' n : ℕ} (h : 4 ^ m' ≤ n) (h' : 12 * n < 19 * 4 ^ m) : m' ≤ m := by
  by_contra hcon
  have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show m + 1 ≤ m' by omega)
  rw [pow_succ] at this
  omega

theorem pow_dvd_sum {d : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ∈ exps d) :
    4 ^ 2 ^ (d - 1) ∣ ∑ i ∈ s, 4 ^ i :=
  dvd_sum fun i hi => pow_dvd_pow 4 (le_of_mem_exps (hs i hi))

/-- The set `shifted` is sum-free, also for equal summands. -/
theorem shifted_sumFree {x y : ℕ} (hx : x ∈ shifted) (hy : y ∈ shifted) : x + y ∉ shifted := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this hy hx (by omega)
  rintro ⟨d₃, hd₃, s₃, hs₃, he₃, h₃⟩
  obtain ⟨d₂, hd₂, s₂, hs₂, he₂, h₂⟩ := hy
  obtain ⟨d₁, hd₁, s₁, hs₁, he₁, h₁⟩ := hx
  obtain ⟨a₃, b₃⟩ := shifted_bounds hd₃ hs₃ he₃
  obtain ⟨a₂, b₂⟩ := shifted_bounds hd₂ hs₂ he₂
  obtain ⟨a₁, b₁⟩ := shifted_bounds hd₁ hs₁ he₁
  rw [← h₃] at a₃ b₃
  rw [← h₂] at a₂ b₂
  rw [← h₁] at a₁ b₁
  have hx0 : 0 < x := by omega
  have hm : s₃.max' hs₃ = s₂.max' hs₂ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (exponent_unique (a₂.trans (by omega)) b₃)
    have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) hlt
    rw [Nat.succ_eq_add_one, pow_succ] at this
    omega
  obtain rfl : d₃ = d₂ :=
    exps_inj hd₃ hd₂ (he₃ _ (s₃.max'_mem hs₃)) (hm ▸ he₂ _ (s₂.max'_mem hs₂))
  have e1 := sum_inter_add_sum_sdiff s₃ s₂ (fun i => 4 ^ i)
  have e2 := sum_inter_add_sum_sdiff s₂ s₃ (fun i => 4 ^ i)
  rw [inter_comm] at e2
  have hab : ∑ i ∈ s₃ \ s₂, 4 ^ i = ∑ i ∈ s₂ \ s₃, 4 ^ i + x := by omega
  have hne : (s₃ \ s₂).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hab
    omega
  set r := (s₃ \ s₂).max' hne with hr
  have hrm : r ∈ s₃ \ s₂ := max'_mem _ _
  have c1 : 4 ^ r ≤ ∑ i ∈ s₃ \ s₂, 4 ^ i :=
    single_le_sum (f := fun i => 4 ^ i) (fun _ _ => Nat.zero_le _) hrm
  have c2 := three_mul_sum_lt (s := s₃ \ s₂) (r := r + 1) fun i hi =>
    Nat.lt_succ_of_le (le_max' _ i hi)
  rw [pow_succ] at c2
  have c3 : 3 * ∑ i ∈ s₂ \ s₃, 4 ^ i < 4 ^ r := by
    refine three_mul_sum_lt fun i hi => not_le.1 fun hri => ?_
    have hir : r ≠ i := fun h =>
      (mem_sdiff.1 hi).2 (h ▸ (mem_sdiff.1 hrm).1)
    have c4 : 4 ^ i ≤ ∑ i ∈ s₂ \ s₃, 4 ^ i :=
      single_le_sum (f := fun i => 4 ^ i) (fun _ _ => Nat.zero_le _) hi
    have c5 := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show r + 1 ≤ i by omega)
    rw [pow_succ] at c5
    omega
  have hr1 : r = s₁.max' hs₁ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) hlt
      rw [Nat.succ_eq_add_one, pow_succ] at this
      omega
    · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) hlt
      rw [Nat.succ_eq_add_one, pow_succ] at this
      omega
  obtain rfl : d₁ = d₃ :=
    exps_inj hd₁ hd₃ (he₁ _ (s₁.max'_mem hs₁)) (hr1 ▸ he₃ _ (mem_sdiff.1 hrm).1)
  have f1 := pow_dvd_sum he₁
  have f2 := pow_dvd_sum he₂
  have f3 := pow_dvd_sum he₃
  have f4 : 4 ^ 2 ^ (d₁ - 1) ∣ d₁ := by
    have : ∑ i ∈ s₃, 4 ^ i = d₁ + (∑ i ∈ s₁, 4 ^ i + ∑ i ∈ s₂, 4 ^ i) := by omega
    rw [this] at f3
    exact (Nat.dvd_add_left (dvd_add f1 f2)).1 f3
  have f5 : d₁ - 1 < 2 ^ (d₁ - 1) := Nat.lt_two_pow_self
  have f6 : 2 ^ (d₁ - 1) < 4 ^ 2 ^ (d₁ - 1) := Nat.lt_pow_self (by norm_num)
  exact absurd (Nat.le_of_dvd (by omega) f4) (by omega)

/-- For every `d ≥ 1` the set `shifted` contains the subsums of an infinite sequence translated by
`d`. -/
theorem exists_sums_shifted {d : ℕ} (hd : 1 ≤ d) : ∃ z : ℕ → ℕ, (∀ i, 0 < z i) ∧
    ∀ I : Finset ℕ, I.Nonempty → d + ∑ i ∈ I, z i ∈ shifted := by
  refine ⟨fun j => 4 ^ (2 ^ (d - 1) * (2 * j + 1)), fun j => by positivity, fun I hI =>
    ⟨d, hd, I.image fun j => 2 ^ (d - 1) * (2 * j + 1), hI.image _, fun i hi => ?_, ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact ⟨j, rfl⟩
  · rw [sum_image fun a _ b _ h => ?_]
    have := Nat.eq_of_mul_eq_mul_left (by positivity) h
    omega

theorem thick_shifted : Thick (posCompl shifted) := by
  intro L
  have h1 : L < 4 ^ L := Nat.lt_pow_self (by norm_num)
  refine ⟨2 * 4 ^ L, by omega, fun n h2 h3 => ⟨by omega, ?_⟩⟩
  rintro ⟨d, hd, s, hs, hsd, rfl⟩
  obtain ⟨h4, h5⟩ := shifted_bounds hd hs hsd
  rcases le_or_gt (s.max' hs) L with h | h
  · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) h
    omega
  · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) h
    rw [Nat.succ_eq_add_one, pow_succ] at this
    omega

end JSetsPrescribedDifferences

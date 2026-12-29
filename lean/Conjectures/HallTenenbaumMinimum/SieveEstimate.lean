import Conjectures.HallTenenbaumMinimum.Sieve
import Conjectures.HallTenenbaumMinimum.Primes
import Conjectures.HallTenenbaumMinimum.Lower

/-!
# Hall–Tenenbaum minimum: the sieve estimate

`sieve_estimate` is the sieve estimate (3) of `SIEVE.md`, deduced from the two-sided grouped
sieve `sieve_two_sided` and the Mertens estimate.
-/

namespace HallTenenbaumMinimum

open Finset Filter

theorem classes_residue (d a : ℕ) (hd : 0 < d) : Classes (fun n => n % d = a % d) d 1 := by
  refine ⟨hd, fun n => by rw [Nat.mod_mod], ?_⟩
  have : (range d).filter (fun n => n % d = a % d) = {a % d} := by
    ext n
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
    · rintro rfl; exact ⟨Nat.mod_lt _ hd, Nat.mod_mod _ _⟩
  have h := congrArg Finset.card this
  rw [card_singleton] at h
  convert h using 2
  ext n; simp only [mem_filter]

theorem classes_forbidden {p : ℕ} (hp : 0 < p) {A : Finset ℕ} (hA : A ⊆ range p) :
    Classes (fun n => n % p ∈ A) p A.card := by
  refine ⟨hp, fun n => by rw [Nat.mod_mod], ?_⟩
  congr 1
  ext n
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
  · intro h
    have h1 := mem_range.1 (hA h)
    exact ⟨h1, by rwa [Nat.mod_eq_of_lt h1]⟩

/-- **Sieve estimate** (3) of `SIEVE.md`. For `U` large in terms of `k` and `δ`, `2 ≤ z` with
`z ^ U ≤ x`, an interval `(u, v]` of length at least `x ^ δ`, one residue class modulo
`d ≤ x ^ (δ / 4)` and, at primes `2 k < p ≤ z` coprime to `d`, `1 ≤ ρ_p ≤ k` forbidden classes
`A p` modulo `p`, the number of integers of the interval in the class that avoid all forbidden
classes is comparable to `(v - u) / d ∏ (1 - ρ_p / p)`. -/
theorem sieve_estimate (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U c C x₀ : ℝ, 1 ≤ U ∧ 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ z : ℕ, 2 ≤ z →
      (z : ℝ) ^ U ≤ x → ∀ u v : ℕ, x ^ δ ≤ (v : ℝ) - u → ∀ d a : ℕ, 0 < d →
      (d : ℝ) ≤ x ^ (δ / 4) → ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ Nat.primesLE z →
      (∀ p ∈ 𝒬, 2 * k < p ∧ d.Coprime p) → ∀ A : ℕ → Finset ℕ,
      (∀ p ∈ 𝒬, A p ⊆ range p ∧ 1 ≤ (A p).card ∧ (A p).card ≤ k) →
      c * (((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) ≤
        (((Ioc u v).filter (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ) ∧
      (((Ioc u v).filter (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ) ≤
        C * (((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) := by
  obtain ⟨E, hE⟩ := sieve_two_sided k
  obtain ⟨c₁, hc₁, hmert⟩ := sum_inv_pool_bounds (2 * k)
  set U := 4 * E / δ + 1 with hU
  have hE0 : 0 ≤ 4 * (E : ℝ) / δ := by positivity
  have hU1 : 1 ≤ U := by linarith
  have hEU : (E : ℝ) / U ≤ δ / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 4 * (E : ℝ) / δ ≤ U := by linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  set κ := (k : ℝ) * c₁ + (k : ℝ) ^ 2 + Real.log 4 with hκ
  have hev : ∀ᶠ t : ℝ in atTop, (κ + k * Real.log t ≤ δ / 2 * t) ∧ Real.log 4 ≤ t :=
    (eventually_log_le κ k (by positivity)).and (eventually_ge_atTop _)
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_log_ge hev
  refine ⟨U, 1 / 4, 3, x₀, hU1, by norm_num, by norm_num, fun x hx z hz hzx u v hxv d a hd hdx 𝒬
    h𝒬 h𝒬' A hA => ?_⟩
  obtain ⟨hl1, hl4⟩ := hx₀' x hx
  have hx0 : 0 < x := by linarith
  set t := Real.log x with ht
  have hx4 : 4 ≤ x := by
    have := Real.exp_le_exp.2 hl4
    rwa [Real.exp_log (by norm_num), Real.exp_log hx0] at this
  have hz1 : (1 : ℝ) < z := by exact_mod_cast hz
  have hzx' : (z : ℝ) ≤ x :=
    le_trans (by simpa using Real.rpow_le_rpow_of_exponent_le hz1.le hU1) hzx
  -- the sieve inequality
  have hcl : ∀ p ∈ 𝒬, Classes (fun n => n % p ∈ A p) p (A p).card ∧ (A p).card ≤ k :=
    fun p hp => ⟨classes_forbidden (Nat.mem_primesLE.1 (h𝒬 hp)).2.pos (hA p hp).1, (hA p hp).2.2⟩
  have huv : u ≤ v := by
    have : (0 : ℝ) < (v : ℝ) - u := lt_of_lt_of_le (by positivity) hxv
    have : (u : ℝ) < v := by linarith
    exact_mod_cast this.le
  obtain ⟨hlo, hhi⟩ := hE z hz 𝒬 h𝒬 (fun p hp => (h𝒬' p hp).1) (fun p n => n % p ∈ A p)
    (fun p => (A p).card) hcl (fun n => n % d = a % d) d 1 (classes_residue d a hd)
    (fun p hp => (h𝒬' p hp).2) u v huv
  simp only [Nat.cast_one, one_mul] at hlo hhi
  set M := ((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) with hM
  set N := (((Ioc u v).filter (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ)
  -- the error is a quarter of the main term
  have herr : (z : ℝ) ^ E ≤ M / 4 := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hpos : ∀ p ∈ 𝒬, (2 * k : ℝ) < p := fun p hp => by exact_mod_cast (h𝒬' p hp).1
    -- the product
    have hprod : ∏ p ∈ 𝒬, (1 - (k : ℝ) / p) ≤ ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) := by
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have h1 := hpos p hp
        have hp0 : (0 : ℝ) < p := by linarith
        rw [sub_nonneg, div_le_one hp0]; linarith
      · have h1 := hpos p hp
        have hp0 : (0 : ℝ) < p := by linarith
        have : ((A p).card : ℝ) ≤ k := by exact_mod_cast (hA p hp).2.2
        have : ((A p).card : ℝ) / p ≤ k / p := div_le_div_of_nonneg_right this hp0.le
        linarith
    have hav := (avoid_bounds (k := k) (P := 2 * k) (by omega) le_rfl 𝒬
      (fun p hp => (h𝒬' p hp).1)).1
    set z' := max (z : ℝ) 4 with hz'
    have hz'4 : 4 ≤ z' := le_max_right _ _
    have hz'x : z' ≤ x := max_le hzx' hx4
    have hsub : 𝒬 ⊆ pool (2 * k) z' := fun p hp => by
      have h1 := Nat.mem_primesLE.1 (h𝒬 hp)
      refine (mem_pool (by linarith)).2 ⟨h1.2, (h𝒬' p hp).1, ?_⟩
      exact le_trans (by exact_mod_cast h1.1) (le_max_left _ _)
    have hsum : ∑ p ∈ 𝒬, 1 / (p : ℝ) ≤ Real.log t + c₁ := by
      have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity : ∀ p ∈ pool (2 * k) z',
        p ∉ 𝒬 → (0 : ℝ) ≤ 1 / (p : ℝ))
      have h2 := (hmert z' hz'4).2
      have h3 : Real.log (Real.log z') ≤ Real.log t :=
        Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hz'x)
      linarith
    have hP : Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) ≤ ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (hav.trans hprod)
      have := mul_le_mul_of_nonneg_left hsum hk0
      linarith
    -- the length over the modulus
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hlen : x ^ (3 * δ / 4) ≤ ((v : ℝ) - u) / d := by
      rw [le_div_iff₀ hd0]
      calc x ^ (3 * δ / 4) * d ≤ x ^ (3 * δ / 4) * x ^ (δ / 4) :=
            mul_le_mul_of_nonneg_left hdx (by positivity)
        _ = x ^ δ := by rw [← Real.rpow_add hx0]; ring_nf
        _ ≤ _ := hxv
    -- the error
    have hzE : (z : ℝ) ^ E ≤ x ^ (δ / 4) := by
      have h1 : (z : ℝ) ^ E = ((z : ℝ) ^ U) ^ ((E : ℝ) / U) := by
        rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by linarith), Real.rpow_natCast]
      rw [h1]
      calc ((z : ℝ) ^ U) ^ ((E : ℝ) / U) ≤ x ^ ((E : ℝ) / U) :=
            Real.rpow_le_rpow (by positivity) hzx (by positivity)
        _ ≤ x ^ (δ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) hEU
    have hfin : 4 * x ^ (δ / 4) ≤ x ^ (3 * δ / 4) * Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) := by
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← ht]
      have h4 : (4 : ℝ) * Real.exp (t * (δ / 4)) = Real.exp (Real.log 4 + t * (δ / 4)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [h4]
      apply Real.exp_le_exp.2
      rw [hκ] at hl1
      nlinarith
    have hP0 : 0 ≤ Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) := (Real.exp_pos _).le
    calc (z : ℝ) ^ E ≤ x ^ (δ / 4) := hzE
      _ ≤ x ^ (3 * δ / 4) * Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) / 4 := by linarith
      _ ≤ (((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul hlen hP hP0
            (le_trans (by positivity) hlen)) (by norm_num)
  have hz0 : 0 ≤ (z : ℝ) ^ E := by positivity
  have hlo' : M / 2 - (z : ℝ) ^ E ≤ N := by convert hlo using 3; ext n; simp only [mem_filter]
  have hhi' : N ≤ 2 * M + (z : ℝ) ^ E := by convert hhi using 3; ext n; simp only [mem_filter]
  constructor
  · linarith
  · linarith

end HallTenenbaumMinimum

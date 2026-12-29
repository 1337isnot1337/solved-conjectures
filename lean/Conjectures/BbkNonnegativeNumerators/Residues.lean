import Conjectures.BbkNonnegativeNumerators.Criterion
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Residues at roots of unity and rounding

Lemma 2 of the written proof: the periodic part of the coefficients of `P a b` is a sum of integer
functions `g_d` of period `d ∈ Δ`, and for `d ≥ 5` the oscillation of `g_d` is at most
`2 Φ_d + τ_d`, where `Φ_d` is the sum of the absolute values of the residues of order `d`.
-/

namespace BbkNonnegativeNumerators

open Finset Polynomial

/-- The factor of `1 - q^m` that remains at `ζ` when a simple zero at `ζ` is divided out by
`1 - q / ζ`: it is `m` if `ζ^m = 1` and `1 - ζ^m` otherwise. -/
noncomputable def factorAt (ζ : ℂ) (m : ℕ) : ℂ := if orderOf ζ ∣ m then (m : ℂ) else 1 - ζ ^ m

/-- The residue `R_ζ` of `P a b` at a root of unity `ζ`: the coefficient of `1 / (1 - q / ζ)` in the
partial fraction expansion.  It is `0` if `ζ` is not a pole, that is, if the numerator vanishes at
`ζ` to at least the order of the denominator. -/
noncomputable def residue (a b : ℕ) (ζ : ℂ) : ℂ :=
  if countX a (orderOf ζ) = countM a b (orderOf ζ) + 1 then
    (∏ j ∈ Ico 1 a, factorAt ζ (2 * b + 1 + 2 * j)) / ∏ j ∈ Icc 1 a, factorAt ζ (2 * j + 1)
  else 0

/-- `Φ_d`, the sum of `|R_ζ|` over the poles `ζ` of order `d`. -/
noncomputable def Phi (a b d : ℕ) : ℝ := ∑ ζ ∈ primitiveRoots d ℂ, ‖residue a b ζ‖

/-- `τ_d`, the number of `e ∈ Δ` with `e ≠ d` such that `e ∣ d` or `d ∣ e`. -/
def tauAt (a d : ℕ) : ℕ := ((Delta a).filter fun e => e ≠ d ∧ (e ∣ d ∨ d ∣ e)).card

/-- `τ(a)`, the sum of `τ_d` over `d ∈ Δ`, `d ≥ 5`. -/
def tau (a : ℕ) : ℕ := ∑ d ∈ (Delta a).erase 3, tauAt a d

/-! ### The residues from the partial fractions -/

/-- `1 - q^m` divided by `1 - q / ζ` if `ζ^m = 1`, and `1 - q^m` otherwise. -/
noncomputable def factorPoly (ζ : ℂ) (m : ℕ) : ℂ[X] :=
  if orderOf ζ ∣ m then ∑ i ∈ range m, (C ζ⁻¹ * X) ^ i else 1 - X ^ m

theorem one_sub_eq_factorPoly (ζ : ℂ) (m : ℕ) :
    (1 - X ^ m : ℂ[X]) =
      (1 - C ζ⁻¹ * X) ^ (if orderOf ζ ∣ m then 1 else 0) * factorPoly ζ m := by
  rw [factorPoly]
  split_ifs with h
  · rw [pow_one, mul_neg_geom_sum, mul_pow, ← C_pow, inv_pow, orderOf_dvd_iff_pow_eq_one.1 h]
    simp
  · simp

theorem eval_factorPoly {ζ : ℂ} (hζ : ζ ≠ 0) (m : ℕ) :
    (factorPoly ζ m).eval ζ = factorAt ζ m := by
  rw [factorPoly, factorAt]
  split_ifs
  · simp [eval_finsetSum, hζ]
  · simp

theorem factorAt_ne_zero (ζ : ℂ) {m : ℕ} (hm : m ≠ 0) : factorAt ζ m ≠ 0 := by
  rw [factorAt]
  split_ifs with h
  · exact_mod_cast hm
  · rw [sub_ne_zero]
    exact fun h' => h (orderOf_dvd_iff_pow_eq_one.2 h'.symm)

theorem prod_one_sub {ι : Type*} (ζ : ℂ) (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (1 - X ^ f i : ℂ[X]) =
      (1 - C ζ⁻¹ * X) ^ (s.filter fun i => orderOf ζ ∣ f i).card *
        ∏ i ∈ s, factorPoly ζ (f i) := by
  rw [prod_congr rfl fun i _ => one_sub_eq_factorPoly ζ (f i), prod_mul_distrib, prod_pow_eq_pow_sum,
    card_filter]

/-- The residue as a sum of the values of the partial numerators. -/
theorem residue_eq_sum {a b : ℕ} (ha : 1 ≤ a) {v : ℤ[X]} {r : ℕ → ℤ[X]}
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hord : orderOf ζ ∈ Delta a) :
    residue a b ζ = ∑ d ∈ (Delta a).filter fun d => orderOf ζ ∣ d,
      ((r d).map (Int.castRingHom ℂ)).eval ζ / d := by
  set e := orderOf ζ with he
  set l : ℂ[X] := 1 - C ζ⁻¹ * X with hl
  have hl0 : l ≠ 0 := fun h0 => by
    have := congrArg (coeff · 0) h0
    simp [hl] at this
  have hle : l.eval ζ = 0 := by simp [hl, hζ]
  set φ := Int.castRingHom ℂ
  -- factorizations of the three products
  have hA : (numer a b).map φ = l ^ countM a b e *
      ∏ j ∈ Ico 1 a, factorPoly ζ (2 * b + 1 + 2 * j) := by
    rw [numer, Polynomial.map_prod, countM, ← prod_one_sub]
    simp
  have hcount : ((Delta a).filter fun d => e ∣ d).card = countX a e := by
    rw [countX, Delta, filter_image, card_image_of_injective _ double_injective]
  obtain ⟨n, hn⟩ : ∃ n, countX a e = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rw [← hcount, Finset.card_ne_zero]
    exact ⟨e, mem_filter.2 ⟨hord, dvd_rfl⟩⟩
  have hB : (denom a).map φ = l ^ (n + 1) * ∏ d ∈ Delta a, factorPoly ζ d := by
    have := prod_one_sub ζ (Delta a) (fun d => d)
    rw [denom, Polynomial.map_prod, ← hn, ← hcount, ← this]
    simp
  have hE : ∀ d ∈ Delta a, (denomErase a d).map φ =
      l ^ (if e ∣ d then n else n + 1) * ∏ x ∈ (Delta a).erase d, factorPoly ζ x := by
    intro d hd
    have := prod_one_sub ζ ((Delta a).erase d) (fun d => d)
    rw [filter_erase] at this
    have hc : (((Delta a).filter fun d => e ∣ d).erase d).card =
        if e ∣ d then n else n + 1 := by
      split_ifs with hed
      · rw [card_erase_of_mem (mem_filter.2 ⟨hd, hed⟩), hcount, hn, Nat.add_sub_cancel]
      · rw [erase_eq_of_notMem (fun h => hed (mem_filter.1 h).2), hcount, hn]
    rw [denomErase, Polynomial.map_prod, ← hc, ← this]
    simp
  have hnM : n ≤ countM a b e := by
    have := countX_le ha b (mem_Delta.1 hord).1
    omega
  have key : l ^ (countM a b e - n) * ∏ j ∈ Ico 1 a, factorPoly ζ (2 * b + 1 + 2 * j) =
      l * ((v.map φ) * ∏ d ∈ Delta a, factorPoly ζ d) + ∑ d ∈ Delta a,
        (r d).map φ * (l ^ (if e ∣ d then 0 else 1) *
          ∏ x ∈ (Delta a).erase d, factorPoly ζ x) := by
    apply mul_left_cancel₀ (pow_ne_zero n hl0)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnM, ← hA, h, Polynomial.map_add,
      Polynomial.map_mul, hB, Polynomial.map_sum, mul_add, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun d hd => ?_
      rw [Polynomial.map_mul, hE d hd]
      split_ifs
      · ring
      · ring
  have hev := congrArg (eval ζ) key
  rw [eval_mul, eval_pow, hle, eval_add, eval_mul, hle, zero_mul, zero_add, eval_finsetSum,
    eval_prod, prod_congr rfl fun j _ => eval_factorPoly hζ _] at hev
  have hX : ∏ j ∈ Icc 1 a, factorAt ζ (2 * j + 1) = ∏ d ∈ Delta a, factorAt ζ d := by
    rw [Delta, prod_image double_injective.injOn]
  have hX0 : ∏ d ∈ Delta a, factorAt ζ d ≠ 0 := prod_ne_zero_iff.2 fun d hd =>
    factorAt_ne_zero ζ (by have := (mem_Delta.1 hd).2.1; omega)
  have hsum : ∑ d ∈ Delta a, eval ζ ((r d).map φ * (l ^ (if e ∣ d then 0 else 1) *
        ∏ x ∈ (Delta a).erase d, factorPoly ζ x)) =
      (∑ d ∈ (Delta a).filter fun d => e ∣ d, ((r d).map φ).eval ζ / d) *
        ∏ d ∈ Delta a, factorAt ζ d := by
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun d hd => ?_
    split_ifs with hed
    · have hd0 : (d : ℂ) ≠ 0 := by
        have := (mem_Delta.1 hd).2.1
        exact_mod_cast (by omega)
      rw [← mul_prod_erase _ _ hd, eval_mul, pow_zero, one_mul, eval_prod,
        prod_congr rfl fun x _ => eval_factorPoly hζ x]
      have : factorAt ζ d = d := by rw [factorAt, ite_eq_left hed]
      rw [this]
      field_simp
    · rw [eval_mul, eval_mul, pow_one, hle, zero_mul, mul_zero, zero_mul]
  rw [hsum] at hev
  rw [residue, ← he, hX, hn]
  split_ifs with hc
  · have : countM a b e - n = 0 := by omega
    rw [this, pow_zero, one_mul] at hev
    rw [hev, mul_div_cancel_right₀ _ hX0]
  · have : countM a b e - n ≠ 0 := by omega
    rw [zero_pow this, zero_mul] at hev
    exact ((mul_eq_zero.1 hev.symm).resolve_right hX0).symm

/-! ### Fourier expansion of a periodic integer function -/

theorem sum_nthRoots_zpow {d : ℕ} (hd : d ≠ 0) (k : ℤ) :
    ∑ ζ ∈ nthRootsFinset d (1 : ℂ), ζ ^ k = if (d : ℤ) ∣ k then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd⟩
  have hω := Complex.isPrimitiveRoot_exp d hd
  set ω := Complex.exp (2 * Real.pi * Complex.I / d)
  have himg : nthRootsFinset d (1 : ℂ) = (range d).image fun j => ω ^ j := by
    ext ζ
    rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hd), mem_image]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := hω.eq_pow_of_pow_eq_one h
      exact ⟨i, mem_range.2 hi, rfl⟩
    · rintro ⟨i, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hinj : Set.InjOn (fun j => ω ^ j) (range d) := fun i hi j hj h =>
    hω.pow_inj (mem_range.1 hi) (mem_range.1 hj) h
  rw [himg, sum_image hinj]
  have h1 : ∀ j ∈ range d, (ω ^ j) ^ k = (ω ^ k) ^ j := fun j _ => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [sum_congr rfl h1]
  split_ifs with h
  · rw [(hω.zpow_eq_one_iff_dvd k).2 h]
    simp
  · have hne : ω ^ k ≠ 1 := fun h' => h ((hω.zpow_eq_one_iff_dvd k).1 h')
    have := mul_neg_geom_sum (ω ^ k) d
    rw [← zpow_natCast (ω ^ k) d, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hω.pow_eq_one,
      one_zpow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)

/-- The part of the Fourier expansion of `per d r` that belongs to the roots of unity of exact
order `e`. -/
noncomputable def part (d : ℕ) (r : ℤ[X]) (e : ℕ) (m : ℤ) : ℂ :=
  ∑ ζ ∈ primitiveRoots e ℂ, (r.map (Int.castRingHom ℂ)).eval ζ / d * ζ ^ (-m)

theorem per_eq_sum_part {d : ℕ} (hd : d ≠ 0) {r : ℤ[X]} (hr : r.degree < d) (m : ℤ) :
    (per d r m : ℂ) = ∑ e ∈ d.divisors, part d r e m := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have h1 : ∑ e ∈ d.divisors, part d r e m =
      ∑ ζ ∈ nthRootsFinset d (1 : ℂ), (r.map (Int.castRingHom ℂ)).eval ζ / d * ζ ^ (-m) := by
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, sum_biUnion]
    · rfl
    · intro e _ e' _ hne
      exact IsPrimitiveRoot.disjoint hne
  have hnat : r.natDegree < d := by
    by_cases h0 : r = 0
    · simpa [h0] using Nat.pos_of_ne_zero hd
    · exact (natDegree_lt_iff_degree_lt h0).2 hr
  have h2 : ∀ ζ ∈ nthRootsFinset d (1 : ℂ),
      (r.map (Int.castRingHom ℂ)).eval ζ / d * ζ ^ (-m) =
        ∑ i ∈ range d, (r.coeff i : ℂ) / d * ζ ^ ((i : ℤ) - m) := by
    intro ζ hζ
    have hz : ζ ≠ 0 := fun h => by
      rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hd), h, zero_pow hd] at hζ
      exact zero_ne_one hζ
    rw [eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) hnat), sum_div, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ hz, zpow_natCast, coeff_map]
    simp only [eq_intCast]
    ring
  rw [h1, sum_congr rfl h2, sum_comm]
  simp_rw [← mul_sum, sum_nthRoots_zpow hd]
  have hmod0 : 0 ≤ m % d := Int.emod_nonneg _ (by exact_mod_cast hd)
  have hmodlt : m % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hd)
  rw [sum_eq_single (m % d).toNat]
  · rw [ite_eq_left, per]
    · field_simp
    · rw [Int.toNat_of_nonneg hmod0]
      exact (Int.emod_emod_of_dvd m dvd_rfl |> Int.ModEq.symm).dvd
  · intro i hi hne
    rw [ite_eq_right, mul_zero]
    intro hdvd
    apply hne
    have h3 : (m % d) = i := by
      have := Int.emod_emod_of_dvd m (dvd_refl (d : ℤ))
      have h4 : m % d = (i : ℤ) % d := (Int.modEq_iff_dvd.2 hdvd)
      rw [h4, Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.1 hi)]
    omega
  · intro h
    exact absurd (mem_range.2 (by omega)) h

end BbkNonnegativeNumerators

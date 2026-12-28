import Conjectures.ErdosAdjacentGcdPermutations.Family
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Permutations with liminf `108 / 215` and `125 / 248`

These are the two choices of scales in Sections 3 and 4 of the written proof.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology

/-- The entries `9, 36, 12, 24, 8` of the first block. -/
def multA : Finset ℕ := {9, 36, 12, 24, 8}

/-- The entries `15, 60, 20, 80, 16` of the second block. -/
def multB : Finset ℕ := {15, 60, 20, 80, 16}

/-- First example: blocks `k * (9, 36, 12, 24, 8)` with `k` coprime to `6`. -/
def K₁ (m k : ℕ) : Prop := m ∈ multA ∧ Rough 3 k

/-- Second example: `k * (9, 36, 12, 24, 8)` with `4 ∣ v₂ k`, `2 ∣ v₃ k`, `v₅ k = 0`, together with
`k * (15, 60, 20, 80, 16)` with `v₂ k mod 4 ∈ {0, 1}` and `v₃ k = v₅ k = 0`. -/
def K₂ (m k : ℕ) : Prop :=
  (m ∈ multA ∧ 4 ∣ k.factorization 2 ∧ 2 ∣ k.factorization 3 ∧ k.factorization 5 = 0) ∨
    (m ∈ multB ∧ k.factorization 2 % 4 ≤ 1 ∧ k.factorization 3 = 0 ∧ k.factorization 5 = 0)

/-- Exponents of `2, 3, 5` in the multipliers. -/
def ex : ℕ → ℕ × ℕ × ℕ
  | 9 => (0, 2, 0) | 36 => (2, 2, 0) | 12 => (2, 1, 0) | 24 => (3, 1, 0) | 8 => (3, 0, 0)
  | 15 => (0, 1, 1) | 60 => (2, 1, 1) | 20 => (2, 0, 1) | 80 => (4, 0, 1) | 16 => (4, 0, 0)
  | _ => (0, 0, 0)

lemma ex_spec : ∀ m ∈ mults, m = 2 ^ (ex m).1 * 3 ^ (ex m).2.1 * 5 ^ (ex m).2.2 := by decide

lemma fact_mul {m k : ℕ} (hm : m ∈ mults) (hk : 0 < k) :
    (m * k).factorization 2 = (ex m).1 + k.factorization 2 ∧
    (m * k).factorization 3 = (ex m).2.1 + k.factorization 3 ∧
    (m * k).factorization 5 = (ex m).2.2 + k.factorization 5 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hm0 : m ≠ 0 := by have := (mults_spec m hm).1; omega
  rw [Nat.factorization_mul hm0 hk.ne']
  have h : m.factorization = Finsupp.single 2 (ex m).1 + Finsupp.single 3 (ex m).2.1 +
      Finsupp.single 5 (ex m).2.2 := by
    conv_lhs => rw [ex_spec m hm]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), h2.factorization_pow,
      h3.factorization_pow, h5.factorization_pow]
  simp [h]

lemma smooth_mults : ∀ m ∈ mults, Smooth 5 m := by
  intro m hm
  refine ⟨(mults_spec m hm).1, fun p hp hd => ?_⟩
  rw [ex_spec m hm] at hd
  rcases hp.dvd_mul.1 hd with hd | hd
  · rcases hp.dvd_mul.1 hd with hd | hd
    · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)).trans (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)

lemma smooth_multA : ∀ m ∈ multA, Smooth 3 m := by
  intro m hm
  have hm' : m ∈ mults ∧ (ex m).2.2 = 0 := (by decide : ∀ m ∈ multA, m ∈ mults ∧ (ex m).2.2 = 0) m hm
  refine ⟨(mults_spec m hm'.1).1, fun p hp hd => ?_⟩
  rw [ex_spec m hm'.1, hm'.2, pow_zero, mul_one] at hd
  rcases hp.dvd_mul.1 hd with hd | hd
  · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)

lemma Rough.fact {j r p : ℕ} (hr : Rough j r) (hp : p.Prime) (hpj : p ≤ j) :
    r.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hr.2 p hp hpj)

lemma factorial_fact {z : ℕ} (hz : z ∈ Part.Zf) :
    4 ≤ z.factorization 2 ∧ 2 ≤ z.factorization 5 := by
  obtain ⟨n, hn, rfl⟩ := hz
  have h2 : Nat.Prime 2 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h1 : Nat.factorial 10 ∣ n.factorial := Nat.factorial_dvd_factorial hn
  have h0 := n.factorial_ne_zero
  exact ⟨(h2.pow_dvd_iff_le_factorization h0).1 (dvd_trans (by decide) h1),
    (h5.pow_dvd_iff_le_factorization h0).1 (dvd_trans (by decide) h1)⟩

lemma multA_sub : ∀ m ∈ multA, m ∈ mults ∧ (nx m ≠ 0 → nx m ∈ multA) := by decide
lemma multB_sub : ∀ m ∈ multB, m ∈ mults ∧ (nx m ≠ 0 → nx m ∈ multB) := by decide

lemma fam₁ : Fam K₁ 3 where
  uniq m hm m' hm' k k' hk hk' h h' he := by
    obtain ⟨a1, a2, -⟩ := fact_mul hm hk
    obtain ⟨b1, b2, -⟩ := fact_mul hm' hk'
    rw [he, b1, h.2.fact (by norm_num) (by norm_num), h'.2.fact (by norm_num) (by norm_num)] at a1
    rw [he, b2, h.2.fact (by norm_num) (by norm_num), h'.2.fact (by norm_num) (by norm_num)] at a2
    exact (by decide : ∀ m ∈ multA, ∀ m' ∈ multA, (ex m').1 + 0 = (ex m).1 + 0 →
      (ex m').2.1 + 0 = (ex m).2.1 + 0 → m = m') m h.1 m' h'.1 a1 a2
  step m _ k h hn := ⟨(multA_sub m h.1).2 hn, h.2⟩
  smooth m _ k h := smooth_multA m h.1
  rough m r k hr hk := by
    refine and_congr_right fun _ => ⟨fun h => ⟨hk, fun p hp hpj hd => ?_⟩, fun h => hr.mul h⟩
    exact h.2 p hp hpj (Dvd.dvd.mul_left hd r)
  res m hm k hk h hz := by
    have h1 := (factorial_fact hz).1
    rw [(fact_mul hm hk).1, h.2.fact (by norm_num) (by norm_num)] at h1
    exact absurd h1 ((by decide : ∀ m ∈ multA, ¬ 4 ≤ (ex m).1 + 0) m h.1)

lemma fam₂ : Fam K₂ 5 where
  uniq m hm m' hm' k k' hk hk' h h' he := by
    obtain ⟨a1, a2, a3⟩ := fact_mul hm hk
    obtain ⟨b1, b2, b3⟩ := fact_mul hm' hk'
    rw [he, b1] at a1
    rw [he, b2] at a2
    rw [he, b3] at a3
    unfold K₂ at h h'
    generalize k.factorization 2 = x2 at *
    generalize k.factorization 3 = x3 at *
    generalize k.factorization 5 = x5 at *
    generalize k'.factorization 2 = y2 at *
    generalize k'.factorization 3 = y3 at *
    generalize k'.factorization 5 = y5 at *
    clear he hm hm'
    simp only [multA, multB, mem_insert, mem_singleton] at h h'
    rcases h with ⟨rfl | rfl | rfl | rfl | rfl, h1, h2, h3⟩ | ⟨rfl | rfl | rfl | rfl | rfl, h1, h2, h3⟩ <;>
    rcases h' with ⟨rfl | rfl | rfl | rfl | rfl, i1, i2, i3⟩ | ⟨rfl | rfl | rfl | rfl | rfl, i1, i2, i3⟩ <;>
    first
    | rfl
    | (exfalso; simp only [ex] at a1 a2 a3; omega)
  step m _ k h hn := by
    rcases h with h | h
    · exact Or.inl ⟨(multA_sub m h.1).2 hn, h.2⟩
    · exact Or.inr ⟨(multB_sub m h.1).2 hn, h.2⟩
  smooth m hm k _ := smooth_mults m hm
  rough m r k hr hk := by
    unfold K₂
    rw [Nat.factorization_mul hr.1.ne' hk.ne']
    simp only [Finsupp.add_apply, hr.fact (by norm_num : Nat.Prime 2) (by norm_num),
      hr.fact (by norm_num : Nat.Prime 3) (by norm_num),
      hr.fact (by norm_num : Nat.Prime 5) (by norm_num), zero_add]
  res m hm k hk h hz := by
    have h1 := (factorial_fact hz).2
    have h2 : k.factorization 5 = 0 := h.elim (fun h => h.2.2.2) fun h => h.2.2.2
    rw [(fact_mul hm hk).2.2, h2] at h1
    exact absurd h1 ((by decide : ∀ m ∈ mults, ¬ 2 ≤ (ex m).2.2 + 0) m hm)

lemma delta_three : delta 3 = 1 / 3 := by
  have : primesTo 3 = {2, 3} := by decide
  rw [delta, this]
  norm_num

lemma primesTo_five : primesTo 5 = {2, 3, 5} := by decide

lemma delta_five : delta 5 = 4 / 15 := by
  rw [delta, primesTo_five]
  norm_num

lemma smooth_eq {k : ℕ} (hk : Smooth 5 k) :
    k = 2 ^ k.factorization 2 * 3 ^ k.factorization 3 * 5 ^ k.factorization 5 := by
  have h : sp 5 (1 * k) = k := sp_mul ⟨one_pos, fun p hp _ hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)⟩ hk
  rw [one_mul, sp, primesTo_five] at h
  conv_lhs => rw [← h]
  simp [mul_assoc]

lemma fact_two_three (e f : ℕ) : (2 ^ e * 3 ^ f).factorization 2 = e ∧
    (2 ^ e * 3 ^ f).factorization 3 = f ∧ (2 ^ e * 3 ^ f).factorization 5 = 0 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  rw [Nat.factorization_mul (by positivity) (by positivity), h2.factorization_pow,
    h3.factorization_pow]
  simp

lemma smooth_two_three (e f : ℕ) : Smooth 5 (2 ^ e * 3 ^ f) := by
  refine ⟨by positivity, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.1 hd with hd | hd
  · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)).trans (by norm_num)
  · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)).trans (by norm_num)

/-- Reciprocal sum of the scales `16 ^ i * 9 ^ l`. -/
lemma sumA : HasSum (Set.indicator {k | Smooth 5 k ∧
    (4 ∣ k.factorization 2 ∧ 2 ∣ k.factorization 3 ∧ k.factorization 5 = 0)}
      fun k : ℕ => 1 / (k : ℝ)) (6 / 5) := by
  let φ : ℕ × ℕ → ℕ := fun x => 2 ^ (4 * x.1) * 3 ^ (2 * x.2)
  have hφ : Function.Injective φ := by
    intro x y h
    obtain ⟨h1, h2, -⟩ := fact_two_three (4 * x.1) (2 * x.2)
    obtain ⟨h3, h4, -⟩ := fact_two_three (4 * y.1) (2 * y.2)
    have h5 : 2 ^ (4 * x.1) * 3 ^ (2 * x.2) = 2 ^ (4 * y.1) * 3 ^ (2 * y.2) := h
    rw [h5] at h1 h2
    exact Prod.ext (by omega) (by omega)
  refine (hφ.hasSum_iff fun k hk => ?_).1 ?_
  · refine Set.indicator_of_notMem (fun h => hk ?_) _
    obtain ⟨h1, ⟨i, hi⟩, ⟨l, hl⟩, h4⟩ := h
    refine ⟨(i, l), ?_⟩
    have := smooth_eq h1
    rw [hi, hl, h4, pow_zero, mul_one] at this
    exact this.symm
  · have g1 := hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)
    have g2 := hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
    have g3 := g1.mul g2 (g1.summable.mul_of_nonneg g2.summable (fun _ => by positivity)
      fun _ => by positivity)
    convert g3 using 1
    · funext x
      obtain ⟨h1, h2, h3⟩ := fact_two_three (4 * x.1) (2 * x.2)
      have h : φ x ∈ {k | Smooth 5 k ∧
          (4 ∣ k.factorization 2 ∧ 2 ∣ k.factorization 3 ∧ k.factorization 5 = 0)} :=
        ⟨smooth_two_three _ _, h1 ▸ Dvd.intro _ rfl, h2 ▸ Dvd.intro _ rfl, h3⟩
      rw [Function.comp, Set.indicator_of_mem h]
      simp only [φ, pow_mul]
      push_cast
      rw [one_div_pow, one_div_pow]
      norm_num
      ring
    · norm_num

/-- Reciprocal sum of the scales `16 ^ i` and `2 * 16 ^ i`. -/
lemma sumB : HasSum (Set.indicator {k | Smooth 5 k ∧
    (k.factorization 2 % 4 ≤ 1 ∧ k.factorization 3 = 0 ∧ k.factorization 5 = 0)}
      fun k : ℕ => 1 / (k : ℝ)) (8 / 5) := by
  let φ : ℕ × Fin 2 → ℕ := fun x => 2 ^ (4 * x.1 + x.2) * 3 ^ 0
  have hφ : Function.Injective φ := by
    intro x y h
    obtain ⟨h1, -, -⟩ := fact_two_three (4 * x.1 + x.2) 0
    obtain ⟨h3, -, -⟩ := fact_two_three (4 * y.1 + y.2) 0
    have h5 : 2 ^ (4 * x.1 + (x.2 : ℕ)) * 3 ^ 0 = 2 ^ (4 * y.1 + (y.2 : ℕ)) * 3 ^ 0 := h
    rw [h5] at h1
    have h6 := x.2.2
    have h7 := y.2.2
    exact Prod.ext (by omega) (Fin.ext (by omega))
  refine (hφ.hasSum_iff fun k hk => ?_).1 ?_
  · refine Set.indicator_of_notMem (fun h => hk ?_) _
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨(k.factorization 2 / 4, ⟨k.factorization 2 % 4, by omega⟩), ?_⟩
    have := smooth_eq h1
    rw [h3, h4] at this
    simp only [φ, Nat.div_add_mod]
    simpa using this.symm
  · have g1 := hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)
    have g2 := hasSum_fintype (fun e : Fin 2 => (1 / 2 : ℝ) ^ (e : ℕ))
    have g3 := g1.mul g2 (g1.summable.mul_of_nonneg g2.summable (fun _ => by positivity)
      fun _ => by positivity)
    convert g3 using 1
    · funext x
      obtain ⟨h1, h2, h3⟩ := fact_two_three (4 * x.1 + x.2) 0
      have h0 := x.2.2
      have h : φ x ∈ {k | Smooth 5 k ∧
          (k.factorization 2 % 4 ≤ 1 ∧ k.factorization 3 = 0 ∧ k.factorization 5 = 0)} :=
        ⟨smooth_two_three _ _, by
          change (2 ^ (4 * x.1 + (x.2 : ℕ)) * 3 ^ 0).factorization 2 % 4 ≤ 1
          rw [h1]; omega, h2, h3⟩
      rw [Function.comp, Set.indicator_of_mem h]
      simp only [φ, pow_add, pow_mul]
      push_cast
      rw [one_div_pow, one_div_pow]
      norm_num
      ring
    · norm_num [Fin.sum_univ_two]

lemma sum_mults (f : ℕ → ℝ) : ∑ m ∈ mults, f m =
    f 9 + f 36 + f 12 + f 24 + f 8 + f 15 + f 60 + f 20 + f 80 + f 16 := by
  simp [mults]
  ring

lemma dens₁ : (famPart fam₁).dens 3 = 215 / 108 := by
  have h := fam_mass fam₁ (fun m => if m ∈ multA then 1 else 0) (fun m _ => by
    by_cases hA : m ∈ multA
    · simp only [hA, ite_true]
      have h1 : {k | Smooth 3 k ∧ K₁ m k} = {1} := by
        ext k
        constructor
        · rintro ⟨h1, -, h2⟩
          exact (Nat.coprime_self k).1 (h2.coprime h1)
        · rintro rfl
          exact ⟨⟨one_pos, fun p hp hd => absurd (Nat.dvd_one.1 hd) hp.one_lt.ne'⟩, hA, one_pos,
            fun p hp _ hd => absurd (Nat.dvd_one.1 hd) hp.one_lt.ne'⟩
      rw [h1]
      convert hasSum_single (1 : ℕ) (f := Set.indicator {1} fun k : ℕ => 1 / (k : ℝ))
        (fun k hk => Set.indicator_of_notMem (by simpa using hk) _) using 1
      simp
    · simp only [hA, ite_false]
      have h1 : {k | Smooth 3 k ∧ K₁ m k} = ∅ := by
        ext k
        simp [K₁, hA]
      rw [h1, Set.indicator_empty]
      exact hasSum_zero)
  rw [Part.dens, h, delta_three, sum_mults]
  norm_num [corr, nx, lb, multA]

lemma dens₂ : (famPart fam₂).dens 5 = 248 / 125 := by
  have h := fam_mass fam₂ (fun m => if m ∈ multA then 6 / 5 else 8 / 5) (fun m hm => by
    by_cases hA : m ∈ multA
    · have hB : m ∉ multB := (by decide : ∀ m ∈ multA, m ∉ multB) m hA
      simp only [hA, ite_true, K₂, hB, true_and, false_and, or_false]
      exact sumA
    · have hB : m ∈ multB := (by decide : ∀ m ∈ mults, m ∉ multA → m ∈ multB) m hm hA
      simp only [hA, ite_false, K₂, hB, true_and, false_and, false_or]
      exact sumB)
  rw [Part.dens, h, delta_five, sum_mults]
  norm_num [corr, nx, lb, multA]

lemma exists_rough (j N : ℕ) : ∃ k, N < k ∧ Rough j k := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (N + j + 1)
  refine ⟨p, by omega, hp'.pos, fun q hq hqj hd => ?_⟩
  have := (Nat.prime_dvd_prime_iff_eq hq hp').1 hd
  omega

/-- **Section 3.**  A permutation with `L a = 108 / 215`.  Its gcd at position `18` is `8`. -/
theorem exists_first : ∃ a : Equiv.Perm ℕ+, L a = 108 / 215 ∧ g a 18 = 8 := by
  obtain ⟨π, h1, h2⟩ := fam_perm fam₁ (by norm_num) dens₁
    ⟨by decide, one_pos, fun p hp _ hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)⟩ (fun N => by
      obtain ⟨k, h1, h2⟩ := exists_rough 3 N
      exact ⟨k, h1, by decide, h2⟩)
  refine ⟨π, ?_, h2⟩
  rw [h1, one_div_div, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **Section 4.**  A permutation with `L b = 125 / 248`.  Its gcd at position `18` is `8`. -/
theorem exists_second : ∃ b : Equiv.Perm ℕ+, L b = 125 / 248 ∧ g b 18 = 8 := by
  obtain ⟨π, h1, h2⟩ := fam_perm fam₂ (by norm_num) dens₂ (Or.inl ⟨by decide, by simp⟩) (fun N => by
      obtain ⟨k, h1, h2⟩ := exists_rough 5 N
      refine ⟨k, h1, Or.inl ⟨by decide, ?_⟩⟩
      rw [h2.fact (by norm_num) (by norm_num), h2.fact (by norm_num) (by norm_num),
        h2.fact (by norm_num) (by norm_num)]
      simp)
  refine ⟨π, ?_, h2⟩
  rw [h1, one_div_div, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end ErdosAdjacentGcdPermutations

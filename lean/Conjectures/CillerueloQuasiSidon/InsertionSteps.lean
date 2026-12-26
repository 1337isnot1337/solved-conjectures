import Conjectures.CillerueloQuasiSidon.Equidistribution
import Conjectures.CillerueloQuasiSidon.Transition

/-!
# Choosing steps at an insertion (joins.md, "Choosing steps")

At an insertion boundary the new steps `1 + L (z + i)` (`stepZ`) have to lie in `[A, 2A]`, be
pairwise coprime, and be invertible and separated modulo `G b_j` for the primes `b_j` coming from
the new lower layout and the difference sets `E_j`. The separation fails only when `μ a⁻¹` falls
into a short interval of `𝔽_{b_j}`, which `card_inv_interval_le` (Kloosterman-type equidistribution
of inverses) counts.

* `viol_imp`, `card_dvd_step_le`, `card_bad_sep`: the number of bad `z` in a window.
* `exists_steps_insertion`: a good `z` exists as soon as the weighted count `hcount` is below the
  window length.
* `err_small`, `term_bound`: the error term `3 (2 + log b)^2 b^{3/4}` is `≤ ε b` for large `b`,
  and one term of the union bound is bounded in terms of `A`, `K = 2^W`.
* `exists_insertion_steps`: the count `hcount` holds for every sufficiently large `A`, given
  `K ≥ 448 n m`, primes `b_j` with `A K < F b_j ≤ 4 A K` and sets `E_j` of at most `8 F` integers of
  absolute value at most `F²`.
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon


/-- A violation of the separation condition for `Q = G b` gives `μ a⁻¹` in a short interval of
`𝔽_b`, where `μ = d / G` (joins.md, "Choosing steps"). -/
lemma viol_imp {G b a A Dmax : ℕ} [hb : Fact b.Prime] (hG : 1 ≤ G) (hGb : G < b)
    (ha1 : (G : ℤ) ∣ (a : ℤ) - 1) {d : ℤ} (hd : |d| ≤ Dmax) (hd0 : d ≠ 0) (hDb : Dmax < b)
    {k : ℤ} (hk : |k| ≤ 2 * A) (h : (a : ZMod (G * b)) * (k : ZMod (G * b)) = (d : ZMod (G * b))) :
    ∃ t : ℕ, t < 2 * ((2 * A + Dmax) / G) + 1 ∧
      ((d : ZMod b) * (G : ZMod b)⁻¹) * (a : ZMod b)⁻¹ =
        ((d : ZMod b) * (G : ZMod b)⁻¹ - (((2 * A + Dmax) / G : ℕ) : ZMod b)) + (t : ZMod b) := by
  have hb1 := hb.out
  -- the congruence modulo `G b`
  have h1 : ((G * b : ℕ) : ℤ) ∣ (a : ℤ) * k - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h ⊢
    rw [h, sub_self]
  have hGX : (G : ℤ) ∣ (a : ℤ) * k - d := by
    refine (show (G : ℤ) ∣ ((G * b : ℕ) : ℤ) from ⟨(b : ℤ), by push_cast; ring⟩).trans h1
  have hbX : (b : ℤ) ∣ (a : ℤ) * k - d := by
    refine (show (b : ℤ) ∣ ((G * b : ℕ) : ℤ) from ⟨(G : ℤ), by push_cast; ring⟩).trans h1
  -- `k - d = G j'`
  have hkd : (G : ℤ) ∣ k - d := by
    have : (a : ℤ) * k - d = ((a : ℤ) - 1) * k + (k - d) := by ring
    rw [this] at hGX
    exact (dvd_add_right (ha1.mul_right k)).1 hGX
  obtain ⟨j, hj⟩ := hkd
  -- the bound on `j`
  set J : ℕ := (2 * A + Dmax) / G with hJ
  have hjb : j.natAbs ≤ J := by
    rw [hJ, Nat.le_div_iff_mul_le (by omega)]
    have h2 : |k - d| ≤ 2 * A + Dmax := by
      calc |k - d| ≤ |k| + |d| := abs_sub _ _
        _ ≤ 2 * A + Dmax := by linarith
    have h3 : |k - d| = (G : ℤ) * |j| := by
      rw [hj, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ G)]
    have h4 : (G : ℤ) * j.natAbs ≤ 2 * A + Dmax := by
      rw [Int.natCast_natAbs]; linarith
    have : G * j.natAbs ≤ 2 * A + Dmax := by exact_mod_cast h4
    linarith [Nat.mul_comm G j.natAbs]
  -- reduce modulo `b`
  have hbX' : (a : ZMod b) * (k : ZMod b) = (d : ZMod b) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).2 hbX
    push_cast at this
    exact sub_eq_zero.1 this
  have hkb : (k : ZMod b) = (d : ZMod b) + (G : ZMod b) * (j : ZMod b) := by
    have : k = d + G * j := by linarith
    rw [this]; push_cast; ring
  have hdb : (d : ZMod b) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨m, hm⟩ := h0
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hd0 hm
    have : (b : ℤ) ≤ |d| := by
      rw [hm, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm0)
    have h5 : (b : ℤ) ≤ Dmax := this.trans hd
    omega
  have hab : (a : ZMod b) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hbX'
    exact hdb hbX'.symm
  have hGb0 : (G : ZMod b) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hj1 : j ≤ J := by omega
  have hj2 : -(J : ℤ) ≤ j := by omega
  refine ⟨(j + J).toNat, by omega, ?_⟩
  have hcast : (((j + J).toNat : ℕ) : ZMod b) = (j : ZMod b) + (J : ZMod b) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [hcast]
  have e : (a : ZMod b) * ((d : ZMod b) + (G : ZMod b) * j) = d := by rw [← hkb]; exact hbX'
  field_simp
  linear_combination (-1 : ZMod b) * e


/-- The step `1 + L (z + i)` of the old label `i`. -/
def stepZ (L z i : ℕ) : ℕ := 1 + L * (z + i)

lemma stepZ_cast {b : ℕ} (L z₀ k i : ℕ) :
    ((stepZ L (z₀ + k) i : ℕ) : ZMod b) = (L : ZMod b) * (k : ZMod b) + (1 + (L : ZMod b) * (z₀ + i)) := by
  unfold stepZ; push_cast; ring

/-- At most one `k < N ≤ b` makes the step divisible by the prime `b ∤ L`. -/
lemma card_dvd_step_le {b L z₀ i N : ℕ} [hb : Fact b.Prime] (hbL : ¬ b ∣ L) (hNb : N ≤ b) :
    ((range N).filter fun k => b ∣ stepZ L (z₀ + k) i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k hk k' hk'
  simp only [mem_filter, mem_range] at hk hk'
  unfold stepZ at hk hk'
  have hz : ((1 + L * (z₀ + k + i) : ℕ) : ZMod b) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; convert hk.2 using 2
  have hz' : ((1 + L * (z₀ + k' + i) : ℕ) : ZMod b) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; convert hk'.2 using 2
  have hL0 : (L : ZMod b) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hkk : (L : ZMod b) * ((k : ZMod b) - k') = 0 := by
    push_cast at hz hz'; linear_combination hz - hz'
  have hkk' : ((k : ℤ) : ZMod b) = ((k' : ℤ) : ZMod b) := by
    have := (mul_eq_zero.1 hkk).resolve_left hL0
    push_cast; exact sub_eq_zero.1 this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hkk'
  obtain ⟨m, hm⟩ := hkk'
  have : (k : ℤ) = k' := by
    by_contra hne
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
    have h2 : (b : ℤ) ≤ |(k' : ℤ) - k| := by
      rw [hm, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm0)
    rcases abs_cases ((k' : ℤ) - k) with h | h <;> omega
  exact_mod_cast this


/-- At most `N / q + 1` values `k < N` make the step divisible by the prime `q ∤ L`. -/
lemma card_dvd_step_le_div {q L z₀ i N : ℕ} [hq : Fact q.Prime] (hqL : ¬ q ∣ L) :
    ((range N).filter fun k => q ∣ stepZ L (z₀ + k) i).card ≤ N / q + 1 := by
  have hq0 : 0 < q := hq.out.pos
  calc ((range N).filter fun k => q ∣ stepZ L (z₀ + k) i).card
      ≤ (range (N / q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun k => k / q) (fun k hk => ?_) (fun k hk k' hk' hkk => ?_)
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hk
          simp only [coe_range, Set.mem_Iio]
          have := Nat.div_le_div_right (c := q) hk.1.le
          omega
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hk hk'
          have hz : ((1 + L * (z₀ + k + i) : ℕ) : ZMod q) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact hk.2
          have hz' : ((1 + L * (z₀ + k' + i) : ℕ) : ZMod q) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact hk'.2
          have hL0 : (L : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
          have hkk2 : (L : ZMod q) * ((k : ZMod q) - k') = 0 := by
            push_cast at hz hz'; linear_combination hz - hz'
          have h3 : (k : ZMod q) = k' := sub_eq_zero.1 ((mul_eq_zero.1 hkk2).resolve_left hL0)
          have h4 := (ZMod.natCast_eq_natCast_iff' k k' q).1 h3
          have h5 := Nat.div_add_mod k q
          have h6 := Nat.div_add_mod k' q
          simp only at hkk
          rw [hkk] at h5
          omega
    _ = N / q + 1 := card_range _

/-- **Few `z` violate the separation condition.** For a fixed old step `1 + L (z₀ + k + i)`, a
prime `b`, `Q = G b` and a set `E` of differences, at most `|E| (N N' / b + 3 (2 + log b)² b^{3/4})`
values `k < N` violate `Separated (G b) a A E`, where `N' = 2 ⌊(2A + D)/G⌋ + 1` and `D` bounds `|d|`
for `d ∈ E`. This is the estimate of joins.md ("Choosing steps"), with the equidistribution of
`a⁻¹ mod Q` replaced by `card_inv_interval_le`. -/
lemma card_bad_sep {G b L A Dmax N z₀ i : ℕ} [hb : Fact b.Prime] (hG : 1 ≤ G) (hGL : G ∣ L)
    (hGb : G < b) (hDb : Dmax < b) (hbL : ¬ b ∣ L) (hNb : N ≤ b)
    (hN'b : 2 * ((2 * A + Dmax) / G) + 1 ≤ b) (E : Finset ℤ) (hE : ∀ d ∈ E, |d| ≤ Dmax) :
    ((((range N).filter fun k => ¬ Separated (G * b) (stepZ L (z₀ + k) i) A E).card : ℕ) : ℝ) ≤
      E.card * ((N : ℝ) * ((2 * ((2 * A + Dmax) / G) + 1 : ℕ) : ℝ) / b +
        3 * (2 + Real.log b) ^ 2 * b34 b) := by
  set N' : ℕ := 2 * ((2 * A + Dmax) / G) + 1 with hN'
  set J : ℕ := (2 * A + Dmax) / G with hJ
  have hα : (L : ZMod b) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hG0 : (G : ZMod b) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  set S : ℤ → Finset ℕ := fun d => (range N).filter fun k : ℕ => ∃ t < N',
    ((d : ZMod b) * (G : ZMod b)⁻¹) * ((L : ZMod b) * (k : ZMod b) + (1 + (L : ZMod b) * (z₀ + i)))⁻¹ =
      (((d : ZMod b) * (G : ZMod b)⁻¹ - (J : ZMod b)) + (t : ZMod b)) with hS
  have hsub : ((range N).filter fun k => ¬ Separated (G * b) (stepZ L (z₀ + k) i) A E) ⊆
      (E.filter (· ≠ 0)).biUnion S := by
    intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨hkN, hns⟩ := hk
    unfold Separated at hns
    push Not at hns
    obtain ⟨d, hdE, hd0, kk, hkk, hh⟩ := hns
    have hd0' : d ≠ 0 := by rintro rfl; simp at hd0
    refine mem_biUnion.2 ⟨d, mem_filter.2 ⟨hdE, hd0'⟩, ?_⟩
    have ha1 : (G : ℤ) ∣ ((stepZ L (z₀ + k) i : ℕ) : ℤ) - 1 := by
      have : ((stepZ L (z₀ + k) i : ℕ) : ℤ) - 1 = (L : ℤ) * (z₀ + k + i) := by
        unfold stepZ; push_cast; ring
      rw [this]
      exact (Int.natCast_dvd_natCast.2 hGL).mul_right _
    obtain ⟨t, ht, hteq⟩ := viol_imp (A := A) (Dmax := Dmax) hG hGb ha1 (hE d hdE) hd0' hDb hkk hh
    refine mem_filter.2 ⟨mem_range.2 hkN, t, ht, ?_⟩
    rw [← stepZ_cast L z₀ k i]
    exact hteq
  have hcard : ∀ d ∈ E.filter (· ≠ 0), ((S d).card : ℝ) ≤
      (N : ℝ) * (N' : ℝ) / b + 3 * (2 + Real.log b) ^ 2 * b34 b := by
    intro d hd
    obtain ⟨hdE, hd0⟩ := mem_filter.1 hd
    have hdb : (d : ZMod b) ≠ 0 := int_cast_ne_zero_of_lt hd0 (by
      have := hE d hdE
      have h2 : (Dmax : ℤ) < b := by exact_mod_cast hDb
      linarith)
    have hμ : (d : ZMod b) * (G : ZMod b)⁻¹ ≠ 0 := mul_ne_zero hdb (inv_ne_zero hG0)
    exact card_inv_interval_le (b := b) (L : ZMod b) (1 + (L : ZMod b) * (z₀ + i))
      ((d : ZMod b) * (G : ZMod b)⁻¹) ((d : ZMod b) * (G : ZMod b)⁻¹ - (J : ZMod b)) hα hμ N N'
      hNb hN'b
  calc ((((range N).filter fun k => ¬ Separated (G * b) (stepZ L (z₀ + k) i) A E).card : ℕ) : ℝ)
      ≤ (((E.filter (· ≠ 0)).biUnion S).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ((∑ d ∈ E.filter (· ≠ 0), (S d).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ d ∈ E.filter (· ≠ 0), ((S d).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ d ∈ E.filter (· ≠ 0), ((N : ℝ) * (N' : ℝ) / b + 3 * (2 + Real.log b) ^ 2 * b34 b) :=
        Finset.sum_le_sum hcard
    _ = ((E.filter (· ≠ 0)).card : ℝ) * ((N : ℝ) * (N' : ℝ) / b + 3 * (2 + Real.log b) ^ 2 * b34 b) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ E.card * ((N : ℝ) * (N' : ℝ) / b + 3 * (2 + Real.log b) ^ 2 * b34 b) := by
        have h1 := one_le_b34 (b := b)
        have : 0 ≤ (N : ℝ) * (N' : ℝ) / b + 3 * (2 + Real.log b) ^ 2 * b34 b := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) this


/-- **Steps at an insertion** (joins.md, "Choosing steps"). Let the old steps be
`a_i = 1 + L (z + i)`, `1 ≤ i ≤ n`, with `L` divisible by `G` and by every `k ≤ n`, and let
`b_j` (`j < m`) be primes, with the moduli `Q_j = G b_j` and the sets `E_j` of differences. If the
count `hcount` holds, there is `z = z₀ + k` such that all `a_i` lie in `[A, 2A]`, are pairwise
coprime, are invertible modulo every `Q_j` and satisfy `Separated Q_j a_i A E_j`. -/
theorem exists_steps_insertion {n m G L A Dmax N z₀ : ℕ} (b : ℕ → ℕ) (E : ℕ → Finset ℤ)
    (r : ℕ) (c : ℕ → ℕ) (hcp : ∀ l < r, (c l).Prime) (hcL : ∀ l < r, ¬ c l ∣ L)
    (hG : 1 ≤ G) (hGL : G ∣ L) (hL : ∀ k, 1 ≤ k → k ≤ n → k ∣ L)
    (hz₀ : A ≤ L * z₀) (hup : 1 + L * (z₀ + N + n) ≤ 2 * A)
    (hbp : ∀ j < m, (b j).Prime) (hGb : ∀ j < m, G < b j) (hDb : ∀ j < m, Dmax < b j)
    (hbL : ∀ j < m, ¬ b j ∣ L) (hNb : ∀ j < m, N ≤ b j)
    (hN'b : ∀ j < m, 2 * ((2 * A + Dmax) / G) + 1 ≤ b j)
    (hE : ∀ j < m, ∀ d ∈ E j, |d| ≤ Dmax)
    (hcount : ∑ j ∈ range m, (n : ℝ) * (1 + (E j).card *
      ((N : ℝ) * ((2 * ((2 * A + Dmax) / G) + 1 : ℕ) : ℝ) / b j +
        3 * (2 + Real.log (b j)) ^ 2 * b34 (b j))) +
      ∑ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1) < (N : ℝ)) :
    ∃ k < N, (∀ i, 1 ≤ i → i ≤ n → A ≤ stepZ L (z₀ + k) i ∧ stepZ L (z₀ + k) i ≤ 2 * A) ∧
      (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j →
        Nat.Coprime (stepZ L (z₀ + k) i) (stepZ L (z₀ + k) j)) ∧
      (∀ j < m, ∀ i, 1 ≤ i → i ≤ n →
        IsUnit ((stepZ L (z₀ + k) i : ℕ) : ZMod (G * b j)) ∧
          Separated (G * b j) (stepZ L (z₀ + k) i) A (E j)) ∧
      ∀ l < r, ∀ i, 1 ≤ i → i ≤ n → ¬ c l ∣ stepZ L (z₀ + k) i := by
  set bad : ℕ → ℕ → Finset ℕ := fun j i => (range N).filter fun k =>
    ¬ Separated (G * b j) (stepZ L (z₀ + k) i) A (E j) ∨ b j ∣ stepZ L (z₀ + k) i with hbad
  have hbound : ∀ j < m, ∀ i ∈ Icc 1 n, ((bad j i).card : ℝ) ≤
      1 + (E j).card * ((N : ℝ) * ((2 * ((2 * A + Dmax) / G) + 1 : ℕ) : ℝ) / b j +
        3 * (2 + Real.log (b j)) ^ 2 * b34 (b j)) := by
    intro j hj i _
    have := Fact.mk (hbp j hj)
    have h1 := card_bad_sep (i := i) (z₀ := z₀) (L := L) hG hGL (hGb j hj) (hDb j hj) (hbL j hj)
      (hNb j hj) (hN'b j hj) (E j) (hE j hj)
    have h2 := card_dvd_step_le (i := i) (z₀ := z₀) (hbL j hj) (hNb j hj)
    have h3 : (bad j i).card ≤
        ((range N).filter fun k => ¬ Separated (G * b j) (stepZ L (z₀ + k) i) A (E j)).card +
        ((range N).filter fun k => b j ∣ stepZ L (z₀ + k) i).card := by
      rw [hbad]; simp only
      rw [Finset.filter_or]
      exact card_union_le _ _
    have h4 : ((bad j i).card : ℝ) ≤
        ((((range N).filter fun k => ¬ Separated (G * b j) (stepZ L (z₀ + k) i) A (E j)).card : ℕ) : ℝ) +
        ((((range N).filter fun k => b j ∣ stepZ L (z₀ + k) i).card : ℕ) : ℝ) := by
      exact_mod_cast h3
    have h5 : ((((range N).filter fun k => b j ∣ stepZ L (z₀ + k) i).card : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast h2
    linarith
  set badc : ℕ → ℕ → Finset ℕ := fun l i => (range N).filter fun k => c l ∣ stepZ L (z₀ + k) i
    with hbadc
  have hU1 : ((((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2).card : ℕ) : ℝ) ≤
      ∑ j ∈ range m, (n : ℝ) * (1 + (E j).card *
        ((N : ℝ) * ((2 * ((2 * A + Dmax) / G) + 1 : ℕ) : ℝ) / b j +
          3 * (2 + Real.log (b j)) ^ 2 * b34 (b j))) := by
    calc ((((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2).card : ℕ) : ℝ)
        ≤ ((∑ p ∈ range m ×ˢ Icc 1 n, (bad p.1 p.2).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ range m ×ˢ Icc 1 n, ((bad p.1 p.2).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ range m ×ˢ Icc 1 n, (1 + (E p.1).card *
            ((N : ℝ) * ((2 * ((2 * A + Dmax) / G) + 1 : ℕ) : ℝ) / b p.1 +
              3 * (2 + Real.log (b p.1)) ^ 2 * b34 (b p.1))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_product.1 hp
          exact hbound p.1 (mem_range.1 hp1) p.2 hp2
      _ = ∑ j ∈ range m, (n : ℝ) * (1 + (E j).card *
            ((N : ℝ) * ((2 * ((2 * A + Dmax) / G) + 1 : ℕ) : ℝ) / b j +
              3 * (2 + Real.log (b j)) ^ 2 * b34 (b j))) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have hU2 : ((((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2).card : ℕ) : ℝ) ≤
      ∑ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1) := by
    calc ((((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2).card : ℕ) : ℝ)
        ≤ ((∑ p ∈ range r ×ˢ Icc 1 n, (badc p.1 p.2).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ range r ×ˢ Icc 1 n, ((badc p.1 p.2).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ range r ×ˢ Icc 1 n, (((N / c p.1 : ℕ) : ℝ) + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_product.1 hp
          have := Fact.mk (hcp p.1 (mem_range.1 hp1))
          have h := card_dvd_step_le_div (q := c p.1) (L := L) (z₀ := z₀) (i := p.2) (N := N)
            (hcL p.1 (mem_range.1 hp1))
          exact_mod_cast h
      _ = ∑ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have hU : ((((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2) ∪
      ((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2)).card : ℝ) < N := by
    have h1 := card_union_le ((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2)
      ((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2)
    have h2 : ((((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2) ∪
      ((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2)).card : ℝ) ≤
      ((((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2).card : ℕ) : ℝ) +
      ((((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsubU : ((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2) ∪
      ((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2) ⊆ range N := by
    intro k hk
    rcases mem_union.1 hk with hk | hk
    · obtain ⟨p, _, hkp⟩ := mem_biUnion.1 hk
      exact (mem_filter.1 hkp).1
    · obtain ⟨p, _, hkp⟩ := mem_biUnion.1 hk
      exact (mem_filter.1 hkp).1
  obtain ⟨k, hkN, hkU⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((range m ×ˢ Icc 1 n).biUnion fun p => bad p.1 p.2) ∪
      ((range r ×ˢ Icc 1 n).biUnion fun p => badc p.1 p.2)) (t := range N)
    (by rw [card_range]; exact_mod_cast hU)
  have hk : k < N := mem_range.1 hkN
  refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hin
    unfold stepZ
    constructor
    · have : A ≤ L * (z₀ + k + i) := by
        calc A ≤ L * z₀ := hz₀
          _ ≤ L * (z₀ + k + i) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have : L * (z₀ + k + i) ≤ L * (z₀ + N + n) := Nat.mul_le_mul_left _ (by omega)
      omega
  · intro i j hi hin hj hjn hij
    exact steps_coprime (z := z₀ + k) hL hi hin hj hjn hij
  · intro j hj i hi hin
    have := Fact.mk (hbp j hj)
    have hni : (j, i) ∉ (∅ : Finset (ℕ × ℕ)) := by simp
    have hnb : k ∉ bad j i := fun hkb => hkU (mem_union_left _ (mem_biUnion.2 ⟨(j, i),
      mem_product.2 ⟨mem_range.2 hj, mem_Icc.2 ⟨hi, hin⟩⟩, hkb⟩))
    have hnb' : ¬ (¬ Separated (G * b j) (stepZ L (z₀ + k) i) A (E j) ∨
        b j ∣ stepZ L (z₀ + k) i) := fun h => hnb (mem_filter.2 ⟨hkN, h⟩)
    push Not at hnb'
    refine ⟨?_, hnb'.1⟩
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.mul_right ?_ ?_
    · obtain ⟨L', hL'⟩ := hGL
      have : stepZ L (z₀ + k) i = 1 + (L' * (z₀ + k + i)) * G := by
        unfold stepZ; rw [hL']; ring
      rw [this]
      exact (Nat.coprime_add_mul_right_left 1 G _).2 (Nat.coprime_one_left G)
    · exact ((Nat.Prime.coprime_iff_not_dvd (hbp j hj)).2 hnb'.2).symm
  · intro l hl i hi hin hdvd
    exact hkU (mem_union_right _ (mem_biUnion.2 ⟨(l, i), mem_product.2
      ⟨mem_range.2 hl, mem_Icc.2 ⟨hi, hin⟩⟩, mem_filter.2 ⟨hkN, hdvd⟩⟩))



/-- The error term of `card_inv_interval_le` is a small multiple of `b` for large `b`. -/
lemma err_small (ε : ℝ) (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → 3 * (2 + Real.log b) ^ 2 * b34 b ≤ ε * b := by
  refine ⟨max 1 ⌈(972 / ε) ^ 8⌉₊, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hbc : (972 / ε) ^ 8 ≤ (b : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hb)
  set x : ℝ := (b : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hb1
  have hx0 : 0 ≤ x := by linarith
  set t : ℝ := x ^ ((1 : ℝ) / 16) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hx1 (by norm_num)
  have hlog : Real.log x ≤ 16 * t := by
    have := Real.log_le_rpow_div hx0 (show (0 : ℝ) < 1 / 16 by norm_num)
    rw [ht]; rw [div_div_eq_mul_div] at this; linarith [this]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h1 : 2 + Real.log x ≤ 18 * t := by linarith
  have h2 : (2 + Real.log x) ^ 2 ≤ 324 * t ^ 2 := by
    have : (2 + Real.log x) ^ 2 ≤ (18 * t) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  have ht2 : t ^ 2 = x ^ ((1 : ℝ) / 8) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hb34 : b34 b = x ^ ((3 : ℝ) / 4) := rfl
  have hprod : x ^ ((1 : ℝ) / 8) * x ^ ((3 : ℝ) / 4) = x ^ ((7 : ℝ) / 8) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hxx : x = x ^ ((1 : ℝ) / 8) * x ^ ((7 : ℝ) / 8) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hs : 972 / ε ≤ x ^ ((1 : ℝ) / 8) := by
    have h8 : (972 / ε) = ((972 / ε) ^ 8) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h8]
    exact Real.rpow_le_rpow (by positivity) hbc (by norm_num)
  have hpos : 0 ≤ x ^ ((7 : ℝ) / 8) := Real.rpow_nonneg hx0 _
  calc 3 * (2 + Real.log x) ^ 2 * b34 b ≤ 3 * (324 * t ^ 2) * x ^ ((3 : ℝ) / 4) := by
        rw [hb34]; gcongr
    _ = 972 * x ^ ((7 : ℝ) / 8) := by rw [ht2, ← hprod]; ring
    _ ≤ ε * (x ^ ((1 : ℝ) / 8) * x ^ ((7 : ℝ) / 8)) := by
        have : 972 ≤ ε * x ^ ((1 : ℝ) / 8) := by
          have := mul_le_mul_of_nonneg_left hs hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at this; exact this
        nlinarith
    _ = ε * x := by rw [← hxx]



/-- One term of the union bound, in real numbers. -/
lemma term_bound {a f k N N' b c err ε n : ℝ} (hf : 1 ≤ f) (hk : 1 ≤ k) (haf : f ^ 2 ≤ a)
    (hN : 0 ≤ N) (hN' : N' ≤ 4 * a / f ^ 2 + 3) (hN'0 : 0 ≤ N') (hb1 : a * k / (2 * f) ≤ b)
    (hb2 : b ≤ 4 * a * k / f) (hc : c ≤ 8 * f) (herr0 : 0 ≤ err)
    (herr : err ≤ ε * b) (hε : 0 ≤ ε) (hn : 0 ≤ n) :
    n * (1 + c * (N * N' / b + err)) ≤ n * (1 + 112 * N / k + 32 * ε * a * k) := by
  have hf0 : 0 < f := by linarith
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by nlinarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  have h1 : N * N' / b ≤ 14 * N / (f * k) := by
    rw [div_le_div_iff₀ hb0 (by positivity)]
    have hNN : N * N' ≤ N * (4 * a / f ^ 2 + 3) := mul_le_mul_of_nonneg_left hN' hN
    have : N * (4 * a / f ^ 2 + 3) * (f * k) ≤ 14 * N * b := by
      have h2 : N * (4 * a / f ^ 2 + 3) * (f * k) = N * (4 * a * k / f + 3 * f * k) := by
        field_simp
      rw [h2]
      have h3 : 4 * a * k / f + 3 * f * k ≤ 14 * (a * k / (2 * f)) := by
        have : a * k / (2 * f) = a * k / f / 2 := by field_simp
        have h4 : f * k ≤ a * k / f := by
          rw [le_div_iff₀ hf0]; nlinarith
        have h5 : 4 * a * k / f = 4 * (a * k / f) := by ring
        rw [this, h5]; linarith
      calc N * (4 * a * k / f + 3 * f * k) ≤ N * (14 * (a * k / (2 * f))) :=
            mul_le_mul_of_nonneg_left h3 hN
        _ ≤ N * (14 * b) := mul_le_mul_of_nonneg_left (by linarith) hN
        _ = 14 * N * b := by ring
    calc N * N' * (f * k) ≤ N * (4 * a / f ^ 2 + 3) * (f * k) :=
          mul_le_mul_of_nonneg_right hNN (by positivity)
      _ ≤ 14 * N * b := this
  have h2 : c * (N * N' / b) ≤ 112 * N / k := by
    calc c * (N * N' / b) ≤ (8 * f) * (14 * N / (f * k)) := by
          apply mul_le_mul hc h1 (by positivity) (by positivity)
      _ = 112 * N / k := by field_simp; ring
  have h3 : c * err ≤ 32 * ε * a * k := by
    calc c * err ≤ (8 * f) * (ε * b) := mul_le_mul hc herr herr0 (by positivity)
      _ ≤ (8 * f) * (ε * (4 * a * k / f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hε) (by positivity)
      _ = 32 * ε * a * k := by field_simp; ring
  apply mul_le_mul_of_nonneg_left _ hn
  nlinarith



set_option maxHeartbeats 1600000 in
/-- **Steps at an insertion, for all large `A`** (joins.md, "Choosing steps"). Let `F ≥ 1`, `G = F²`,
`L = F² n!`, `K ≥ 448 n m`, and let `b_j` (`j < m`) be primes with `A K / F < b_j ≤ 4 A K / F`
(written without division), with sets `E_j` of at most `8 F` integers of absolute value at most
`F²` (for `E_j = D - D`, `D = S - S` with `S` a line over `𝔽_p` packed into `[0, F²/2)`, `F = 2p`,
by `card_line_diff_diff`). Then for every large `A` there is a `z` such that the steps
`1 + L (z + i)`, `1 ≤ i ≤ n`, lie in `[A, 2A]`, are pairwise coprime, are invertible modulo
`F² b_j` and satisfy the separation condition for `E_j`. -/
theorem exists_insertion_steps_avoid (F n m K : ℕ) (hF : 1 ≤ F) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hK : 448 * n * m ≤ K) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ (b : ℕ → ℕ) (E : ℕ → Finset ℤ),
      (∀ j < m, (b j).Prime ∧ A * K < F * b j ∧ F * b j ≤ 4 * A * K) →
      (∀ j < m, (E j).card ≤ 8 * F ∧ ∀ d ∈ E j, |d| ≤ ((F ^ 2 : ℕ) : ℤ)) →
      ∀ (r : ℕ) (c : ℕ → ℕ), r ≤ m →
      (∀ l < r, (c l).Prime ∧ F ^ 2 * n.factorial < c l ∧ 32 * n * m ≤ c l) →
      ∃ z : ℕ,
        (∀ i, 1 ≤ i → i ≤ n → A ≤ stepZ (F ^ 2 * n.factorial) z i ∧
          stepZ (F ^ 2 * n.factorial) z i ≤ 2 * A) ∧
        (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j →
          Nat.Coprime (stepZ (F ^ 2 * n.factorial) z i) (stepZ (F ^ 2 * n.factorial) z j)) ∧
        (∀ j < m, ∀ i, 1 ≤ i → i ≤ n →
          IsUnit ((stepZ (F ^ 2 * n.factorial) z i : ℕ) : ZMod (F ^ 2 * b j)) ∧
            Separated (F ^ 2 * b j) (stepZ (F ^ 2 * n.factorial) z i) A (E j)) ∧
        ∀ l < r, ∀ i, 1 ≤ i → i ≤ n → ¬ c l ∣ stepZ (F ^ 2 * n.factorial) z i := by
  set L : ℕ := F ^ 2 * n.factorial with hLdef
  have hfact : 1 ≤ n.factorial := Nat.factorial_pos n
  have hF2 : 1 ≤ F ^ 2 := Nat.one_le_pow _ _ hF
  have hL0 : 0 < L := Nat.mul_pos (by omega) hfact
  have hFL : F ^ 2 ≤ L := Nat.le_mul_of_pos_right _ hfact
  have hFF : F ≤ F ^ 2 := by nlinarith
  have hKpos : 448 ≤ K := by nlinarith [Nat.mul_le_mul hn hm]
  have hK1 : 0 < K := by omega
  set ε : ℝ := 1 / (512 * n * m * L * K) with hεdef
  have hε : 0 < ε := by
    have : (0 : ℝ) < 512 * n * m * L * K := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h3 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
      have h4 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      positivity
    positivity
  obtain ⟨b₀, hb₀⟩ := err_small ε hε
  set c0 : ℕ := b₀ + 4 * (n * m) + 4 * n + 8 with hc0
  have hc0pos : 1 ≤ c0 := by omega
  refine ⟨8 * L * F * c0, fun A hA b E hb hE r c hrm hc => ?_⟩
  set q : ℕ := A / L with hq
  have hLq : L * q ≤ A := Nat.mul_div_le A L
  have hAq : A < L * (q + 1) := Nat.lt_mul_div_succ A hL0
  have h8Fc : 1 ≤ 8 * F * c0 := by
    have : 0 < 8 * F * c0 := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
    omega
  have hLA : L ≤ A := by
    calc L ≤ L * (8 * F * c0) := Nat.le_mul_of_pos_right _ (by omega)
      _ = 8 * L * F * c0 := by ring
      _ ≤ A := hA
  have hq8 : 8 * F * c0 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hL0]
    calc 8 * F * c0 * L = 8 * L * F * c0 := by ring
      _ ≤ A := hA
  have hq8' : 8 * c0 ≤ q := by
    have : 8 * c0 ≤ 8 * F * c0 := by
      calc 8 * c0 = 8 * 1 * c0 := by ring
        _ ≤ 8 * F * c0 := by gcongr
    omega
  set N : ℕ := q - (n + 2) with hNdef
  have hNq : N + (n + 2) = q := by omega
  have hN2 : q ≤ 2 * N := by omega
  have hnm : n * m ≤ n * m := le_rfl
  have hN16 : 16 * (n * m) ≤ N := by omega
  have hN32 : 32 * (n * m) ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hAN : A ≤ 4 * L * N := by
    have h1 : L * q ≤ L * (2 * N) := Nat.mul_le_mul_left L hN2
    have h2 : L * (q + 1) ≤ L * (2 * q) := Nat.mul_le_mul_left L (by omega)
    have h3 : L * (2 * q) ≤ L * (4 * N) := Nat.mul_le_mul_left L (by omega)
    calc A ≤ L * (q + 1) := hAq.le
      _ ≤ L * (2 * q) := h2
      _ ≤ L * (4 * N) := h3
      _ = 4 * L * N := by ring
  have hAF2 : F ^ 2 ≤ A := le_trans hFL hLA
  -- facts on the primes
  have hbd : ∀ j < m, (b j).Prime ∧ A < F * b j ∧ F * b j ≤ 4 * A * K ∧ L < b j ∧ b₀ < b j ∧
      N ≤ b j ∧ 2 * ((2 * A + F ^ 2) / F ^ 2) + 1 ≤ b j := by
    intro j hj
    obtain ⟨hp, h1, h2⟩ := hb j hj
    have hA1 : A < F * b j := lt_of_le_of_lt (Nat.le_mul_of_pos_right A hK1) h1
    have hFA : F * L ≤ A := by
      calc F * L ≤ L * (8 * F * c0) := by
            calc F * L = L * (F * 1) := by ring
              _ ≤ L * (8 * F * c0) := Nat.mul_le_mul_left L (by
                  calc F * 1 = 1 * F * 1 := by ring
                    _ ≤ 8 * F * c0 := by gcongr; omega)
        _ = 8 * L * F * c0 := by ring
        _ ≤ A := hA
    refine ⟨hp, hA1, h2, ?_, ?_, ?_, ?_⟩
    · have : F * L < F * b j := lt_of_le_of_lt hFA hA1
      exact Nat.lt_of_mul_lt_mul_left this
    · have hb0 : F * b₀ ≤ A := by
        calc F * b₀ ≤ F * c0 := Nat.mul_le_mul_left F (by omega)
          _ ≤ 8 * L * F * c0 := by
            calc F * c0 = 1 * F * c0 := by ring
              _ ≤ 8 * L * F * c0 := by gcongr; omega
          _ ≤ A := hA
      have : F * b₀ < F * b j := lt_of_le_of_lt hb0 hA1
      exact Nat.lt_of_mul_lt_mul_left this
    · have hFq : F * q ≤ A := by
        calc F * q ≤ L * q := Nat.mul_le_mul_right q (le_trans hFF hFL)
          _ ≤ A := hLq
      have : F * q < F * b j := lt_of_le_of_lt hFq hA1
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    · have ht : F ^ 2 * ((2 * A + F ^ 2) / F ^ 2) ≤ 2 * A + F ^ 2 := Nat.mul_div_le _ _
      set t := (2 * A + F ^ 2) / F ^ 2 with htdef
      have hFt : F * t ≤ F ^ 2 * t := Nat.mul_le_mul_right t hFF
      have h7 : F * (2 * t + 1) ≤ 7 * A := by
        have : F * (2 * t + 1) = 2 * (F * t) + F := by ring
        have hFA' : F ≤ A := le_trans hFF hAF2
        omega
      have h8 : 7 * A ≤ A * K := by
        have : 7 * A ≤ 448 * A := by omega
        calc 7 * A ≤ 448 * A := this
          _ ≤ K * A := Nat.mul_le_mul_right A hKpos
          _ = A * K := by ring
      have : F * (2 * t + 1) < F * b j := by omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
  have hmain := exists_steps_insertion (n := n) (m := m) (G := F ^ 2) (L := L) (A := A)
    (Dmax := F ^ 2) (N := N) (z₀ := q + 1) b E r c (fun l hl => (hc l hl).1) (fun l hl => Nat.not_dvd_of_pos_of_lt hL0 (hc l hl).2.1) hF2 ⟨n.factorial, hLdef⟩
    (fun k _ hk => Dvd.dvd.mul_left (Nat.dvd_factorial (by omega) hk) _)
    hAq.le (by
      have e : (q + 1 + N + n) + 1 = 2 * q := by omega
      have e' : L * (q + 1 + N + n) + L = 2 * (L * q) := by
        rw [show L * (q + 1 + N + n) + L = L * ((q + 1 + N + n) + 1) by ring, e]; ring
      omega)
    (fun j hj => (hbd j hj).1) (fun j hj => by have := (hbd j hj).2.2.2.1; omega)
    (fun j hj => by have := (hbd j hj).2.2.2.1; omega)
    (fun j hj => Nat.not_dvd_of_pos_of_lt hL0 (hbd j hj).2.2.2.1)
    (fun j hj => (hbd j hj).2.2.2.2.2.1)
    (fun j hj => (hbd j hj).2.2.2.2.2.2) (fun j hj d hd => (hE j hj).2 d hd) ?_
  · obtain ⟨k, _, h1, h2, h3, h4⟩ := hmain
    exact ⟨q + 1 + k, h1, h2, h3, h4⟩
  · -- the count of bad `z`
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hFR : (1 : ℝ) ≤ F := by exact_mod_cast hF
    have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
    have hKnm : (448 : ℝ) * (n * m) ≤ K := by
      have : 448 * (n * m) ≤ K := by nlinarith
      exact_mod_cast this
    have hNR : (16 : ℝ) * (n * m) ≤ N := by exact_mod_cast hN16
    have hNpR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hANR : (A : ℝ) ≤ 4 * L * N := by exact_mod_cast hAN
    have hAF2R : (F : ℝ) ^ 2 ≤ A := by exact_mod_cast hAF2
    have hterm : ∀ j ∈ range m, (n : ℝ) * (1 + ((E j).card : ℝ) *
        ((N : ℝ) * ((2 * ((2 * A + F ^ 2) / F ^ 2) + 1 : ℕ) : ℝ) / b j +
          3 * (2 + Real.log (b j)) ^ 2 * b34 (b j))) ≤
        n * (1 + 112 * N / K + 32 * ε * A * K) := by
      intro j hj
      have hj' := mem_range.1 hj
      obtain ⟨hp, hA1, h2, hbL, hb0, hNb, hN'b⟩ := hbd j hj'
      have hA1R : (A : ℝ) * K < F * b j := by exact_mod_cast (hb j hj').2.1
      have h2R : (F : ℝ) * b j ≤ 4 * A * K := by exact_mod_cast h2
      have hbpos : (0 : ℝ) < b j := by
        have : 0 < b j := lt_of_le_of_lt (Nat.zero_le _) hbL
        exact_mod_cast this
      refine term_bound (a := A) (f := F) (k := K) (N := N)
        (N' := ((2 * ((2 * A + F ^ 2) / F ^ 2) + 1 : ℕ) : ℝ)) (b := b j)
        (c := ((E j).card : ℝ)) (err := 3 * (2 + Real.log (b j)) ^ 2 * b34 (b j)) (ε := ε)
        (n := n) hFR hKR hAF2R hNpR.le ?_ (by positivity) ?_ ?_ ?_ ?_ ?_ hε.le (by positivity)
      · -- the length of the interval
        have ht : (((2 * A + F ^ 2) / F ^ 2 : ℕ) : ℝ) ≤ (2 * A + F ^ 2 : ℝ) / F ^ 2 := by
          have := Nat.cast_div_le (α := ℝ) (m := 2 * A + F ^ 2) (n := F ^ 2)
          simpa using this
        push_cast
        have hF0 : (0 : ℝ) < (F : ℝ) ^ 2 := by positivity
        have : (2 * (2 * A + (F : ℝ) ^ 2) / F ^ 2 + 1) = 4 * A / F ^ 2 + 3 := by
          field_simp; ring
        have h3 : 2 * (((2 * A + F ^ 2) / F ^ 2 : ℕ) : ℝ) ≤ 2 * ((2 * A + F ^ 2 : ℝ) / F ^ 2) := by
          linarith
        have h4 : 2 * ((2 * A + (F : ℝ) ^ 2) / F ^ 2) = 2 * (2 * A + (F : ℝ) ^ 2) / F ^ 2 := by ring
        linarith
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
      · rw [le_div_iff₀ (by positivity)]
        linarith
      · exact_mod_cast (hE j hj').1
      · have : Fact (b j).Prime := ⟨hp⟩
        have := one_le_b34 (b := b j)
        positivity
      · exact hb₀ (b j) hb0.le
    have hextra : ∑ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1) ≤ N / 16 := by
      have hterm2 : ∀ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1) ≤
          N / (32 * m) + n := by
        intro l hl
        have hl' := mem_range.1 hl
        have hcl := (hc l hl').2.2
        have hcR : (32 : ℝ) * n * m ≤ c l := by exact_mod_cast hcl
        have hcpos : (0 : ℝ) < c l := by
          have : (0 : ℝ) < 32 * n * m := by positivity
          linarith
        have h1 : (((N / c l : ℕ) : ℝ)) ≤ (N : ℝ) / c l := Nat.cast_div_le
        have h2 : (N : ℝ) / c l ≤ N / (32 * n * m) := by
          apply div_le_div_of_nonneg_left hNpR.le (by positivity) hcR
        have h3 : (n : ℝ) * (N / (32 * n * m)) = N / (32 * m) := by
          field_simp
        calc (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1) ≤ n * (N / (32 * n * m) + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
          _ = N / (32 * m) + n := by rw [mul_add, h3]; ring
      calc ∑ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1)
          ≤ ∑ l ∈ range r, ((N : ℝ) / (32 * m) + n) := Finset.sum_le_sum hterm2
        _ = r * ((N : ℝ) / (32 * m) + n) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ N / 16 := by
          have hrR : (r : ℝ) ≤ m := by exact_mod_cast hrm
          have hN32R : (32 : ℝ) * (n * m) ≤ N := by exact_mod_cast hN32
          calc (r : ℝ) * ((N : ℝ) / (32 * m) + n) ≤ m * ((N : ℝ) / (32 * m) + n) :=
                mul_le_mul_of_nonneg_right hrR (by positivity)
            _ = N / 32 + m * n := by field_simp
            _ ≤ N / 16 := by nlinarith
    calc ∑ j ∈ range m, (n : ℝ) * (1 + ((E j).card : ℝ) *
          ((N : ℝ) * ((2 * ((2 * A + F ^ 2) / F ^ 2) + 1 : ℕ) : ℝ) / b j +
            3 * (2 + Real.log (b j)) ^ 2 * b34 (b j))) +
          ∑ l ∈ range r, (n : ℝ) * (((N / c l : ℕ) : ℝ) + 1)
        ≤ ∑ j ∈ range m, (n : ℝ) * (1 + 112 * N / K + 32 * ε * A * K) + N / 16 :=
          add_le_add (Finset.sum_le_sum hterm) hextra
      _ = m * (n * (1 + 112 * N / K + 32 * ε * A * K)) + N / 16 := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
      _ < N := by
        have e1 : (m : ℝ) * n ≤ N / 16 := by linarith
        have e2 : (m : ℝ) * n * (112 * N / K) ≤ N / 4 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        have e3 : (m : ℝ) * n * (32 * ε * A * K) ≤ N / 4 := by
          have : (m : ℝ) * n * (32 * ε * A * K) = A / (16 * L) := by
            rw [hεdef]; field_simp; ring
          rw [this, div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith

/-- **Steps at an insertion, for all large `A`** (joins.md, "Choosing steps"); see
`exists_insertion_steps_avoid`, which also avoids a given family of primes. -/
theorem exists_insertion_steps (F n m K : ℕ) (hF : 1 ≤ F) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hK : 448 * n * m ≤ K) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ (b : ℕ → ℕ) (E : ℕ → Finset ℤ),
      (∀ j < m, (b j).Prime ∧ A * K < F * b j ∧ F * b j ≤ 4 * A * K) →
      (∀ j < m, (E j).card ≤ 8 * F ∧ ∀ d ∈ E j, |d| ≤ ((F ^ 2 : ℕ) : ℤ)) →
      ∃ z : ℕ,
        (∀ i, 1 ≤ i → i ≤ n → A ≤ stepZ (F ^ 2 * n.factorial) z i ∧
          stepZ (F ^ 2 * n.factorial) z i ≤ 2 * A) ∧
        (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j →
          Nat.Coprime (stepZ (F ^ 2 * n.factorial) z i) (stepZ (F ^ 2 * n.factorial) z j)) ∧
        ∀ j < m, ∀ i, 1 ≤ i → i ≤ n →
          IsUnit ((stepZ (F ^ 2 * n.factorial) z i : ℕ) : ZMod (F ^ 2 * b j)) ∧
            Separated (F ^ 2 * b j) (stepZ (F ^ 2 * n.factorial) z i) A (E j) := by
  obtain ⟨A₀, hA₀⟩ := exists_insertion_steps_avoid F n m K hF hn hm hK
  refine ⟨A₀, fun A hA b E hb hE => ?_⟩
  obtain ⟨z, h1, h2, h3, -⟩ := hA₀ A hA b E hb hE 0 (fun _ => 0) (Nat.zero_le _)
    (fun l hl => absurd hl (Nat.not_lt_zero _))
  exact ⟨z, h1, h2, h3⟩

end CillerueloQuasiSidon

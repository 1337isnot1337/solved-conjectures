import Conjectures.BbkNonnegativeNumerators.Residues

/-!
# Lemma 2 and Proposition 3

Rounding the Fourier parts turns integer functions of period `d ∈ Δ` with the right sum into such
functions whose oscillation is at most `2 Φ_d + τ_d` for `d ≥ 5`.  With the splitting criterion this
gives Proposition 3.
-/

namespace BbkNonnegativeNumerators

open Finset Polynomial

variable {a b : ℕ}

/-- The real part of `part`. -/
noncomputable def rpart (d : ℕ) (r : ℤ[X]) (e : ℕ) (m : ℤ) : ℝ := (part d r e m).re

theorem rpart_add {d e : ℕ} (r : ℤ[X]) (he : e ≠ 0) (m : ℤ) :
    rpart d r e (m + e) = rpart d r e m := by
  rw [rpart, rpart, part, part]
  congr 1
  refine sum_congr rfl fun ζ hζ => ?_
  have h := isPrimitiveRoot_of_mem_primitiveRoots hζ
  rw [neg_add, zpow_add₀ (h.ne_zero he), zpow_neg ζ (e : ℤ), zpow_natCast, h.pow_eq_one, inv_one,
    mul_one]

theorem rpart_add_of_dvd {d e f : ℕ} (r : ℤ[X]) (he : e ≠ 0) (hf : e ∣ f) (m : ℤ) :
    rpart d r e (m + f) = rpart d r e m := by
  obtain ⟨k, rfl⟩ := hf
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((e * (k + 1) : ℕ) : ℤ) = (e * k : ℕ) + e by push_cast; ring, ← add_assoc,
      rpart_add r he, ih]

theorem rpart_one {d : ℕ} (r : ℤ[X]) (m m' : ℤ) : rpart d r 1 m = rpart d r 1 m' := by
  simp [rpart, part, IsPrimitiveRoot.primitiveRoots_one]

theorem per_eq_sum_rpart {d : ℕ} (hd : d ≠ 0) {r : ℤ[X]} (hr : r.degree < d) (m : ℤ) :
    (per d r m : ℝ) = ∑ e ∈ d.divisors, rpart d r e m := by
  have := congrArg Complex.re (per_eq_sum_part hd hr m)
  rw [Complex.re_sum, Complex.intCast_re] at this
  exact this

/-- The function `φ_e`, as a sum of Fourier parts. -/
theorem abs_sum_rpart_le (ha : 1 ≤ a) {v : ℤ[X]} {r : ℕ → ℤ[X]}
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d)
    {e : ℕ} (he : e ∈ Delta a) (m : ℤ) :
    |∑ d ∈ (Delta a).filter (fun d => e ∣ d), rpart d (r d) e m| ≤ Phi a b e := by
  have h3 := (mem_Delta.1 he).2.1
  have h1 : ∑ d ∈ (Delta a).filter (fun d => e ∣ d), rpart d (r d) e m =
      (∑ ζ ∈ primitiveRoots e ℂ, residue a b ζ * ζ ^ (-m)).re := by
    simp only [rpart, ← Complex.re_sum, part]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun ζ hζ => ?_
    have hp := isPrimitiveRoot_of_mem_primitiveRoots hζ
    rw [← sum_mul, residue_eq_sum ha h (hp.ne_zero (by omega)) (hp.eq_orderOf ▸ he),
      ← hp.eq_orderOf]
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
  refine sum_congr rfl fun ζ hζ => ?_
  have hp := isPrimitiveRoot_of_mem_primitiveRoots hζ
  have h2 : ‖ζ‖ = 1 := hp.norm'_eq_one (by omega)
  rw [norm_mul, norm_zpow, h2, one_zpow, mul_one]

/-- The orders `e` whose rounded parts are removed from the function with index `d`: the proper
divisors of `d`, except for `(d, e) = (3, 1)`. -/
def moved (d : ℕ) : Finset ℕ := if d = 3 then ∅ else d.properDivisors

/-- The proper multiples of `d` in `Δ`. -/
def above (a d : ℕ) : Finset ℕ := (Delta a).filter fun d' => d ∣ d' ∧ d' ≠ d

/-- The proper divisors of `d` in `Δ`. -/
def below (a d : ℕ) : Finset ℕ := (Delta a).filter fun e => e ∣ d ∧ e ≠ d

theorem properDivisors_eq {d : ℕ} (hd : d ∈ Delta a) :
    d.properDivisors = insert 1 (below a d) := by
  obtain ⟨ho, h3, hle⟩ := mem_Delta.1 hd
  ext e
  simp only [Nat.mem_properDivisors, below, mem_insert, mem_filter, mem_Delta]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := ho.of_dvd_nat h1
    by_cases ht : t = 0
    · left; omega
    · right; exact ⟨⟨⟨t, rfl⟩, by omega, by omega⟩, h1, by omega⟩
  · rintro (rfl | ⟨_, h1, h2⟩)
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨h1, lt_of_le_of_ne (Nat.le_of_dvd (by omega) h1) h2⟩

theorem one_notMem_below (d : ℕ) : 1 ∉ below a d := by
  simp [below, mem_Delta]

theorem card_below_add_card_above (a d : ℕ) :
    (below a d).card + (above a d).card = tauAt a d := by
  rw [tauAt, ← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [below, above, mem_union, mem_filter]
    tauto
  · rw [disjoint_left]
    intro e h1 h2
    simp only [below, above, mem_filter] at h1 h2
    exact h1.2.2 (Nat.dvd_antisymm h1.2.1 h2.2.1)

/-- The rounded functions of Step 2 in the proof of Lemma 2. -/
noncomputable def rounded (a : ℕ) (r : ℕ → ℤ[X]) (d : ℕ) (m : ℤ) : ℤ :=
  per d (r d) m - ∑ e ∈ moved d, ⌊rpart d (r d) e m⌋ + ∑ d' ∈ above a d, ⌊rpart d' (r d') d m⌋ +
    if d = 3 then ∑ d' ∈ (Delta a).erase 3, ⌊rpart d' (r d') 1 m⌋ else 0

theorem rounded_add {r : ℕ → ℤ[X]} {d : ℕ} (hd : d ∈ Delta a) (m : ℤ) :
    rounded a r d (m + d) = rounded a r d m := by
  have h3 := (mem_Delta.1 hd).2.1
  rw [rounded, rounded, per_add]
  congr 2
  · congr 1
    refine sum_congr rfl fun e he => ?_
    have he' : e ∈ d.properDivisors := by
      rw [moved] at he
      split_ifs at he
      · simp at he
      · exact he
    have h1 := (Nat.mem_properDivisors.1 he').1
    rw [rpart_add_of_dvd _ (fun h0 => by subst h0; simp at h1; omega) h1]
  · exact sum_congr rfl fun d' _ => by rw [rpart_add _ (by omega)]
  · exact sum_congr rfl fun d' _ => by rw [rpart_one _ (m + d) m]

theorem sum_rounded (ha : 1 ≤ a) (r : ℕ → ℤ[X]) (m : ℤ) :
    ∑ d ∈ Delta a, rounded a r d m = ∑ d ∈ Delta a, per d (r d) m := by
  have h3 : 3 ∈ Delta a := mem_Delta.2 ⟨by decide, le_rfl, by omega⟩
  simp only [rounded, sum_add_distrib, sum_sub_distrib, sum_ite_eq', h3, ite_true]
  have h1 : ∑ d ∈ Delta a, ∑ e ∈ moved d, ⌊rpart d (r d) e m⌋ =
      ∑ d ∈ (Delta a).erase 3, ⌊rpart d (r d) 1 m⌋ +
        ∑ d ∈ Delta a, ∑ e ∈ below a d, ⌊rpart d (r d) e m⌋ := by
    rw [← add_sum_erase _ _ h3, ← add_sum_erase (Delta a) (fun d => ∑ e ∈ below a d, _) h3]
    have e1 : moved 3 = ∅ := rfl
    have e2 : below a 3 = ∅ := by
      ext e
      simp only [below, mem_filter, mem_Delta, notMem_empty, iff_false]
      rintro ⟨⟨_, h1, _⟩, h2, h4⟩
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    rw [e1, e2, sum_empty, zero_add, zero_add, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [moved, ite_eq_right (ne_of_mem_erase hd), properDivisors_eq (mem_of_mem_erase hd),
      sum_insert (one_notMem_below d)]
  have h2 : ∑ d ∈ Delta a, ∑ e ∈ below a d, ⌊rpart d (r d) e m⌋ =
      ∑ d ∈ Delta a, ∑ d' ∈ above a d, ⌊rpart d' (r d') d m⌋ := by
    simp only [below, above, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
    simp only [ne_comm]
  rw [h1, h2]
  ring

theorem abs_sum_sub_le {s : Finset ℕ} (f g : ℕ → ℝ) (hf : ∀ i ∈ s, |f i - g i| ≤ 1) :
    |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ s.card := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  simp

theorem abs_fract_sub_le (x z : ℝ) : |Int.fract x - Int.fract z| ≤ 1 := by
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  have h3 := Int.fract_nonneg z
  have h4 := Int.fract_lt_one z
  rw [abs_le]
  constructor <;> linarith

theorem rounded_sub_le (ha : 1 ≤ a) {v : ℤ[X]} {r : ℕ → ℤ[X]}
    (hr : ∀ d ∈ Delta a, (r d).degree < d)
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d)
    {d : ℕ} (hd : d ∈ (Delta a).erase 3) (m m' : ℤ) :
    ((rounded a r d m - rounded a r d m' : ℤ) : ℝ) ≤ 2 * Phi a b d + tauAt a d := by
  obtain ⟨hd3, hd⟩ := mem_erase.1 hd
  have hd0 : d ≠ 0 := by have := (mem_Delta.1 hd).2.1; omega
  -- the difference from `φ_d` is a sum of fractional parts
  have key : ∀ m : ℤ, (rounded a r d m : ℝ) =
      ∑ d' ∈ (Delta a).filter (fun d' => d ∣ d'), rpart d' (r d') d m + rpart d (r d) 1 0
        - ⌊rpart d (r d) 1 0⌋ + ∑ e ∈ below a d, Int.fract (rpart d (r d) e m)
        - ∑ d' ∈ above a d, Int.fract (rpart d' (r d') d m) := by
    intro m
    have e1 : (Delta a).filter (fun d' => d ∣ d') = insert d (above a d) := by
      ext e
      simp only [above, mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases he : e = d
        · exact Or.inl he
        · exact Or.inr ⟨h1, h2, he⟩
      · rintro (rfl | ⟨h1, h2, _⟩)
        · exact ⟨hd, dvd_rfl⟩
        · exact ⟨h1, h2⟩
    have e2 : d ∉ above a d := by simp [above]
    rw [rounded, moved, ite_eq_right hd3, ite_eq_right hd3, add_zero, properDivisors_eq hd,
      sum_insert (one_notMem_below d), e1, sum_insert e2]
    push_cast
    rw [per_eq_sum_rpart hd0 (hr d hd), ← Nat.cons_self_properDivisors hd0, sum_cons,
      properDivisors_eq hd, sum_insert (one_notMem_below d), rpart_one (r d) m 0]
    simp only [Int.fract, sum_sub_distrib]
    ring
  have h1 := abs_le.1 (abs_sum_rpart_le ha h hd m)
  have h2 := abs_le.1 (abs_sum_rpart_le ha h hd m')
  have h3 := abs_le.1 (abs_sum_sub_le (s := below a d) (fun e => Int.fract (rpart d (r d) e m))
    (fun e => Int.fract (rpart d (r d) e m')) fun _ _ => abs_fract_sub_le _ _)
  have h4 := abs_le.1 (abs_sum_sub_le (s := above a d)
    (fun d' => Int.fract (rpart d' (r d') d m)) (fun d' => Int.fract (rpart d' (r d') d m'))
    fun _ _ => abs_fract_sub_le _ _)
  have h5 : ((below a d).card : ℝ) + (above a d).card = tauAt a d := by
    exact_mod_cast card_below_add_card_above a d
  push_cast
  rw [key m, key m']
  linarith [h1.2, h2.1, h3.2, h4.1]

/-- A function on `ℤ` with a positive period attains its minimum. -/
theorem exists_min_of_periodic {d : ℕ} (hd : d ≠ 0) (g : ℤ → ℤ) (hg : ∀ m, g (m + d) = g m) :
    ∃ m₀, ∀ m, g m₀ ≤ g m := by
  obtain ⟨i, _, hi⟩ := exists_min_image (range d) (fun i : ℕ => g i)
    ⟨0, mem_range.2 (Nat.pos_of_ne_zero hd)⟩
  refine ⟨i, fun m => ?_⟩
  have hper : ∀ (k : ℕ) (m : ℤ), g (m + d * k) = g m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro m
      rw [show m + (d : ℤ) * ((k + 1 : ℕ) : ℤ) = m + d * k + d by push_cast; ring, hg, ih]
  have hz : ∀ (k : ℤ) (m : ℤ), g (m + d * k) = g m := by
    intro k m
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hper n m
    · rw [← hper n (m + d * -(n : ℤ))]
      congr 1
      ring
  have h0 : 0 ≤ m % d := Int.emod_nonneg _ (by exact_mod_cast hd)
  have h1 : m % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have h2 := hi (m % d).toNat (mem_range.2 (by omega))
  simp only [Int.toNat_of_nonneg h0] at h2
  rwa [← hz (m / d) (m % d), Int.emod_add_mul_ediv] at h2

/-- **Lemma 2.** There are integer functions `g_d`, `d ∈ Δ`, of period `d`, such that
`p_m = ∑ g_d(m)` for all `m > D = 2N - 3`, and the oscillation of `g_d` is at most `2 Φ_d + τ_d`
for `d ≥ 5`. -/
theorem lemma_2 (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 2 ≤ (a - 1) * (b - 1)) :
    ∃ g : ℕ → ℤ → ℤ, (∀ d ∈ Delta a, ∀ m, g d (m + d) = g d m) ∧
      (∀ m : ℕ, 2 * ((a - 1) * (b - 1)) - 3 < m →
        PowerSeries.coeff m (P a b) = ∑ d ∈ Delta a, g d m) ∧
      ∀ d ∈ (Delta a).erase 3, ∀ m m', ((g d m - g d m' : ℤ) : ℝ) ≤ 2 * Phi a b d + tauAt a d := by
  obtain ⟨v, r, hr, hv⟩ := exists_partial_fractions ha b
  refine ⟨rounded a r, fun d hd m => rounded_add hd m, fun m hm => ?_,
    fun d hd m m' => rounded_sub_le ha hr hv hd m m'⟩
  rw [sum_rounded ha, coeff_P_eq hr hv,
    (polynomial_part ha (degree_difference ha hb hN) hr hv).1 m hm, zero_add]

/-- **Proposition 3.** Let `N = (a-1)(b-1) ≥ 2`. If `y(m) ≥ 0` for `m ≤ N` and
`y(N-t) ≥ 2 ∑_{d ∈ Δ, d ≥ 5} Φ_d + τ(a)` for `t = 0, 1, 2`, then `P a b` is split for `a`. -/
theorem proposition_3 (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 2 ≤ (a - 1) * (b - 1))
    (hy : ∀ m ≤ (a - 1) * (b - 1), 0 ≤ y a b m)
    (hc : ∀ t ≤ 2, 2 * ∑ d ∈ (Delta a).erase 3, Phi a b d + tau a ≤ y a b ((a - 1) * (b - 1) - t)) :
    Split a (P a b) := by
  obtain ⟨v, r, hr, hv⟩ := exists_partial_fractions ha b
  have hmin : ∀ d ∈ Delta a, ∃ m₀, ∀ m, rounded a r d m₀ ≤ rounded a r d m := fun d hd =>
    exists_min_of_periodic (by have := (mem_Delta.1 hd).2.1; omega) _ (rounded_add hd)
  choose! m₀ hm₀ using hmin
  refine split_of_periodic ha hN rfl hb hr hv (rounded a r) (fun d hd m => rounded_add hd m)
    (sum_rounded ha r) hy (fun d => rounded a r d (m₀ d)) hm₀ fun t ht => ?_
  have h1 : ((∑ d ∈ (Delta a).erase 3, (rounded a r d (((a - 1) * (b - 1) - t : ℕ) : ℤ) -
      rounded a r d (m₀ d)) : ℤ) : ℝ) ≤
      2 * ∑ d ∈ (Delta a).erase 3, Phi a b d + tau a := by
    rw [Int.cast_sum, tau, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun d hd => rounded_sub_le ha hr hv hd _ _
  exact_mod_cast h1.trans (hc t ht)

end BbkNonnegativeNumerators

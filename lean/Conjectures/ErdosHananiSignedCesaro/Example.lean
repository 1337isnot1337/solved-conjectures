import Conjectures.ErdosHananiSignedCesaro.Framework
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# The example at `γ = 9/16` (§§1–2)

Blocks `(M, 2M]` with `M = R ^ 8`, `R` a power of two.  Each block has `m = R ^ 4` cells of length
`m`, and each cell has one adjacent pair `q, q` with `q ≤ Q = R ^ 3`.
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology

/-! ### Blocks made of adjacent equal pairs -/

section Pairs

variable (m : ℕ) (u q : ℕ → ℕ)

/-- The block with the pair `q h, q h` at the offsets `u h, u h + 1`, for `h < m`. -/
def pairB (i : ℕ) : ℕ := ∑ h ∈ range m, if i = u h ∨ i = u h + 1 then q h else 0

/-- The signs `+,-` on every pair. -/
def pairSign (i : ℕ) : ℝ := if ∃ h ∈ range m, i = u h + 1 then -1 else 1

variable {m u q}

lemma pair_signed (hsep : ∀ h h', h < m → h' < m → u h ≠ u h' + 1) (i : ℕ) :
    pairSign m u i * (pairB m u q i : ℝ)
      = ∑ h ∈ range m, ((if i = u h then (q h : ℝ) else 0)
          - (if i = u h + 1 then (q h : ℝ) else 0)) := by
  rw [pairB, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  by_cases h1 : i = u h + 1
  · have h0 : i ≠ u h := by omega
    have hs : pairSign m u i = -1 := ite_eq_left ⟨h, hh, h1⟩
    rw [hs, ite_eq_left (show i = u h ∨ i = u h + 1 from Or.inr h1), ite_eq_right h0,
      ite_eq_left h1]
    ring
  · by_cases h0 : i = u h
    · have hs : pairSign m u i = 1 := by
        refine ite_eq_right ?_
        rintro ⟨h', hh', e⟩
        exact hsep h h' (mem_range.mp hh) (mem_range.mp hh') (by omega)
      rw [hs, ite_eq_left (show i = u h ∨ i = u h + 1 from Or.inl h0), ite_eq_left h0,
        ite_eq_right h1]
      ring
    · simp [h0, h1]

lemma pair_prefix (hsep : ∀ h h', h < m → h' < m → u h ≠ u h' + 1) (L : ℕ) :
    ∑ i ∈ range L, pairSign m u i * (pairB m u q i : ℝ)
      = ∑ h ∈ range m, if L = u h + 1 then (q h : ℝ) else 0 := by
  rw [sum_congr rfl fun i _ => pair_signed hsep i, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_range]
  by_cases h1 : u h + 1 < L
  · rw [ite_eq_left (show u h < L by omega), ite_eq_left h1, ite_eq_right (by omega), sub_self]
  · by_cases h2 : u h < L
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (show L = u h + 1 by omega), sub_zero]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega), sub_zero]

lemma pair_double (hsep : ∀ h h', h < m → h' < m → u h ≠ u h' + 1) (L : ℕ) :
    0 ≤ ∑ n ∈ range L, ∑ i ∈ range (n + 1), pairSign m u i * (pairB m u q i : ℝ) ∧
    ∑ n ∈ range L, ∑ i ∈ range (n + 1), pairSign m u i * (pairB m u q i : ℝ)
      ≤ ∑ h ∈ range m, (q h : ℝ) := by
  rw [sum_congr rfl fun n _ => pair_prefix hsep (n + 1), sum_comm]
  have key : ∀ h, ∑ n ∈ range L, (if n + 1 = u h + 1 then (q h : ℝ) else 0)
      = if u h ∈ range L then (q h : ℝ) else 0 := by
    intro h
    simp only [Nat.add_right_cancel_iff]
    exact sum_ite_eq' _ _ _
  simp only [key]
  constructor
  · exact sum_nonneg fun h _ => by split_ifs <;> simp
  · exact sum_le_sum fun h _ => by split_ifs <;> simp

/-- Summing a function against the two sites of each pair. -/
lemma sum_pair_sites {M : ℕ} (hM : ∀ h, h < m → u h + 1 < M) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range M, ∑ h ∈ range m, (if i = u h ∨ i = u h + 1 then f h i else 0)
      = ∑ h ∈ range m, (f h (u h) + f h (u h + 1)) := by
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have := hM h (mem_range.mp hh)
  have e : ∀ i, (if i = u h ∨ i = u h + 1 then f h i else 0)
      = (if i = u h then f h i else 0) + (if i = u h + 1 then f h i else 0) := by
    intro i
    by_cases h0 : i = u h
    · have : i ≠ u h + 1 := by omega
      simp [h0]
    · simp [h0]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

end Pairs

/-! ### Choosing one pair in every cell -/

/-- The cell `h` has a center close to a fraction with a small denominator. -/
def BadCell (R h : ℕ) : Prop :=
  ∃ q ∈ Ico 1 (4 * R), ∃ p ∈ range (q + 1),
    |(q : ℝ) * (((h : ℝ) + 1 / 2) / (R : ℝ) ^ 4) - p| ≤ 1 / (R : ℝ) ^ 3

open Classical in
lemma card_bad {R : ℕ} (hR : 2 ≤ R) :
    (((range (R ^ 4)).filter (BadCell R)).card : ℝ) ≤ 32 * (R : ℝ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  set S : ℕ → ℕ → Finset ℕ := fun q p => (range (R ^ 4)).filter fun h =>
    |(q : ℝ) * (((h : ℝ) + 1 / 2) / (R : ℝ) ^ 4) - p| ≤ 1 / (R : ℝ) ^ 3 with hS
  have hsub : (range (R ^ 4)).filter (BadCell R)
      ⊆ (Ico 1 (4 * R)).biUnion fun q => (range (q + 1)).biUnion fun p => S q p := by
    intro h hh
    rw [mem_filter] at hh
    obtain ⟨q, hq, p, hp, hb⟩ := hh.2
    exact mem_biUnion.mpr ⟨q, hq, mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hh.1, hb⟩⟩⟩
  have hcard : ∀ q ∈ Ico 1 (4 * R), ∀ p, ((S q p).card : ℝ) ≤ 2 * R / q + 1 := by
    intro q hq p
    rw [mem_Ico] at hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    set c : ℝ := p * (R : ℝ) ^ 4 / q - 1 / 2 with hc
    set r : ℝ := R / q with hr
    have hr0 : 0 ≤ r := by positivity
    have hmem : ∀ h ∈ S q p, c - r ≤ (h : ℝ) ∧ (h : ℝ) ≤ c + r := by
      intro h hh
      have h1 := (mem_filter.mp hh).2
      have e : (q : ℝ) * (((h : ℝ) + 1 / 2) / (R : ℝ) ^ 4) - p
          = ((h : ℝ) - c) * (q / (R : ℝ) ^ 4) := by
        rw [hc]; field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ q / (R : ℝ) ^ 4 by positivity)] at h1
      have h2 : |(h : ℝ) - c| ≤ r := by
        have e2 : r = 1 / (R : ℝ) ^ 3 / (q / (R : ℝ) ^ 4) := by rw [hr]; field_simp
        rw [e2, le_div_iff₀ (by positivity)]
        exact h1
      rw [abs_le] at h2
      constructor <;> linarith [h2.1, h2.2]
    rcases (S q p).eq_empty_or_nonempty with h0 | hne
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    · have hsubI : S q p ⊆ Icc ((S q p).min' hne) ((S q p).max' hne) := fun h hh =>
        mem_Icc.mpr ⟨min'_le _ _ hh, le_max' _ _ hh⟩
      have h1 := card_le_card hsubI
      rw [Nat.card_Icc] at h1
      have hmm : (S q p).min' hne ≤ (S q p).max' hne := min'_le _ _ (max'_mem _ _)
      have h2 : ((S q p).card : ℝ) ≤ ((S q p).max' hne : ℝ) - ((S q p).min' hne : ℝ) + 1 := by
        have h3 : ((S q p).card : ℝ) ≤ (((S q p).max' hne + 1 - (S q p).min' hne : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub (by omega)] at h3
        push_cast at h3
        linarith
      have h4 := (hmem _ ((S q p).max'_mem hne)).2
      have h5 := (hmem _ ((S q p).min'_mem hne)).1
      have e : 2 * (R : ℝ) / q = 2 * r := by rw [hr]; ring
      rw [e]
      linarith
  have h1 : (((range (R ^ 4)).filter (BadCell R)).card : ℝ)
      ≤ ∑ q ∈ Ico 1 (4 * R), ∑ p ∈ range (q + 1), ((S q p).card : ℝ) := by
    have := (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun q _ => card_biUnion_le))
    exact_mod_cast this
  have h2 : ∀ q ∈ Ico 1 (4 * R), ∑ p ∈ range (q + 1), ((S q p).card : ℝ) ≤ 8 * R := by
    intro q hq
    have hq' := mem_Ico.mp hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq'.1
    have hq2 : (q : ℝ) + 1 ≤ 4 * R := by exact_mod_cast (show q + 1 ≤ 4 * R by omega)
    refine (sum_le_sum fun p _ => hcard q hq p).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    have e : ((q : ℝ) + 1) * (2 * R / q + 1) = 2 * R + 2 * R / q + (q + 1) := by
      field_simp
    have : 2 * (R : ℝ) / q ≤ 2 * R := div_le_self (by positivity) hq1
    rw [e]
    linarith
  refine h1.trans ((sum_le_sum h2).trans ?_)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have : (((4 * R - 1 : ℕ)) : ℝ) ≤ 4 * R := by exact_mod_cast Nat.sub_le _ _
  nlinarith

open Classical in
lemma choose_pair {R h : ℕ} (hR : 2 ≤ R) (heven : Even R) (hh : h < R ^ 4) :
    ∃ q o : ℕ, ∃ p : ℤ, 1 ≤ q ∧ q ≤ R ^ 3 ∧ o + 1 < R ^ 4 ∧
      ∀ v : ℕ, v = h * R ^ 4 + o ∨ v = h * R ^ 4 + o + 1 →
        |(p : ℝ) - q * v / (R : ℝ) ^ 8|
          ≤ (R : ℝ) ^ 3 / (R : ℝ) ^ 8 + if BadCell R h then 1 / (R : ℝ) ^ 3 else 0 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = R ^ 4 := ⟨_, rfl⟩
  have hm8 : 8 ≤ m := by
    have := Nat.pow_le_pow_left hR 4
    omega
  have hmR : (m : ℝ) = (R : ℝ) ^ 4 := by rw [hm]; push_cast; rfl
  have hm4 : 4 ∣ m := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨4 * r ^ 4, by rw [hm, hr]; ring⟩
  obtain ⟨t, ht⟩ := hm4
  set x : ℝ := ((h : ℝ) + 1 / 2) / (R : ℝ) ^ 4 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    have : (h : ℝ) + 1 ≤ (R : ℝ) ^ 4 := by exact_mod_cast (show h + 1 ≤ R ^ 4 by omega)
    linarith
  obtain ⟨p, q', hq0, hqQ, hd⟩ := Real.exists_int_int_abs_mul_sub_le x
    (show 0 < R ^ 3 from pow_pos (by omega) 3)
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, q' = q := ⟨q'.toNat, (Int.toNat_of_nonneg hq0.le).symm⟩
  have hq1 : 1 ≤ q := by omega
  have hqQ' : q ≤ R ^ 3 := by exact_mod_cast hqQ
  have hQpos : (0 : ℝ) < (R : ℝ) ^ 3 := by positivity
  have hQ2 : (2 : ℝ) ≤ (R : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 3
    linarith
  have hd' : |(q : ℝ) * x - p| ≤ 1 / (R : ℝ) ^ 3 := by
    refine le_trans (by exact_mod_cast hd) ?_
    push_cast
    exact one_div_le_one_div_of_le hQpos (by linarith)
  have hsmall : 1 / (R : ℝ) ^ 3 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hQ2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hp0 : 0 ≤ p := by
    have h1 := (abs_le.mp hd').2
    have h2 : (0 : ℝ) < q * x := mul_pos hqpos hx0
    have h3 : (-1 : ℝ) < p := by linarith
    have : (-1 : ℤ) < p := by exact_mod_cast h3
    omega
  have hpq : p ≤ q := by
    have h1 := (abs_le.mp hd').1
    have h2 : (q : ℝ) * x < q := mul_lt_of_lt_one_right hqpos hx1
    have h3 : (p : ℝ) < q + 1 := by linarith
    have : p < (q : ℤ) + 1 := by exact_mod_cast h3
    omega
  obtain ⟨p, rfl⟩ : ∃ n : ℕ, p = n := ⟨p.toNat, (Int.toNat_of_nonneg hp0).symm⟩
  have hpq' : p ≤ q := by exact_mod_cast hpq
  rw [Int.cast_natCast] at hd'
  have hM : (R : ℝ) ^ 8 = (m : ℝ) ^ 2 := by rw [hmR]; ring
  have hmpos : (0 : ℝ) < m := by rw [hmR]; positivity
  have hxm : x = ((h : ℝ) + 1 / 2) / m := by rw [hx, hmR]
  have hqMle : (q : ℝ) / (R : ℝ) ^ 8 ≤ (R : ℝ) ^ 3 / (R : ℝ) ^ 8 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hqQ') (by positivity)
  by_cases hbig : 4 * R ≤ q
  · -- large denominator: use the fraction `p / q`
    set v0 := m ^ 2 * p / q with hv0
    have hfloor1 : v0 * q ≤ m ^ 2 * p := Nat.div_mul_le_self _ _
    have hfloor2 : m ^ 2 * p < (v0 + 1) * q := by
      rw [mul_comm (v0 + 1)]; exact Nat.lt_mul_div_succ _ (by omega)
    have f1 : (v0 : ℝ) ≤ m ^ 2 * p / q := by
      rw [le_div_iff₀ hqpos]; exact_mod_cast hfloor1
    have f2 : (m : ℝ) ^ 2 * p / q < v0 + 1 := by
      rw [div_lt_iff₀ hqpos]; exact_mod_cast hfloor2
    have hnear : |(m : ℝ) ^ 2 * p / q - ((h : ℝ) * (m : ℝ) + (m : ℝ) / 2)| ≤ (m : ℝ) / 4 := by
      have h1 : |x - (p : ℝ) / (q : ℝ)| ≤ 1 / (q * (R : ℝ) ^ 3) := by
        have e : x - (p : ℝ) / q = ((q : ℝ) * x - p) / q := by field_simp
        rw [e, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
        refine hd'.trans_eq ?_
        field_simp
      have h2 : 1 / (q * (R : ℝ) ^ 3) ≤ 1 / (4 * m) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hb : 4 * (R : ℝ) ≤ q := by exact_mod_cast hbig
        have := mul_le_mul_of_nonneg_right hb hQpos.le
        rw [hmR]
        calc 4 * (R : ℝ) ^ 4 = 4 * R * (R : ℝ) ^ 3 := by ring
          _ ≤ _ := this
      have e : (m : ℝ) ^ 2 * p / q - ((h : ℝ) * (m : ℝ) + (m : ℝ) / 2) = -((m : ℝ) ^ 2 * (x - (p : ℝ) / (q : ℝ))) := by
        rw [hxm]; field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
      refine (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg (m : ℝ))).trans_eq ?_
      field_simp
    rw [abs_le] at hnear
    have htR : (m : ℝ) = 4 * t := by exact_mod_cast ht
    have l1 : h * m ≤ v0 := by
      have h1 : (h : ℝ) * m + t - 1 < v0 := by linarith [hnear.1]
      have h2 : h * m + t < v0 + 1 := by
        have : (h : ℝ) * m + t < v0 + 1 := by linarith
        exact_mod_cast this
      omega
    have l2 : v0 ≤ h * m + 3 * t := by
      have : (v0 : ℝ) ≤ h * m + 3 * t := by linarith [hnear.2]
      exact_mod_cast this
    refine ⟨q, v0 - h * m, p, hq1, hqQ', by rw [← hm]; omega, fun v hv => ?_⟩
    have hv' : v = v0 ∨ v = v0 + 1 := by rw [← hm] at hv; omega
    have hvb : |(v : ℝ) - m ^ 2 * p / q| ≤ 1 := by
      rw [abs_le]
      rcases hv' with rfl | rfl
      · constructor <;> linarith
      · push_cast
        constructor <;> linarith
    have e : ((p : ℤ) : ℝ) - q * v / (R : ℝ) ^ 8
        = -((q / (R : ℝ) ^ 8) * ((v : ℝ) - m ^ 2 * p / q)) := by
      rw [hM, Int.cast_natCast]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ q / (R : ℝ) ^ 8 by positivity)]
    refine le_trans (mul_le_of_le_one_right (by positivity) hvb) (hqMle.trans ?_)
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  · -- small denominator: the cell is bad, use its center
    have hbad : BadCell R h :=
      ⟨q, mem_Ico.mpr ⟨hq1, by omega⟩, p, mem_range.mpr (by omega), hd'⟩
    refine ⟨q, 2 * t, p, hq1, hqQ', by rw [← hm]; omega, fun v hv => ?_⟩
    rw [ite_eq_left hbad]
    have htR : (m : ℝ) = 4 * t := by exact_mod_cast ht
    have hc : (m : ℝ) ^ 2 * x = h * m + 2 * t := by
      rw [hxm]; field_simp; linear_combination htR
    have hvc : |(v : ℝ) - m ^ 2 * x| ≤ 1 := by
      rw [← hm] at hv
      rw [hc, abs_le]
      rcases hv with rfl | rfl <;> push_cast <;> constructor <;> linarith
    have e : ((p : ℤ) : ℝ) - q * v / (R : ℝ) ^ 8
        = -((q * x - p) + (q / (R : ℝ) ^ 8) * ((v : ℝ) - m ^ 2 * x)) := by
      rw [hM, Int.cast_natCast]; field_simp; ring
    rw [e, abs_neg, add_comm ((R : ℝ) ^ 3 / (R : ℝ) ^ 8)]
    refine (abs_add_le _ _).trans (add_le_add hd' ?_)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ q / (R : ℝ) ^ 8 by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hvc).trans hqMle

/-! ### The sequence -/

/-- **The example at `γ = 9/16`.**  There is a sequence of natural numbers whose positive terms
have gaps at most `2 √(n_i)`, size at most `n_i ^ (3/8)`, and whose finite signed Cesàro limits
are exactly the even integers. -/
theorem short_example : ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ,
    IsLSeries 1 (fun j => (a j : ℝ)) n ∧ Tendsto n atTop atTop ∧
    (∀ i, (n (i + 1) : ℝ) - n i ≤ 2 * (n i : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (∀ i, (a (n i) : ℝ) ≤ (n i : ℝ) ^ ((3 : ℝ) / 8)) ∧
    cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers := by
  set R : ℕ → ℕ := fun k => 2 ^ (k + 1) with hRdef
  have hR2 : ∀ k, 2 ≤ R k := fun k => by
    simpa [hRdef] using Nat.pow_le_pow_right (two_pos) (Nat.succ_le_succ (Nat.zero_le k))
  have hReven : ∀ k, Even (R k) := fun k => (even_two).pow_of_ne_zero (by omega)
  have hsq : ∀ k, R k ^ 8 = R k ^ 4 * R k ^ 4 := fun k => by ring
  have hchoose : ∀ k h, ∃ q o : ℕ, ∃ p : ℤ, h < R k ^ 4 → 1 ≤ q ∧ q ≤ R k ^ 3 ∧ o + 1 < R k ^ 4 ∧
      ∀ v : ℕ, v = h * R k ^ 4 + o ∨ v = h * R k ^ 4 + o + 1 →
        |(p : ℝ) - q * v / (R k : ℝ) ^ 8| ≤ (R k : ℝ) ^ 3 / (R k : ℝ) ^ 8
          + @ite ℝ (BadCell (R k) h) (Classical.propDecidable _) (1 / (R k : ℝ) ^ 3) 0 := by
    intro k h
    by_cases hh : h < R k ^ 4
    · obtain ⟨q, o, p, H⟩ := choose_pair (hR2 k) (hReven k) hh
      exact ⟨q, o, p, fun _ => H⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' hh⟩
  choose q o p hqop using hchoose
  set u : ℕ → ℕ → ℕ := fun k h => h * R k ^ 4 + o k h with hu
  have hstep : ∀ k h h', h < R k ^ 4 → h < h' → u k h + 1 < u k h' := by
    intro k h h' hh hhh
    have h1 := (hqop k h hh).2.2.1
    have h2 : (h + 1) * R k ^ 4 ≤ h' * R k ^ 4 := Nat.mul_le_mul_right _ hhh
    have h3 : (h + 1) * R k ^ 4 = h * R k ^ 4 + R k ^ 4 := by ring
    simp only [hu]
    omega
  have hsep : ∀ k h h', h < R k ^ 4 → h' < R k ^ 4 → u k h ≠ u k h' + 1 := by
    intro k h h' hh hh' e
    rcases lt_trichotomy h h' with c | c | c
    · have := hstep k h h' hh c; omega
    · subst c; omega
    · have := hstep k h' h hh' c; omega
  have hulast : ∀ k h, h < R k ^ 4 → u k h + 1 < R k ^ 8 := by
    intro k h hh
    have h1 := (hqop k h hh).2.2.1
    have h2 : (h + 1) * R k ^ 4 ≤ R k ^ 4 * R k ^ 4 := Nat.mul_le_mul_right _ hh
    have h3 : (h + 1) * R k ^ 4 = h * R k ^ 4 + R k ^ 4 := by ring
    simp only [hu, hsq]
    omega
  have hMeven : ∀ k, Even (R k ^ 8) := fun k => (hReven k).pow_of_ne_zero (by omega)
  let B : Blocks :=
    { N := fun k => R k ^ 8
      len := fun k => R k ^ 8
      b := fun k i => pairB (R k ^ 4) (u k) (q k) i
      N_even := hMeven
      len_even := hMeven
      N_zero := by norm_num [hRdef]
      growth := fun k => by
        have : R (k + 1) = 2 * R k := by simp only [hRdef]; ring
        rw [this, mul_pow]
        exact Nat.mul_le_mul_right _ (by norm_num)
      le_len := fun k => le_rfl
      len_le := fun k => Nat.le_add_right _ _ }
  have hBN : ∀ k, B.N k = R k ^ 8 := fun _ => rfl
  have hBlen : ∀ k, B.len k = R k ^ 8 := fun _ => rfl
  have hRlim : Tendsto (fun k => (R k : ℝ)) atTop atTop := by
    have h : Tendsto R atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < 2)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_natCast_atTop_atTop.comp h
  -- exclusion
  have hex : ∀ t ∈ cesaroAttainable B.rseq, t ∈ evenIntegers := by
    intro t ht
    set e : ℕ → ℕ → ℤ := fun k i => ∑ h ∈ range (R k ^ 4),
      if i = u k h ∨ i = u k h + 1 then (q k h : ℤ) - p k h else 0 with he
    refine B.limit_even ?_ (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => by norm_num) e ?_ (fun k => 66 / (R k : ℝ))
      (tendsto_const_nhds.div_atTop hRlim) ?_ ht
    · intro k
      have h1 : ∑ i ∈ range (B.len k), B.b k i = ∑ h ∈ range (R k ^ 4), (q k h + q k h) := by
        have := sum_pair_sites (hulast k) (fun h _ => (q k h : ℝ))
        have e1 : ∑ i ∈ range (R k ^ 8), pairB (R k ^ 4) (u k) (q k) i
            = ∑ h ∈ range (R k ^ 4), (q k h + q k h) := by
          apply Nat.cast_injective (R := ℝ)
          simp only [pairB, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_add]
          exact this
        exact e1
      rw [h1]
      exact even_sum _ fun h _ => ⟨q k h, rfl⟩
    · intro k
      have h1 : ∑ i ∈ range (B.len k), e k i
          = ∑ h ∈ range (R k ^ 4), (((q k h : ℤ) - p k h) + ((q k h : ℤ) - p k h)) := by
        apply Int.cast_injective (α := ℝ)
        have := sum_pair_sites (hulast k) (fun h _ => (q k h : ℝ) - p k h)
        simp only [he, hBlen, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_add,
          Int.cast_sub, Int.cast_natCast]
        exact this
      rw [h1]
      exact even_sum _ fun h _ => ⟨_, rfl⟩
    · intro k
      have hRpos : (0 : ℝ) < R k := by exact_mod_cast (show 0 < R k by have := hR2 k; omega)
      have hMR : ((R k ^ 8 : ℕ) : ℝ) = (R k : ℝ) ^ 8 := by push_cast; rfl
      set err : ℕ → ℕ → ℝ := fun h i => |(p k h : ℝ) - q k h * i / (R k : ℝ) ^ 8| with herr
      have h1 : ∀ i ∈ range (R k ^ 8),
          |(B.b k i : ℝ) * clip (1 - 1 * i / B.N k) - e k i|
            ≤ ∑ h ∈ range (R k ^ 4), if i = u k h ∨ i = u k h + 1 then err h i else 0 := by
        intro i hi
        rw [mem_range] at hi
        have hiR : (i : ℝ) < (R k : ℝ) ^ 8 := by rw [← hMR]; exact_mod_cast hi
        have hclip : clip (1 - 1 * i / B.N k) = 1 - i / (R k : ℝ) ^ 8 := by
          rw [hBN, hMR, one_mul]
          have h2 : (i : ℝ) / (R k : ℝ) ^ 8 ≤ 1 := (div_le_one (by positivity)).mpr hiR.le
          have h3 : (0 : ℝ) ≤ i / (R k : ℝ) ^ 8 := by positivity
          exact clip_of_mem (by linarith) (by linarith)
        have h2 : (B.b k i : ℝ) * clip (1 - 1 * i / B.N k) - e k i
            = ∑ h ∈ range (R k ^ 4), if i = u k h ∨ i = u k h + 1 then
                (p k h : ℝ) - q k h * i / (R k : ℝ) ^ 8 else 0 := by
          rw [hclip]
          simp only [B, pairB, he, Nat.cast_sum, Int.cast_sum, sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun h _ => ?_
          split_ifs
          · push_cast; ring
          · simp
        rw [h2]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
        split_ifs
        · exact le_rfl
        · simp
      refine (sum_le_sum h1).trans ?_
      rw [sum_pair_sites (hulast k) err]
      classical
      have h3 : ∀ h ∈ range (R k ^ 4), err h (u k h) + err h (u k h + 1)
          ≤ 2 * ((R k : ℝ) ^ 3 / (R k : ℝ) ^ 8)
            + 2 * (if BadCell (R k) h then 1 / (R k : ℝ) ^ 3 else 0) := by
        intro h hh
        have H := (hqop k h (mem_range.mp hh)).2.2.2
        have a1 := H (u k h) (Or.inl rfl)
        have a2 := H (u k h + 1) (Or.inr rfl)
        simp only [herr]
        linarith
      refine (sum_le_sum h3).trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_ite, sum_const,
        sum_const_zero, add_zero, nsmul_eq_mul]
      have hc := card_bad (hR2 k)
      have h4 := mul_le_mul_of_nonneg_right hc
        (show (0 : ℝ) ≤ 1 / (R k : ℝ) ^ 3 by positivity)
      have e1 : ((R k ^ 4 : ℕ) : ℝ) * (2 * ((R k : ℝ) ^ 3 / (R k : ℝ) ^ 8)) = 2 / R k := by
        push_cast; field_simp
      have e2 : 32 * (R k : ℝ) ^ 2 * (1 / (R k : ℝ) ^ 3) = 32 / R k := by field_simp
      have e3 : 66 / (R k : ℝ) = 2 / R k + 2 * (32 / R k) := by ring
      rw [e1, e3]
      linarith
  -- attainment
  have hatt : ∀ z : ℤ, 2 * (z : ℝ) ∈ cesaroAttainable B.rseq := by
    intro z
    refine B.attain (fun k i => pairSign (R k ^ 4) (u k) i) (fun k i => ?_) (fun k => ?_)
      (fun k => (R k : ℝ) ^ 7) (fun k L _ => ?_) ?_ z
    · unfold pairSign; split_ifs <;> simp
    · have h := pair_prefix (q := q k) (hsep k) (R k ^ 8)
      refine h.trans (sum_eq_zero fun h hh => ite_eq_right ?_)
      have := hulast k h (mem_range.mp hh)
      omega
    · have h := pair_double (q := q k) (hsep k) L
      have h' : ∑ h ∈ range (R k ^ 4), (q k h : ℝ) ≤ (R k : ℝ) ^ 7 := by
        refine (sum_le_sum (g := fun _ => (R k : ℝ) ^ 3) fun h hh => ?_).trans_eq ?_
        · exact_mod_cast (hqop k h (mem_range.mp hh)).2.1
        · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      unfold Blocks.blockSum
      rw [abs_of_nonneg h.1]
      exact h.2.trans h'
    · have : (fun k => (R k : ℝ) ^ 7 / (B.N k : ℝ)) = fun k => 1 / (R k : ℝ) := by
        funext k
        have : (R k : ℝ) ≠ 0 := by exact_mod_cast (show R k ≠ 0 by have := hR2 k; omega)
        rw [hBN]; push_cast; field_simp
      rw [this]
      exact tendsto_const_nhds.div_atTop hRlim
  have hSC : cesaroAttainable B.rseq = evenIntegers :=
    Set.Subset.antisymm hex (by rintro _ ⟨z, rfl⟩; exact hatt z)
  -- gaps and sizes
  have hpos : ∀ k h, h < R k ^ 4 → ∀ i, (i = u k h ∨ i = u k h + 1) →
      B.seq (R k ^ 8 + 1 + i) ≠ 0 := by
    intro k h hh i hi
    have hlt : i < R k ^ 8 := by have := hulast k h hh; omega
    have h1 := B.seq_block (k := k) (i := i) hlt
    rw [hBN] at h1
    rw [h1]
    have hq := (hqop k h hh).1
    have : q k h ≤ pairB (R k ^ 4) (u k) (q k) i := by
      unfold pairB
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hh))
      simp [hi]
    change pairB (R k ^ 4) (u k) (q k) i ≠ 0
    omega
  have hm0 : ∀ k, 0 < R k ^ 4 := fun k => pow_pos (by have := hR2 k; omega) 4
  have hnext : ∀ j, 0 < j → B.seq j ≠ 0 →
      ∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ (j' : ℝ) - j ≤ 2 * (j : ℝ) ^ ((1 : ℝ) / 2) := by
    intro j hj0 hj
    have hroot : ∀ k, R k ^ 8 ≤ j → ((R k ^ 4 : ℕ) : ℝ) ≤ (j : ℝ) ^ ((1 : ℝ) / 2) := by
      intro k hk
      have h1 : ((R k ^ 4 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) := by
        rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast hk
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le h1
    have h1root : (1 : ℝ) ≤ (j : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast hj0) (by norm_num)
    have fin : ∀ j' d : ℕ, j < j' → B.seq j' ≠ 0 → j' ≤ j + d →
        (d : ℝ) ≤ 2 * (j : ℝ) ^ ((1 : ℝ) / 2) →
        ∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ (j' : ℝ) - j ≤ 2 * (j : ℝ) ^ ((1 : ℝ) / 2) := by
      intro j' d h1 h2 h3 h4
      have h5 : (j' : ℝ) ≤ j + d := by exact_mod_cast h3
      exact ⟨j', h1, h2, by linarith⟩
    by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN, hBlen] at hk'
      obtain ⟨i, rfl⟩ : ∃ i, j = R k ^ 8 + 1 + i := ⟨j - R k ^ 8 - 1, by omega⟩
      have hr := hroot k (by omega)
      have h2m : ((2 * R k ^ 4 : ℕ) : ℝ) ≤ 2 * ((R k ^ 8 + 1 + i : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Nat.cast_mul]; push_cast at hr ⊢; linarith
      have hb : pairB (R k ^ 4) (u k) (q k) i ≠ 0 := by
        have h1 := B.seq_block (k := k) (i := i) (by rw [hBlen]; omega)
        rw [hBN] at h1
        rw [h1] at hj
        exact hj
      obtain ⟨h, hh, hi⟩ : ∃ h < R k ^ 4, i = u k h ∨ i = u k h + 1 := by
        by_contra hc
        push Not at hc
        refine hb (sum_eq_zero fun h hh => ite_eq_right ?_)
        have := hc h (mem_range.mp hh)
        tauto
      rcases hi with hi | hi
      · refine fin (R k ^ 8 + 1 + (u k h + 1)) (2 * R k ^ 4) (by omega)
          (hpos k h hh _ (Or.inr rfl)) ?_ h2m
        have := hm0 k; omega
      by_cases hlast : h + 1 < R k ^ 4
      · refine fin (R k ^ 8 + 1 + u k (h + 1)) (2 * R k ^ 4) ?_
          (hpos k _ hlast _ (Or.inl rfl)) ?_ h2m
        · have := hstep k h (h + 1) hh (by omega); omega
        · have h1 := (hqop k (h + 1) hlast).2.2.1
          have h2 : u k (h + 1) = h * R k ^ 4 + R k ^ 4 + o k (h + 1) := by simp only [hu]; ring
          have h3 : u k h = h * R k ^ 4 + o k h := rfl
          omega
      · have hend : B.N k + B.len k < B.N (k + 1) := by have := B.end_add_four k; omega
        have hunit : B.seq (R k ^ 8 + R k ^ 8 + 1) = 1 := by
          have h4 := B.end_add_four k
          rw [hBN, hBlen] at h4
          exact B.seq_unit (by omega) (B.not_mem_of_between (k := k) (by rw [hBN, hBlen]; omega)
            (by omega))
        have hh1 : h + 1 = R k ^ 4 := by omega
        have h3 : u k h = h * R k ^ 4 + o k h := rfl
        have h4 : R k ^ 8 = h * R k ^ 4 + R k ^ 4 := by
          rw [hsq]; nth_rewrite 1 [← hh1]; ring
        have h5 := hulast k h hh
        refine fin (R k ^ 8 + R k ^ 8 + 1) (2 * R k ^ 4) (by omega) (by rw [hunit]; norm_num)
          (by omega) h2m
    · have hout : ∀ k, ¬ B.Mem k j := fun k hk => hmem ⟨k, hk⟩
      by_cases hstart : ∃ k, j = R k ^ 8
      · obtain ⟨k, hk⟩ := hstart
        have h1 := (hqop k 0 (hm0 k)).2.2.1
        have h2 : u k 0 = o k 0 := by simp [hu]
        refine fin (R k ^ 8 + 1 + u k 0) (R k ^ 4) (by omega)
          (hpos k 0 (hm0 k) _ (Or.inl rfl)) (by omega) ?_
        have := hroot k hk.ge
        linarith
      · have hnot : ∀ k, ¬ B.Mem k (j + 1) := by
          intro k hk
          have h1 := hout k
          unfold Blocks.Mem at hk h1
          exact hstart ⟨k, by rw [← hBN]; omega⟩
        refine fin (j + 1) 1 (by omega) (by rw [B.seq_unit (by omega) hnot]; norm_num) le_rfl ?_
        push_cast
        linarith
  have hsize : ∀ j, 0 < j → (B.seq j : ℝ) ≤ (j : ℝ) ^ ((3 : ℝ) / 8) := by
    intro j hj0
    by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN, hBlen] at hk'
      have hRpos : (0 : ℝ) ≤ R k := Nat.cast_nonneg _
      have h1 : B.seq j ≤ R k ^ 3 := by
        rw [B.seq_mem hk]
        set i := j - B.N k - 1
        change pairB (R k ^ 4) (u k) (q k) i ≤ R k ^ 3
        unfold pairB
        by_cases hc : ∃ h < R k ^ 4, i = u k h ∨ i = u k h + 1
        · obtain ⟨h, hh, hi⟩ := hc
          rw [sum_eq_single h]
          · rw [ite_eq_left hi]; exact (hqop k h hh).2.1
          · intro h' hh' hne
            refine ite_eq_right fun hi' => hne ?_
            rw [mem_range] at hh'
            rcases lt_trichotomy h' h with c | c | c
            · have := hstep k h' h hh' c; omega
            · exact c
            · have := hstep k h h' hh c; omega
          · exact fun hn => absurd (mem_range.mpr hh) hn
        · rw [sum_eq_zero fun h hh => ite_eq_right fun hi => hc ⟨h, mem_range.mp hh, hi⟩]
          exact Nat.zero_le _
      have h2 : (R k : ℝ) ^ 3 = ((R k : ℝ) ^ 8) ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_natCast (R k : ℝ) 8, ← Real.rpow_mul hRpos, ← Real.rpow_natCast (R k : ℝ) 3]
        norm_num
      have h3 : (R k : ℝ) ^ 8 ≤ j := by exact_mod_cast (show R k ^ 8 ≤ j by omega)
      refine le_trans (by exact_mod_cast h1) (h2.trans_le ?_)
      exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    · rw [B.seq_unit (by omega) fun k hk => hmem ⟨k, hk⟩, Nat.cast_one]
      exact Real.one_le_rpow (by exact_mod_cast hj0) (by norm_num)
  obtain ⟨n, hL, hlim, hne, hmin⟩ := B.exists_support
  refine ⟨B.seq, n, hL, hlim, fun i => ?_, fun i => hsize _ (hL.2.2.1 i), hSC⟩
  obtain ⟨j', h1, h2, h3⟩ := hnext (n i) (hL.2.2.1 i) (hne i)
  have h4 : (n (i + 1) : ℝ) ≤ j' := by exact_mod_cast hmin i j' h1 h2
  linarith

end ErdosHananiSignedCesaro

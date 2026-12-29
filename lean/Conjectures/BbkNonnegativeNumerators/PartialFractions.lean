import Conjectures.BbkNonnegativeNumerators.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.CharP.Algebra

/-!
# Partial fractions over the integers

Step 1 of the proof of Lemma 2: `P a b` is a polynomial plus a sum of `r_d(q) / (1 - q^d)` over
`d ∈ Δ`, where all polynomials have integer coefficients and `deg r_d < d`.
-/

namespace BbkNonnegativeNumerators

open Polynomial Finset

theorem mem_odds {a e : ℕ} : e ∈ odds a ↔ Odd e ∧ e ≤ 2 * a + 1 := by
  simp only [odds, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, by omega⟩
  · rintro ⟨⟨j, rfl⟩, h⟩
    exact ⟨j, by omega, rfl⟩

theorem divisors_subset_odds {a d : ℕ} (hd : Odd d) (hda : d ≤ 2 * a + 1) :
    d.divisors ⊆ odds a := by
  intro e he
  have h := Nat.dvd_of_mem_divisors he
  exact mem_odds.2 ⟨hd.of_dvd_nat h, (Nat.le_of_dvd hd.pos h).trans hda⟩

/-- The product of the cyclotomic polynomials of order `e`, over the odd `e ≤ 2a+1` with
`e ∤ d`. -/
noncomputable def coPsi (a d : ℕ) : ℤ[X] := ∏ e ∈ (odds a).filter fun e => ¬ e ∣ d, cyclotomic e ℤ

/-- The product of the cyclotomic polynomials of odd order at most `2a+1`. -/
noncomputable def Psi (a : ℕ) : ℤ[X] := ∏ e ∈ odds a, cyclotomic e ℤ

theorem filter_dvd_eq_divisors {a d : ℕ} (hd : Odd d) (hda : d ≤ 2 * a + 1) :
    (odds a).filter (fun e => e ∣ d) = d.divisors := by
  ext e
  rw [mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, hd.pos.ne'⟩,
    fun h => ⟨divisors_subset_odds hd hda (Nat.mem_divisors.2 h), h.1⟩⟩

theorem sub_mul_coPsi {a d : ℕ} (hd : Odd d) (hda : d ≤ 2 * a + 1) :
    (X ^ d - 1) * coPsi a d = Psi a := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hd.pos, coPsi, Psi, ← filter_dvd_eq_divisors hd hda,
    prod_filter_mul_prod_filter_not]

/-- In every field, some `coPsi a d` with `d ∈ Δ` does not vanish at a given point. -/
theorem exists_coPsi_ne_zero {a : ℕ} (ha : 1 ≤ a) {K : Type*} [Field K] (α : K) :
    ∃ d ∈ Delta a, ((coPsi a d).map (Int.castRingHom K)).eval α ≠ 0 := by
  classical
  set Z := (odds a).filter fun e => (cyclotomic e K).IsRoot α with hZ
  have h3 : 3 ∈ Delta a := mem_Delta.2 ⟨by decide, le_rfl, by omega⟩
  have reduce : ∀ d ∈ Delta a, (∀ e ∈ Z, e ∣ d) →
      ∃ d ∈ Delta a, ((coPsi a d).map (Int.castRingHom K)).eval α ≠ 0 := by
    intro d hd h
    refine ⟨d, hd, ?_⟩
    rw [coPsi, Polynomial.map_prod, eval_prod, prod_ne_zero_iff]
    intro e he h0
    rw [mem_filter] at he
    refine he.2 (h e (mem_filter.2 ⟨he.1, ?_⟩))
    rwa [map_cyclotomic] at h0
  -- all members of `Z` divide the largest one
  have chain : ∀ e ∈ Z, ∀ e' ∈ Z, e ≤ e' → e ∣ e' := by
    intro e he e' he' hle
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    obtain ⟨he1', he2'⟩ := mem_filter.1 he'
    have hp := (mem_odds.1 he1).1.pos
    have hp' := (mem_odds.1 he1').1.pos
    rcases CharP.exists K with ⟨p, hchar⟩
    rcases CharP.char_is_prime_or_zero K p with hprime | rfl
    · have : Fact p.Prime := ⟨hprime⟩
      have form : ∀ e, 0 < e → (cyclotomic e K).IsRoot α →
          ∃ i m, e = p ^ i * m ∧ IsPrimitiveRoot α m := by
        intro e he hr
        obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' p hprime.ne_one
        refine ⟨i, m, rfl, ?_⟩
        have : NeZero (m : K) := ⟨fun h => hm ((CharP.cast_eq_zero_iff K p m).1 h)⟩
        exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := p) (k := i)).1 hr
      obtain ⟨i, m, rfl, h1⟩ := form e hp he2
      obtain ⟨i', m', rfl, h2⟩ := form e' hp' he2'
      obtain rfl := h1.unique h2
      have hm : 0 < m := Nat.pos_of_mul_pos_left hp
      have := (Nat.pow_le_pow_iff_right hprime.one_lt).1 (Nat.le_of_mul_le_mul_right hle hm)
      exact mul_dvd_mul_right (pow_dvd_pow p this) m
    · have := CharP.charP_to_charZero K
      have : NeZero (e : K) := ⟨by exact_mod_cast hp.ne'⟩
      have : NeZero (e' : K) := ⟨by exact_mod_cast hp'.ne'⟩
      rw [(isRoot_cyclotomic_iff.1 he2).unique (isRoot_cyclotomic_iff.1 he2')]
  by_cases hne : Z.Nonempty
  · have hmem := Z.max'_mem hne
    have hall : ∀ e ∈ Z, e ∣ Z.max' hne := fun e he => chain e he _ hmem (Z.le_max' e he)
    by_cases h1 : Z.max' hne = 1
    · exact reduce 3 h3 fun e he => (hall e he).trans (h1 ▸ one_dvd 3)
    · refine reduce _ ?_ hall
      obtain ⟨ho, hle⟩ := mem_odds.1 (mem_filter.1 hmem).1
      refine mem_Delta.2 ⟨ho, ?_, hle⟩
      obtain ⟨t, ht⟩ := ho
      omega
  · rw [not_nonempty_iff_eq_empty] at hne
    exact reduce 3 h3 (by simp [hne])

/-- The polynomials `coPsi a d` with `d ∈ Δ` generate the unit ideal of `ℤ[q]`. -/
theorem exists_bezout {a : ℕ} (ha : 1 ≤ a) :
    ∃ u : ℕ → ℤ[X], ∑ d ∈ Delta a, u d * coPsi a d = 1 := by
  have htop : Ideal.span (Set.image (coPsi a) (Delta a)) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    let := Ideal.Quotient.field m
    obtain ⟨d, hd, hne⟩ := exists_coPsi_ne_zero ha (Ideal.Quotient.mk m X)
    apply hne
    have h0 : Ideal.Quotient.mk m (coPsi a d) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨d, hd, rfl⟩))
    rw [eval_map, ← h0]
    have : (Ideal.Quotient.mk m) = eval₂RingHom (Int.castRingHom (ℤ[X] ⧸ m))
        (Ideal.Quotient.mk m X) := by
      apply Polynomial.ringHom_ext <;> simp
    conv_rhs => rw [this]
    rfl
  have h1 : (1 : ℤ[X]) ∈ Ideal.span (Set.image (coPsi a) (Delta a)) := htop ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (R := ℤ[X])).1 h1
  refine ⟨fun d => if h : d ∈ Delta a then u ⟨d, h⟩ else 0, ?_⟩
  rw [← hu, ← sum_attach]
  exact sum_congr rfl fun d _ => by simp

/-! ### The numerator and the denominator of `P a b` -/

/-- The numerator of `P a b`. -/
noncomputable def numer (a b : ℕ) : ℤ[X] := ∏ j ∈ Ico 1 a, (1 - X ^ (2 * b + 1 + 2 * j))

/-- The denominator of `P a b`. -/
noncomputable def denom (a : ℕ) : ℤ[X] := ∏ d ∈ Delta a, (1 - X ^ d)

/-- The denominator without the factor `1 - q ^ d`. -/
noncomputable def denomErase (a d : ℕ) : ℤ[X] := ∏ x ∈ (Delta a).erase d, (1 - X ^ x)

theorem mul_denomErase {a d : ℕ} (hd : d ∈ Delta a) :
    (1 - X ^ d) * denomErase a d = denom a :=
  mul_prod_erase (Delta a) (fun x => (1 - X ^ x : ℤ[X])) hd

theorem coe_denom_mul_P (a b : ℕ) :
    (denom a : PowerSeries ℤ) * P a b = (numer a b : PowerSeries ℤ) := by
  have h1 : (denom a : PowerSeries ℤ) = ∏ j ∈ Icc 1 a, (1 - PowerSeries.X ^ (2 * j + 1)) := by
    rw [denom, Delta, prod_image double_injective.injOn, ← coeToPowerSeries.ringHom_apply,
      map_prod]
    simp
  have h2 : (numer a b : PowerSeries ℤ) =
      ∏ j ∈ Ico 1 a, (1 - PowerSeries.X ^ (2 * b + 1 + 2 * j)) := by
    rw [numer, ← coeToPowerSeries.ringHom_apply, map_prod]
    simp
  rw [h1, h2, P, mul_left_comm, ← prod_mul_distrib,
    prod_congr rfl fun j _ => one_sub_mul_geom (m := 2 * j + 1) (by omega), prod_const_one, mul_one]

/-- The number of multiples of `e` among `3, 5, …, 2a+1`. -/
def countX (a e : ℕ) : ℕ := ((Icc 1 a).filter fun j => e ∣ 2 * j + 1).card

/-- The number of multiples of `e` among `2b+3, 2b+5, …, 2b+2a-1`. -/
def countM (a b e : ℕ) : ℕ := ((Ico 1 a).filter fun j => e ∣ 2 * b + 1 + 2 * j).card

/-- Among `e` consecutive odd numbers there is a multiple of the odd number `e`. -/
theorem exists_dvd_window {e : ℕ} (he : Odd e) (b s : ℕ) :
    ∃ j, s ≤ j ∧ j < s + e ∧ e ∣ 2 * b + 1 + 2 * j := by
  obtain ⟨r, hr⟩ := he
  have h1 := Nat.div_add_mod (2 * b + 1 + 2 * s + 2 * e - 1) (2 * e)
  have h2 := Nat.mod_lt (2 * b + 1 + 2 * s + 2 * e - 1) (show 2 * e > 0 by omega)
  set k := (2 * b + 1 + 2 * s + 2 * e - 1) / (2 * e) with hk
  -- the odd multiple `(2k - 1) e` or `(2k + 1) e`
  have h3 : 2 * e * k = 2 * (e * k) := by ring
  rw [h3] at h1
  by_cases h : 2 * b + 1 + 2 * s ≤ 2 * (e * k) - e
  · refine ⟨e * k - r - 1 - b, by omega, by omega, ?_⟩
    have : 2 * b + 1 + 2 * (e * k - r - 1 - b) = 2 * (e * k) - e := by omega
    rw [this]
    exact Nat.dvd_sub ((dvd_mul_right e k).mul_left 2) dvd_rfl
  · refine ⟨e * k + r - b, by omega, by omega, ?_⟩
    have : 2 * b + 1 + 2 * (e * k + r - b) = 2 * (e * k) + e := by omega
    rw [this]
    exact dvd_add ((dvd_mul_right e k).mul_left 2) dvd_rfl

theorem countM_ge {e : ℕ} (he : Odd e) (b : ℕ) :
    ∀ t : ℕ, t ≤ ((Ico 1 (1 + t * e)).filter fun j => e ∣ 2 * b + 1 + 2 * j).card
  | 0 => Nat.zero_le _
  | t + 1 => by
    obtain ⟨j, h1, h2, h3⟩ := exists_dvd_window he b (1 + t * e)
    have ih := countM_ge he b t
    have hs : insert j ((Ico 1 (1 + t * e)).filter fun j => e ∣ 2 * b + 1 + 2 * j) ⊆
        (Ico 1 (1 + (t + 1) * e)).filter fun j => e ∣ 2 * b + 1 + 2 * j := by
      have h4 : (t + 1) * e = t * e + e := by ring
      intro i hi
      simp only [mem_insert, mem_filter, mem_Ico] at hi ⊢
      rcases hi with rfl | hi
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, hi.2⟩
    have := card_le_card hs
    rw [card_insert_of_notMem (by simp only [mem_filter, mem_Ico]; omega)] at this
    omega

/-- All poles of `P a b` are simple. -/
theorem countX_le {a e : ℕ} (ha : 1 ≤ a) (b : ℕ) (he : Odd e) :
    countX a e ≤ countM a b e + 1 := by
  set t := (a - 1) / e with ht
  have hte : t * e ≤ a - 1 := Nat.div_mul_le_self _ _
  have hlt : a - 1 < (t + 1) * e := by
    rw [ht, mul_comm]
    exact Nat.lt_mul_div_succ _ he.pos
  have hM : t ≤ countM a b e := (countM_ge he b t).trans
    (card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega))))
  refine le_trans ?_ (Nat.add_le_add_right hM 1)
  obtain ⟨r, hr⟩ := he
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · obtain rfl : e = 1 := by omega
    refine (card_filter_le _ _).trans ?_
    simp only [Nat.card_Icc]
    omega
  · have key : ∀ j ∈ (Icc 1 a).filter (fun j => e ∣ 2 * j + 1),
        ∃ i, i < t + 1 ∧ 2 * j + 1 = e * (2 * i + 1) := by
      intro j hj
      simp only [mem_filter, mem_Icc] at hj
      obtain ⟨⟨h1, h2⟩, c, hc⟩ := hj
      have hodd : Odd (e * c) := hc ▸ ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := (Nat.odd_mul.1 hodd).2
      refine ⟨i, ?_, hc⟩
      by_contra hi
      have : e * (2 * (t + 1) + 1) ≤ e * (2 * i + 1) := Nat.mul_le_mul_left _ (by omega)
      have h5 : e * (2 * (t + 1) + 1) = 2 * ((t + 1) * e) + e := by ring
      omega
    choose! f hf using key
    rw [countX, ← card_range (t + 1)]
    refine card_le_card_of_injOn f (fun j hj => by simpa using (hf j hj).1) ?_
    intro x hx y hy hxy
    have h1 := (hf x hx).2
    have h2 := (hf y hy).2
    rw [hxy] at h1
    omega

/-- A product of `1 - q^m` over odd `m` contains the cyclotomic polynomial of every order `e`
as often as `e` divides one of the exponents. -/
theorem prod_eq_prod_cyclotomic {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 0 < f i)
    (E : Finset ℕ) (hE : ∀ i ∈ s, (f i).divisors ⊆ E) :
    ∏ i ∈ s, (1 - X ^ f i : ℤ[X]) =
      (-1) ^ s.card * ∏ e ∈ E, cyclotomic e ℤ ^ (s.filter fun i => e ∣ f i).card := by
  have h : ∀ i ∈ s, (1 - X ^ f i : ℤ[X]) =
      -1 * ∏ e ∈ E, if e ∣ f i then cyclotomic e ℤ else 1 := by
    intro i hi
    rw [← prod_filter, ← neg_sub, ← prod_cyclotomic_eq_X_pow_sub_one (hf i hi), neg_one_mul]
    congr 2
    ext e
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨hE i hi (Nat.mem_divisors.2 h), h.1⟩, fun h => ⟨h.2, (hf i hi).ne'⟩⟩
  rw [prod_congr rfl h, prod_mul_distrib, prod_const, prod_comm]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  rw [prod_ite, prod_const, prod_const_one, mul_one]

theorem denom_dvd {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : denom a ∣ numer a b * Psi a := by
  have hB : denom a = (-1) ^ (Icc 1 a).card * ∏ e ∈ odds a, cyclotomic e ℤ ^ countX a e := by
    rw [denom, Delta, prod_image double_injective.injOn]
    refine prod_eq_prod_cyclotomic _ (fun j => 2 * j + 1) (fun j _ => by omega) _ ?_
    intro j hj
    rw [mem_Icc] at hj
    exact divisors_subset_odds ⟨j, rfl⟩ (by omega)
  have hA : numer a b = (-1) ^ (Ico 1 a).card *
      ∏ e ∈ odds a ∪ (Ico 1 a).biUnion (fun j => (2 * b + 1 + 2 * j).divisors),
        cyclotomic e ℤ ^ countM a b e := by
    refine prod_eq_prod_cyclotomic _ (fun j => 2 * b + 1 + 2 * j) (fun j _ => by omega) _ ?_
    intro j hj
    exact (subset_biUnion_of_mem (fun j => (2 * b + 1 + 2 * j).divisors) hj).trans
      subset_union_right
  have h1 : ∏ e ∈ odds a, cyclotomic e ℤ ^ countM a b e ∣ numer a b := by
    rw [hA]
    exact (prod_dvd_prod_of_subset _ _ _ subset_union_left).mul_left _
  have h2 : ∏ e ∈ odds a, cyclotomic e ℤ ^ countX a e ∣ numer a b * Psi a := by
    refine dvd_trans ?_ (mul_dvd_mul_right h1 _)
    rw [Psi, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ fun e he => ?_
    rw [← pow_succ]
    exact pow_dvd_pow _ (countX_le ha b (mem_odds.1 he).1)
  rw [hB]
  exact (((isUnit_one.neg.pow _).mul_left_dvd).2 h2)

/-- `1 - q^m` as a polynomial, and division with remainder by it. -/
theorem exists_div_rem {m : ℕ} (hm : m ≠ 0) (f : ℤ[X]) :
    ∃ v r : ℤ[X], r.degree < m ∧ f = (1 - X ^ m) * v + r := by
  have hmon : (X ^ m - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hm
  refine ⟨-(f /ₘ (X ^ m - 1)), f %ₘ (X ^ m - 1), ?_, ?_⟩
  · have := degree_modByMonic_lt f hmon
    rwa [show (X ^ m - 1 : ℤ[X]) = X ^ m - C 1 by simp, degree_X_pow_sub_C (by omega)] at this
  · conv_lhs => rw [← modByMonic_add_div f (X ^ m - 1)]
    ring

/-- **Partial fractions over `ℤ`**, in polynomial form. -/
theorem exists_partial_fractions {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∃ (v : ℤ[X]) (r : ℕ → ℤ[X]), (∀ d ∈ Delta a, (r d).degree < d) ∧
      numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d := by
  obtain ⟨u, hu⟩ := exists_bezout ha
  obtain ⟨T, hT⟩ := denom_dvd ha b
  have hne : ∀ d ∈ Delta a, (1 - X ^ d : ℤ[X]) ≠ 0 := by
    intro d hd h
    have h3 := (mem_Delta.1 hd).2.1
    have := congrArg (coeff · 0) h
    simp [show 0 ≠ d by omega] at this
  have h1 : ∀ d ∈ Delta a, numer a b * coPsi a d = -T * denomErase a d := by
    intro d hd
    obtain ⟨ho, _, hle⟩ := mem_Delta.1 hd
    apply mul_left_cancel₀ (hne d hd)
    have e1 := sub_mul_coPsi ho hle
    have e2 := mul_denomErase hd
    linear_combination (-numer a b) * e1 - hT + T * e2
  have h2 : ∀ d ∈ Delta a, ∃ v r : ℤ[X], r.degree < d ∧ -(u d * T) = (1 - X ^ d) * v + r :=
    fun d hd => exists_div_rem (by have := (mem_Delta.1 hd).2.1; omega) _
  choose! v r hr hvr using h2
  refine ⟨∑ d ∈ Delta a, v d, r, hr, ?_⟩
  rw [sum_mul, ← sum_add_distrib]
  calc numer a b = numer a b * ∑ d ∈ Delta a, u d * coPsi a d := by rw [hu, mul_one]
    _ = ∑ d ∈ Delta a, u d * (numer a b * coPsi a d) := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by ring
    _ = _ := by
        refine sum_congr rfl fun d hd => ?_
        rw [h1 d hd, ← mul_denomErase hd]
        linear_combination (denomErase a d) * hvr d hd

end BbkNonnegativeNumerators

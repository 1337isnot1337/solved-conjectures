-- Adapted from @bhiaibogf's proof for solved-conjectures #1254.
-- https://prove2.me/submissions/c0cfdc98-44ef-4a5b-864d-d7d0abe99602
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- Port to Lean 4.35 with explicit imports and a separate namespace.

import Conjectures.Erdos1095ResidueSieve

namespace LCMWitness

open scoped BigOperators Function


/-! Adapted from Ethan Yang, erdos-1095-lean, Erdos1095/Arithmetic.
    Copyright 2026 Ethan Yang under Apache-2.0. Imports consolidated. -/

/-!
# Exact Lucas criteria used by Erdős 1095

This file packages Lucas's theorem in the two forms used by the construction.
The main statement, `prime_not_dvd_choose_of_lt_sq`, says that when the lower
entry has only two base-`p` digits, divisibility is decided by the two
corresponding digits of the upper entry.  There is no bound on the upper entry.
-/

namespace Erdos1095

open Finset

/-- A binomial coefficient whose upper entry is a base-`p` digit is nonzero
modulo `p` exactly when the lower digit is no larger. -/
theorem prime_not_dvd_choose_digit {p a b : ℕ} (hp : p.Prime) (ha : a < p) :
    ¬ p ∣ a.choose b ↔ b ≤ a := by
  constructor
  · contrapose!
    exact fun hab ↦ by simp [Nat.choose_eq_zero_of_lt hab]
  · intro hba hdvd
    have hpos : 0 < a.choose b := Nat.choose_pos hba
    have hfac : 0 < (a.choose b).factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' hdvd
    rw [Nat.factorization_choose_eq_zero_of_lt ha] at hfac
    exact (Nat.not_lt_zero _ hfac)

/-- Full Lucas digit criterion, stated without an artificial upper bound on
`n`.  It is enough to bound `k` by `p ^ a`: all higher digits of `k` vanish,
and the leading binomial coefficient in the iterated Lucas congruence is one. -/
theorem prime_not_dvd_choose_iff_digits {p n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) :
    ¬ p ∣ n.choose k ↔
      ∀ i < a, k / p ^ i % p ≤ n / p ^ i % p := by
  let : Fact p.Prime := ⟨hp⟩
  have hLucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := n) (k := k) (p := p) a
  have hLucasNat :
      n.choose k ≡
        (n / p ^ a).choose (k / p ^ a) *
          ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    exact_mod_cast hLucas
  have hkdiv : k / p ^ a = 0 := Nat.div_eq_of_lt hk
  have hmod :
      n.choose k ≡
        ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    simpa [hkdiv] using hLucasNat
  have hprod :
      ¬ p ∣ ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) ↔
        ∀ i ∈ Finset.range a, ¬ p ∣ (n / p ^ i % p).choose (k / p ^ i % p) := by
    rw [hp.prime.dvd_finsetProd_iff]
    push Not
    constructor <;> intro h <;> exact h
  rw [not_iff_not.mpr (hmod.dvd_iff dvd_rfl), hprod]
  simp only [Finset.mem_range]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _hi
  exact prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)

/-- Two-digit Lucas criterion.  If `k < p²`, then `p` does not divide
`n.choose k` iff both base-`p` digits of `k` are bounded by the matching
digits of `n`.  Higher digits of `n` are irrelevant. -/
theorem prime_not_dvd_choose_of_lt_sq {p n k : ℕ} (hp : p.Prime) (hk : k < p ^ 2) :
    ¬ p ∣ n.choose k ↔
      k % p ≤ n % p ∧ k / p % p ≤ n / p % p := by
  let : Fact p.Prime := ⟨hp⟩
  have hLucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := n) (k := k) (p := p) 2
  have hLucasNat :
      n.choose k ≡
        (n / p ^ 2).choose (k / p ^ 2) *
          ∏ i ∈ Finset.range 2, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    exact_mod_cast hLucas
  have hmod :
      n.choose k ≡
        (n % p).choose (k % p) * (n / p % p).choose (k / p % p) [MOD p] := by
    have hkdiv : k / (p * p) = 0 := Nat.div_eq_of_lt (by simpa [pow_two] using hk)
    simpa [Finset.prod_range_succ, Nat.div_eq_of_lt hk, pow_two,
      Nat.div_div_eq_div_mul, hkdiv, mul_comm] using hLucasNat
  rw [not_iff_not.mpr (hmod.dvd_iff dvd_rfl)]
  rw [hp.dvd_mul, not_or]
  constructor
  · intro h
    exact ⟨(prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mp h.1,
      (prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mp h.2⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨(prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mpr h₀,
      (prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mpr h₁⟩

/-- The middle-prime specialization.  Its units digit is automatically
maximal, so only the coefficient of `p` matters. -/
theorem prime_not_dvd_choose_middle {p n k u : ℕ} (hp : p.Prime)
    (hk : k < p ^ 2) (hku : k / p = u) (hn₀ : n % p = p - 1) :
    ¬ p ∣ n.choose k ↔ u ≤ n / p % p := by
  have hu : u < p := by
    rw [← hku, Nat.div_lt_iff_lt_mul hp.pos]
    simpa [pow_two] using hk
  rw [prime_not_dvd_choose_of_lt_sq hp hk, hku]
  rw [Nat.mod_eq_of_lt hu]
  have hkmod : k % p < p := Nat.mod_lt _ hp.pos
  have hp0 : 0 < p := hp.pos
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨by simpa [hn₀] using (Nat.le_pred_of_lt hkmod), h⟩

/-- The removed-prime specialization for `k = p + v`, with `v < p`.
The acceptable residues are precisely those whose units digit is at least
`v` and whose next digit is nonzero. -/
theorem prime_not_dvd_choose_removed {p n k v : ℕ} (hp : p.Prime)
    (hv : v < p) (hk : k = p + v) :
    ¬ p ∣ n.choose k ↔ v ≤ n % p ∧ 1 ≤ n / p % p := by
  have hklt : k < p ^ 2 := by
    rw [hk, pow_two]
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  rw [prime_not_dvd_choose_of_lt_sq hp hklt]
  have hp0 : 0 < p := hp.pos
  have hmod : (p + v) % p = v := by
    simp [Nat.mod_eq_of_lt hv]
  have hdiv : (p + v) / p = 1 := by
    rw [Nat.add_div_of_dvd_right (dvd_refl p), Nat.div_self hp.pos,
      Nat.div_eq_of_lt hv, add_zero]
  rw [hk, hmod, hdiv, Nat.mod_eq_of_lt hp.one_lt]

end Erdos1095


/-!
# Exact forbidden-residue counts

The sieve for Erdős 1095 uses one residue space for each relevant prime.
For middle primes there are `u` forbidden classes modulo `p`.  For removed
primes, the acceptable base-`p` digit pairs number `(p-v)(p-1)`, so the
complement has `p² - (p-v)(p-1)` classes modulo `p²`.  The definitions below
also incorporate the invertible linear/affine changes of variable used by the
construction, rather than merely counting an unrelated model set.
-/

namespace Erdos1095

open Finset

/-- The middle-prime forbidden multipliers: multiplication by `c` lands in
the ordinary representatives `1, ..., u` modulo `p`. -/
noncomputable def middleForbidden (p u : ℕ) (c : (ZMod p)ˣ) : Finset (ZMod p) :=
  (Finset.Icc 1 u).image fun (r : ℕ) ↦ (↑(c⁻¹) : ZMod p) * (r : ZMod p)

/-- Multiplication by a unit and reduction modulo `p` do not change the
`u`-element count. -/
theorem card_middleForbidden {p u : ℕ} (hu : u < p)
    (c : (ZMod p)ˣ) : (middleForbidden p u c).card = u := by
  rw [middleForbidden, Finset.card_image_iff.mpr]
  · simp
  intro a ha b hb hab
  have hab' : (a : ZMod p) = (b : ZMod p) := by
    calc
      (a : ZMod p) = (↑c : ZMod p) * ((↑(c⁻¹) : ZMod p) * (a : ZMod p)) := by
        simp
      _ = (↑c : ZMod p) * ((↑(c⁻¹) : ZMod p) * (b : ZMod p)) :=
        congrArg (fun z : ZMod p ↦ (↑c : ZMod p) * z) hab
      _ = (b : ZMod p) := by simp
  have ha_lt : a < p := lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hu
  have hb_lt : b < p := lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 hu
  have hval := congrArg ZMod.val hab'
  simpa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] using hval

/-- Membership form of the middle-prime construction. -/
theorem mem_middleForbidden_iff {p u : ℕ} (hp : p.Prime) (hu : u < p)
    (c : (ZMod p)ˣ) (t : ZMod p) :
    t ∈ middleForbidden p u c ↔ ((↑c : ZMod p) * t).val ∈ Finset.Icc 1 u := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rw [middleForbidden, Finset.mem_image]
    rintro ⟨r, hr, rfl⟩
    have hr_lt : r < p := lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hu
    simpa [ZMod.val_natCast_of_lt hr_lt] using hr
  · intro ht
    rw [middleForbidden, Finset.mem_image]
    let r := ((↑c : ZMod p) * t).val
    have hr_lt : r < p := ZMod.val_lt ((↑c : ZMod p) * t)
    refine ⟨r, ht, ?_⟩
    have hrCast : (r : ZMod p) = (↑c : ZMod p) * t := by
      exact ZMod.natCast_zmod_val ((↑c : ZMod p) * t)
    rw [hrCast]
    simp

/-- The two independent digit intervals that describe acceptable residues for
a removed prime. -/
def topDigitPairs (p v : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc v (p - 1) ×ˢ Finset.Icc 1 (p - 1)

/-- Encode the units and `p`-digits as a residue modulo `p²`. -/
def topEncode (p : ℕ) (ab : ℕ × ℕ) : ZMod (p ^ 2) :=
  (ab.1 + p * ab.2 : ℕ)

/-- Acceptable residues for the upper binomial entry, before the affine
change from `n` to the multiplier `t`. -/
noncomputable def topAllowedResidues (p v : ℕ) : Finset (ZMod (p ^ 2)) :=
  (topDigitPairs p v).image (topEncode p)

theorem card_topDigitPairs {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    (topDigitPairs p v).card = (p - v) * (p - 1) := by
  simp [topDigitPairs, Finset.card_product, Nat.card_Icc]
  omega

/-- Distinct bounded digit pairs give distinct residues modulo `p²`. -/
theorem topEncode_injOn {p v : ℕ} (hp : 0 < p) :
    Set.InjOn (topEncode p) (topDigitPairs p v) := by
  intro a ha b hb hab
  rcases Finset.mem_product.mp ha with ⟨ha₀mem, ha₁mem⟩
  rcases Finset.mem_product.mp hb with ⟨hb₀mem, hb₁mem⟩
  have hpred : p - 1 < p := Nat.sub_lt hp zero_lt_one
  have ha₀ : a.1 < p := (Finset.mem_Icc.mp ha₀mem).2.trans_lt hpred
  have ha₁ : a.2 < p := (Finset.mem_Icc.mp ha₁mem).2.trans_lt hpred
  have hb₀ : b.1 < p := (Finset.mem_Icc.mp hb₀mem).2.trans_lt hpred
  have hb₁ : b.2 < p := (Finset.mem_Icc.mp hb₁mem).2.trans_lt hpred
  have bound (x y : ℕ) (hx : x < p) (hy : y < p) : x + p * y < p ^ 2 := by
    calc
      x + p * y < p + p * y := Nat.add_lt_add_right hx _
      _ = p * (y + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hy)
      _ = p ^ 2 := by ring
  have haBound : a.1 + p * a.2 < p ^ 2 := bound _ _ ha₀ ha₁
  have hbBound : b.1 + p * b.2 < p ^ 2 := bound _ _ hb₀ hb₁
  have hval := congrArg ZMod.val hab
  simp only [topEncode, ZMod.val_natCast_of_lt haBound,
    ZMod.val_natCast_of_lt hbBound] at hval
  have hfirst := congrArg (fun z : ℕ ↦ z % p) hval
  have hsecond := congrArg (fun z : ℕ ↦ z / p) hval
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₀,
    Nat.mod_eq_of_lt hb₀] at hfirst
  simp [Nat.add_mul_div_left, Nat.div_eq_of_lt ha₀,
    Nat.div_eq_of_lt hb₀, hp] at hsecond
  apply Prod.ext
  · exact hfirst
  · exact hsecond

theorem card_topAllowedResidues {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    (topAllowedResidues p v).card = (p - v) * (p - 1) := by
  rw [topAllowedResidues, Finset.card_image_iff.mpr (topEncode_injOn hp),
    card_topDigitPairs hp hv]

/-- Pull the acceptable residues back through `n = m*t - 1`.  The unit `m`
is the residue class of the construction modulus modulo `p²`. -/
noncomputable def topAllowedMultipliers (p v : ℕ) (m : (ZMod (p ^ 2))ˣ) :
    Finset (ZMod (p ^ 2)) :=
  (topAllowedResidues p v).image fun n ↦ (↑(m⁻¹) : ZMod (p ^ 2)) * (n + 1)

theorem card_topAllowedMultipliers {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topAllowedMultipliers p v m).card = (p - v) * (p - 1) := by
  rw [topAllowedMultipliers, Finset.card_image_iff.mpr, card_topAllowedResidues hp hv]
  intro a _ha b _hb hab
  have habplus : a + 1 = b + 1 := by
    calc
      a + 1 = (↑m : ZMod (p ^ 2)) * ((↑(m⁻¹) : ZMod (p ^ 2)) * (a + 1)) := by
        simp
      _ = (↑m : ZMod (p ^ 2)) * ((↑(m⁻¹) : ZMod (p ^ 2)) * (b + 1)) :=
        congrArg (fun z : ZMod (p ^ 2) ↦ (↑m : ZMod (p ^ 2)) * z) hab
      _ = b + 1 := by simp
  exact add_right_cancel habplus

/-- The actual forbidden multipliers modulo `p²`. -/
noncomputable def topForbidden (p v : ℕ) (hp : 0 < p) (m : (ZMod (p ^ 2))ˣ) :
    Finset (ZMod (p ^ 2)) := by
  let : NeZero p := ⟨hp.ne'⟩
  exact Finset.univ \ topAllowedMultipliers p v m

/-- Exact removed-prime count from the prose proof. -/
theorem card_topForbidden {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topForbidden p v hp m).card = p ^ 2 - (p - v) * (p - 1) := by
  let : NeZero p := ⟨hp.ne'⟩
  simp [topForbidden, Finset.card_sdiff, card_topAllowedMultipliers hp hv, ZMod.card]

/-- Algebraic form of the count used in the density calculation. -/
theorem card_topForbidden_eq {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topForbidden p v hp m).card = p * v + p - v := by
  rw [card_topForbidden hp hv]
  have hprod : (p - v) * (p - 1) ≤ p ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul (Nat.sub_le p v) (Nat.sub_le p 1)
  apply (Nat.sub_eq_iff_eq_add' hprod).2
  symm
  calc
    (p - v) * (p - 1) + (p * v + p - v)
        = (p - v) * (p - 1) + (p * v + (p - v)) := by
            rw [Nat.add_sub_assoc hv.le]
    _ = p * v + ((p - v) * (p - 1) + (p - v)) := by ac_rfl
    _ = p * v + (p - v) * ((p - 1) + 1) := by rw [mul_add, mul_one]
    _ = p * v + (p - v) * p := by rw [Nat.sub_add_cancel hp]
    _ = (p - v) * p + p * v := by ac_rfl
    _ = p * ((p - v) + v) := by ring
    _ = p * p := by rw [Nat.sub_add_cancel hv.le]
    _ = p ^ 2 := by ring

end Erdos1095


/-!
# Adapters from the construction to the forbidden residue sets

The counting lemmas in `ResidueCounts` are useful to the sieve only after the
model residue sets are identified with actual divisibility of
`Nat.choose (M*t-1) k`.  This file supplies those load-bearing iff bridges.
-/

namespace Erdos1095

open Finset

/-- Dividing `p*c*t-1` by `p` removes the maximal units digit. -/
theorem mul_sub_one_div {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) / p = c * t - 1 := by
  have hp1 : 1 ≤ p := hp
  have hdecomp : p * c * t - 1 = p * (c * t - 1) + (p - 1) := by
    calc
      p * c * t - 1 = p * (c * t) - 1 := by simp [mul_assoc]
      _ = p * ((c * t - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hct]
      _ = (p * (c * t - 1) + p) - 1 := by rw [mul_add, mul_one]
      _ = p * (c * t - 1) + (p - 1) := Nat.add_sub_assoc hp1 _
  rw [hdecomp, Nat.add_div_of_dvd_right (dvd_mul_right p (c * t - 1)),
    Nat.mul_div_cancel_left _ hp, Nat.div_eq_of_lt (Nat.sub_lt hp zero_lt_one), add_zero]

/-- The units digit of `p*c*t-1` is maximal. -/
theorem mul_sub_one_mod {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) % p = p - 1 := by
  have hp1 : 1 ≤ p := hp
  have hdecomp : p * c * t - 1 = p * (c * t - 1) + (p - 1) := by
    calc
      p * c * t - 1 = p * (c * t) - 1 := by simp [mul_assoc]
      _ = p * ((c * t - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hct]
      _ = (p * (c * t - 1) + p) - 1 := by rw [mul_add, mul_one]
      _ = p * (c * t - 1) + (p - 1) := Nat.add_sub_assoc hp1 _
  rw [hdecomp, Nat.add_mod]
  simp [Nat.mod_eq_of_lt (Nat.sub_lt hp zero_lt_one)]

/-- If `p^a` divides `M`, all the first `a` base-`p` digits of `M*t-1`
are maximal. -/
theorem max_digits_of_pow_dvd {p M t n a : ℕ} (hp : p.Prime)
    (hpow : p ^ a ∣ M) (hpos : 0 < M * t) (hn : n = M * t - 1) :
    ∀ i < a, n / p ^ i % p = p - 1 := by
  induction a generalizing M n with
  | zero => simp
  | succ a ih =>
      obtain ⟨d, hd⟩ := hpow
      let c := p ^ a * d
      have hM : M = p * c := by
        rw [hd]
        simp only [c, pow_succ]
        ring
      have hct : 0 < c * t := by
        apply Nat.pos_of_mul_pos_left
        simpa [hM, mul_assoc] using hpos
      have hn₀ : n % p = p - 1 := by
        rw [hn, hM]
        exact mul_sub_one_mod hp.pos hct
      have hndiv : n / p = c * t - 1 := by
        rw [hn, hM]
        exact mul_sub_one_div hp.pos hct
      have hcPow : p ^ a ∣ c := dvd_mul_right _ _
      intro i hi
      cases i with
      | zero => simpa using hn₀
      | succ i =>
          have hi' : i < a := Nat.succ_lt_succ_iff.mp hi
          have hrec := ih hcPow hct rfl i hi'
          rw [pow_succ, mul_comm (p ^ i) p, ← Nat.div_div_eq_div_mul, hndiv]
          exact hrec

/-- Concrete small-prime adapter: the extra prime power in the modified
modulus makes `p` automatically absent from the binomial coefficient. -/
theorem prime_not_dvd_choose_mul_sub_one {p M t n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) (hpow : p ^ a ∣ M) (hpos : 0 < M * t)
    (hn : n = M * t - 1) :
    ¬ p ∣ n.choose k := by
  apply (prime_not_dvd_choose_iff_digits hp hk).2
  intro i hi
  rw [max_digits_of_pow_dvd hp hpow hpos hn i hi]
  exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)

/-- Subtracting one modulo `p` turns the strict upper bound on the resulting
representative into the interval `{1,…,u}` for the original representative. -/
theorem val_sub_one_lt_iff_mem_Icc {p u : ℕ} (hp : p.Prime) (hu : u < p)
    (z : ZMod p) :
    (z - 1).val < u ↔ z.val ∈ Finset.Icc 1 u := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  by_cases hz : z = 0
  · subst z
    have hneg : ((0 : ZMod p) - 1).val = p - 1 := by
      rw [zero_sub, ZMod.neg_val]
      simp [ZMod.val_one p]
    rw [hneg]
    simp only [ZMod.val_zero, Finset.mem_Icc]
    omega
  · have hzpos : 0 < z.val := ZMod.val_pos.mpr hz
    have hone : (1 : ZMod p).val ≤ z.val := by
      rw [ZMod.val_one p]
      omega
    rw [ZMod.val_sub hone, ZMod.val_one p]
    simp only [Finset.mem_Icc]
    omega

/-- Abstract middle-prime adapter.  The two hypotheses state the units digit
and next digit of the actual natural upper entry. -/
theorem prime_dvd_choose_iff_middleForbidden {p n k u t : ℕ}
    (hp : p.Prime) (hk : k < p ^ 2) (hku : k / p = u) (hu : u < p)
    (c : (ZMod p)ˣ) (hn₀ : n % p = p - 1)
    (hn₁ : n / p % p = (((↑c : ZMod p) * (t : ZMod p)) - 1).val) :
    p ∣ n.choose k ↔ (t : ZMod p) ∈ middleForbidden p u c := by
  have hLucas := prime_not_dvd_choose_middle hp hk hku hn₀
  have hdvd : p ∣ n.choose k ↔ n / p % p < u := by
    simpa only [not_not, not_le] using not_congr hLucas
  rw [hdvd, hn₁, val_sub_one_lt_iff_mem_Icc hp hu]
  exact (mem_middleForbidden_iff hp hu c (t : ZMod p)).symm

/-- The first two digits of `p*c*t-1`, with no modular abstraction left. -/
theorem mul_sub_one_digits {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) % p = p - 1 ∧
      (p * c * t - 1) / p % p = (c * t - 1) % p := by
  exact ⟨mul_sub_one_mod hp hct, by rw [mul_sub_one_div hp hct]⟩

/-- Fully concrete middle-prime bridge for `n = M*t-1` and `M = p*c₀`.
The supplied unit is exactly the nonzero residue of `c₀` modulo `p`. -/
theorem prime_dvd_choose_iff_middleForbidden_mul {p M c₀ t n k u : ℕ}
    (hp : p.Prime) (hk : k < p ^ 2) (hku : k / p = u) (hu : u < p)
    (c : (ZMod p)ˣ) (hM : M = p * c₀) (hpos : 0 < M * t)
    (hn : n = M * t - 1) (hc : (c₀ : ZMod p) = (c : ZMod p)) :
    p ∣ n.choose k ↔ (t : ZMod p) ∈ middleForbidden p u c := by
  have hct : 0 < c₀ * t := by
    apply Nat.pos_of_mul_pos_left
    simpa [hM, mul_assoc] using hpos
  have hdigits := mul_sub_one_digits hp.pos hct
  have hn₀ : n % p = p - 1 := by
    rw [hn, hM]
    simpa [mul_assoc] using hdigits.1
  have hn₁ : n / p % p = (((↑c : ZMod p) * (t : ZMod p)) - 1).val := by
    rw [hn, hM]
    rw [show (p * c₀ * t - 1) / p % p = (c₀ * t - 1) % p from hdigits.2]
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_sub hct]
    push_cast
    rw [hc]
  exact prime_dvd_choose_iff_middleForbidden hp hk hku hu c hn₀ hn₁

/-- The lowest two base-`p` digits reconstruct reduction modulo `p²`. -/
theorem mod_sq_eq_twoDigits {p n : ℕ} :
    n % p ^ 2 = n % p + p * (n / p % p) := by
  rw [pow_two]
  calc
    n % (p * p) = n % (p * p) % p + p * (n % (p * p) / p) :=
      (Nat.mod_add_div (n % (p * p)) p).symm
    _ = n % p + p * (n / p % p) := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_right p p), Nat.mod_mul_right_div_self]

/-- Equality with an encoded residue is equivalent to equality of both
base-`p` digits. -/
theorem natCast_eq_topEncode_iff {p n a b : ℕ} (hp : 0 < p)
    (ha : a < p) (hb : b < p) :
    (n : ZMod (p ^ 2)) = topEncode p (a, b) ↔
      n % p = a ∧ n / p % p = b := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hab : a + p * b < p ^ 2 := by
    calc
      a + p * b < p + p * b := Nat.add_lt_add_right ha _
      _ = p * (b + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hb)
      _ = p ^ 2 := by ring
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    simp only [topEncode, ZMod.val_natCast, ZMod.val_natCast_of_lt hab] at hval
    constructor
    · calc
        n % p = n % p ^ 2 % p := by
          symm
          exact Nat.mod_mod_of_dvd n (dvd_pow_self p (by norm_num))
        _ = (a + p * b) % p := by rw [hval]
        _ = a := by simp [Nat.mod_eq_of_lt ha]
    · calc
        n / p % p = n % (p * p) / p :=
          (Nat.mod_mul_right_div_self n p p).symm
        _ = n % p ^ 2 / p := by rw [pow_two]
        _ = (a + p * b) / p := by rw [hval]
        _ = b := by simp [Nat.add_mul_div_left, Nat.div_eq_of_lt ha, hp]
  · rintro ⟨h₀, h₁⟩
    apply ZMod.val_injective (p ^ 2)
    simp only [topEncode, ZMod.val_natCast, ZMod.val_natCast_of_lt hab]
    rw [mod_sq_eq_twoDigits, h₀, h₁]

/-- Explicit witness form for membership in the affine pullback of the
acceptable top-prime digit pairs. -/
theorem mem_topAllowedMultipliers_iff {p v : ℕ} (m : (ZMod (p ^ 2))ˣ)
    (t : ZMod (p ^ 2)) :
    t ∈ topAllowedMultipliers p v m ↔
      ∃ a ∈ Finset.Icc v (p - 1), ∃ b ∈ Finset.Icc 1 (p - 1),
        t = (↑(m⁻¹) : ZMod (p ^ 2)) * (topEncode p (a, b) + 1) := by
  constructor
  · rw [topAllowedMultipliers, Finset.mem_image]
    rintro ⟨r, hr, rfl⟩
    rw [topAllowedResidues, Finset.mem_image] at hr
    rcases hr with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [topAllowedMultipliers, Finset.mem_image]
    refine ⟨topEncode p (a, b), ?_, rfl⟩
    rw [topAllowedResidues, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem not_mem_topForbidden_iff {p v : ℕ} (hp : 0 < p)
    (m : (ZMod (p ^ 2))ˣ) (t : ZMod (p ^ 2)) :
    t ∉ topForbidden p v hp m ↔ t ∈ topAllowedMultipliers p v m := by
  simp [topForbidden]

/-- Fully concrete removed-prime bridge.  `m` is the unit represented by the
construction modulus `M` modulo `p²`. -/
theorem prime_dvd_choose_iff_topForbidden_mul {p M t n k v : ℕ}
    (hp : p.Prime) (hv : v < p) (hk : k = p + v)
    (m : (ZMod (p ^ 2))ˣ) (hM : (M : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)))
    (hpos : 0 < M * t) (hn : n = M * t - 1) :
    p ∣ n.choose k ↔ (t : ZMod (p ^ 2)) ∈ topForbidden p v hp.pos m := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hncast : (n : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) - 1 := by
    rw [hn, Nat.cast_sub hpos]
    push_cast
    rw [hM]
  have hnondiv : ¬ p ∣ n.choose k ↔ (t : ZMod (p ^ 2)) ∉ topForbidden p v hp.pos m := by
    rw [prime_not_dvd_choose_removed hp hv hk, not_mem_topForbidden_iff hp.pos]
    constructor
    · rintro ⟨h₀, h₁⟩
      rw [mem_topAllowedMultipliers_iff]
      let a := n % p
      let b := n / p % p
      have ha : a ∈ Finset.Icc v (p - 1) := by
        refine Finset.mem_Icc.mpr ⟨h₀, ?_⟩
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      have hb : b ∈ Finset.Icc 1 (p - 1) := by
        refine Finset.mem_Icc.mpr ⟨h₁, ?_⟩
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      have hencode : (n : ZMod (p ^ 2)) = topEncode p (a, b) :=
        (natCast_eq_topEncode_iff hp.pos (Nat.mod_lt _ hp.pos)
          (Nat.mod_lt _ hp.pos)).mpr ⟨rfl, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      have hplus : (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) =
          topEncode p (a, b) + 1 := by
        rw [← hencode, hncast]
        ring
      calc
        (t : ZMod (p ^ 2)) = (↑(m⁻¹) : ZMod (p ^ 2)) *
            ((m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) := by simp
        _ = (↑(m⁻¹) : ZMod (p ^ 2)) * (topEncode p (a, b) + 1) := by rw [hplus]
    · intro ht
      rw [mem_topAllowedMultipliers_iff] at ht
      rcases ht with ⟨a, ha, b, hb, ht⟩
      have hmt : (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) =
          topEncode p (a, b) + 1 := by
        rw [ht]
        simp
      have hnencode : (n : ZMod (p ^ 2)) = topEncode p (a, b) := by
        rw [hncast, hmt]
        ring
      have hdigits := (natCast_eq_topEncode_iff hp.pos
        (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 (Nat.sub_lt hp.pos zero_lt_one))
        (lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 (Nat.sub_lt hp.pos zero_lt_one))).mp hnencode
      exact ⟨hdigits.1.symm ▸ (Finset.mem_Icc.mp ha).1,
        hdigits.2.symm ▸ (Finset.mem_Icc.mp hb).1⟩
  simpa only [not_not] using not_congr hnondiv

end Erdos1095

end LCMWitness

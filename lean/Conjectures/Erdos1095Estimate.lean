-- Adapted from @bhiaibogf's proof for solved-conjectures #1254.
-- https://prove2.me/submissions/c0cfdc98-44ef-4a5b-864d-d7d0abe99602
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- Port to Lean 4.35 with explicit imports and a separate namespace.

import Conjectures.Erdos1095Lucas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace LCMWitness

open scoped BigOperators Function

namespace Erdos1095.Effective

open Finset Sieve

noncomputable section

def primeProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

lemma primeProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < primeProduct P :=
  Finset.prod_pos fun p hp => (hP p hp).pos

lemma primeProduct_dvd_lcm {k : ℕ} {P : Finset ℕ} (hP : P ⊆ k.primesLE) :
    primeProduct P ∣ Nat.lcmUpto k := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    change IsRelPrime p q
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.mem_primesLE.mp (hP hp)).2 (Nat.mem_primesLE.mp (hP hq)).2).mpr hpq)
  · intro p hp
    have hp' := Nat.mem_primesLE.mp (hP hp)
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp'.2.one_le, hp'.1⟩)

lemma factorization_primeProduct {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (p : ℕ) : (primeProduct P).factorization p = if p ∈ P then 1 else 0 := by
  rw [primeProduct, Nat.factorization_prod_apply (fun q hq => (hP q hq).ne_zero)]
  calc
    _ = ∑ q ∈ P, if q = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hP q hq).factorization]
      simp [Finsupp.single_apply]
    _ = _ := by simp [eq_comm]

def sievePrimes (k y : ℕ) : Finset ℕ := k.primesLE \ y.primesLE

structure Ready (k y : ℕ) (P : Finset ℕ) : Prop where
  removed_active : P ⊆ sievePrimes k y
  removed_top : ∀ p ∈ P, k < 2 * p
  active_square : ∀ p ∈ sievePrimes k y, k < p * p

def modifiedModulus (k y : ℕ) (P : Finset ℕ) : ℕ :=
  (Nat.lcmUpto k * primeProduct y.primesLE) / primeProduct P

variable {k y : ℕ} {P : Finset ℕ}

lemma removed_prime (h : Ready k y P) {p : ℕ} (hp : p ∈ P) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (h.removed_active hp)).1).2

lemma removedProduct_dvd (h : Ready k y P) :
    primeProduct P ∣ Nat.lcmUpto k :=
  primeProduct_dvd_lcm (fun _ hp => (Finset.mem_sdiff.mp (h.removed_active hp)).1)

lemma smallProduct_pos (y : ℕ) : 0 < primeProduct y.primesLE :=
  primeProduct_pos fun _ hp => (Nat.mem_primesLE.mp hp).2

lemma modifiedModulus_mul (h : Ready k y P) :
    modifiedModulus k y P * primeProduct P = Nat.lcmUpto k * primeProduct y.primesLE :=
  Nat.div_mul_cancel ((removedProduct_dvd h).trans (dvd_mul_right _ _))

lemma modifiedModulus_pos (h : Ready k y P) : 0 < modifiedModulus k y P := by
  by_contra! he
  have hmul := modifiedModulus_mul h
  rw [Nat.le_zero.mp he, zero_mul] at hmul
  exact (Nat.mul_pos (Nat.lcmUpto_pos k) (smallProduct_pos y)).ne' hmul.symm

lemma factorization_modifiedModulus (h : Ready k y P) {p : ℕ} (hp : p.Prime) :
    (modifiedModulus k y P).factorization p =
      p.log k + (if p ∈ y.primesLE then 1 else 0) - (if p ∈ P then 1 else 0) := by
  rw [modifiedModulus, Nat.factorization_div ((removedProduct_dvd h).trans (dvd_mul_right _ _)),
    Nat.factorization_mul (Nat.lcmUpto_ne_zero k) (smallProduct_pos y).ne',
    Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Nat.factorization_lcmUpto k hp,
    factorization_primeProduct (fun _ hq => (Nat.mem_primesLE.mp hq).2),
    factorization_primeProduct (fun _ hq => removed_prime h hq)]

lemma small_pow_dvd_modulus (h : Ready k y P) {p : ℕ} (hp : p ∈ y.primesLE) :
    p ^ (p.log k + 1) ∣ modifiedModulus k y P := by
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hnP : p ∉ P := fun hmem => (Finset.mem_sdiff.mp (h.removed_active hmem)).2 hp
  rw [hprime.pow_dvd_iff_le_factorization (modifiedModulus_pos h).ne',
    factorization_modifiedModulus h hprime, ite_eq_left hp, ite_eq_right hnP, Nat.sub_zero]

lemma factorization_active (h : Ready k y P) {p : ℕ} (hp : p ∈ sievePrimes k y) :
    (modifiedModulus k y P).factorization p = if p ∈ P then 0 else 1 := by
  have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  rw [factorization_modifiedModulus h hp'.2, ite_eq_right (Finset.mem_sdiff.mp hp).2,
    Nat.log_eq_one_iff'.mpr ⟨hp'.1, h.active_square p hp⟩]
  split <;> decide


/-- Active sieve primes, above the small-prime cutoff. -/
abbrev SieveIndex (k y : ℕ) := {p : ℕ // p ∈ sievePrimes k y}

instance (k y : ℕ) : DecidableEq (SieveIndex k y) := Classical.decEq _

theorem SieveIndex.prime (i : SieveIndex k y) : i.1.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp i.2).1).2

theorem SieveIndex.le_k (i : SieveIndex k y) : i.1 ≤ k :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp i.2).1).1

theorem removed_v_lt (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∈ P) :
    k - i.1 < i.1 := by
  have htop := h.removed_top i.1 hi
  omega

/-! The residue construction below generalizes Yang’s Erdos1095/Construction/ForbiddenSystem.lean
    (Copyright 2026 Ethan Yang, Apache-2.0) to arbitrary small and removed prime sets. -/

/-- Translate a set of `ZMod q` residues to the canonical `Fin q`
representation used by the finite sieve. -/
def finResidues {q : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) : Finset (Fin q) := by
  let : NeZero q := ⟨hq.ne'⟩
  exact s.image fun z ↦ ⟨z.val, z.val_lt⟩

theorem card_finResidues {q : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) :
    #(finResidues hq s) = #s := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [finResidues, Finset.card_image_iff.mpr]
  intro a _ b _ hab
  exact ZMod.val_injective q (Fin.ext_iff.mp hab)

theorem mem_finResidues_mod_iff {q t : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) :
    (⟨t % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ finResidues hq s ↔ (t : ZMod q) ∈ s := by
  let : NeZero q := ⟨hq.ne'⟩
  constructor
  · rw [finResidues, Finset.mem_image]
    rintro ⟨z, hz, heq⟩
    have hval : z.val = t % q := Fin.ext_iff.mp heq
    have : z = (t : ZMod q) := by
      apply ZMod.val_injective q
      simpa [ZMod.val_natCast] using hval
    simpa [this] using hz
  · intro ht
    rw [finResidues, Finset.mem_image]
    refine ⟨(t : ZMod q), ht, ?_⟩
    apply Fin.ext
    simp [ZMod.val_natCast]

/-- Split a residue modulo `p²` into its high and low base-`p` digits. -/
def finSquareEquiv (p : ℕ) : Fin p × Fin p ≃ Fin (p ^ 2) :=
  (finProdFinEquiv : Fin p × Fin p ≃ Fin (p * p)).trans
    (finCongr (pow_two p).symm)

@[simp] theorem finSquareEquiv_symm_snd_val {p : ℕ} (x : Fin (p ^ 2)) :
    ((finSquareEquiv p).symm x).2.val = x.val % p := by
  simp [finSquareEquiv, finProdFinEquiv]

/-- Lift a set modulo `p` to all of its residue classes modulo `p²`.
The second coordinate is the low digit, so reduction modulo `p` recovers the
original set. -/
def middleLift {p : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    Finset (Fin (p ^ 2)) :=
  ((Finset.univ : Finset (Fin p)) ×ˢ finResidues hp s).map
    (finSquareEquiv p).toEmbedding

theorem card_middleLift {p : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    #(middleLift hp s) = p * #s := by
  rw [middleLift, Finset.card_map, Finset.card_product, card_finResidues]
  simp

theorem mem_middleLift_mod_iff {p t : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    (⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩ : Fin (p ^ 2)) ∈ middleLift hp s ↔
      (t : ZMod p) ∈ s := by
  let : NeZero p := ⟨hp.ne'⟩
  let x : Fin (p ^ 2) := ⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩
  let ab : Fin p × Fin p := (finSquareEquiv p).symm x
  have hmem : x ∈ middleLift hp s ↔ ab.2 ∈ finResidues hp s := by
    change x ∈ ((Finset.univ : Finset (Fin p)) ×ˢ finResidues hp s).map
      (finSquareEquiv p).toEmbedding ↔ _
    constructor
    · intro hx
      obtain ⟨y, hy, hey⟩ := Finset.mem_map.mp hx
      have hyeq : y = ab := by
        apply (finSquareEquiv p).injective
        simpa [ab] using hey
      rw [hyeq] at hy
      exact (Finset.mem_product.mp hy).2
    · intro hb
      apply Finset.mem_map.mpr
      refine ⟨ab, Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
      simp [ab]
  have hab : ab.2.val = t % p := by
    rw [show ab.2.val = x.val % p from finSquareEquiv_symm_snd_val x]
    dsimp [x]
    exact Nat.mod_mod_of_dvd t (dvd_pow_self p (by norm_num))
  have hbase : ab.2 ∈ finResidues hp s ↔ (ab.2.val : ZMod p) ∈ s := by
    have hm := mem_finResidues_mod_iff (t := ab.2.val) hp s
    simpa [Nat.mod_eq_of_lt ab.2.isLt] using hm
  rw [show (⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩ : Fin (p ^ 2)) = x from rfl,
    hmem, hbase]
  have hz : (ab.2.val : ZMod p) = (t : ZMod p) := by
    apply ZMod.val_injective p
    simp [ZMod.val_natCast, hab]
  rw [hz]

theorem middle_factorization (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    (modifiedModulus k y P).factorization i.1 = 1 := by
  rw [factorization_active h i.2, ite_eq_right hrem]

theorem middle_dvd (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    i.1 ∣ modifiedModulus k y P := by
  rw [i.prime.dvd_iff_one_le_factorization (modifiedModulus_pos h).ne',
    middle_factorization h i hrem]

/-- The natural cofactor `M/p` for a middle prime. -/
def middleCofactor (P : Finset ℕ) (i : SieveIndex k y) : ℕ :=
  modifiedModulus k y P / i.1

theorem modifiedModulus_eq_mul_middleCofactor (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    modifiedModulus k y P = i.1 * middleCofactor P i := by
  exact (Nat.mul_div_cancel' (middle_dvd h i hrem)).symm

theorem middle_not_dvd_cofactor (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    ¬ i.1 ∣ middleCofactor P i := by
  intro hdvd
  have hp2 : i.1 ^ 2 ∣ modifiedModulus k y P := by
    obtain ⟨d, hd⟩ := hdvd
    refine ⟨d, ?_⟩
    rw [modifiedModulus_eq_mul_middleCofactor h i hrem, hd, pow_two]
    ring
  have := (i.prime.pow_dvd_iff_le_factorization (modifiedModulus_pos h).ne').1 hp2
  rw [middle_factorization h i hrem] at this
  omega

theorem middleCofactor_coprime (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    Nat.Coprime (middleCofactor P i) i.1 := by
  rw [Nat.coprime_comm, i.prime.coprime_iff_not_dvd]
  exact middle_not_dvd_cofactor h i hrem

/-- The nonzero middle cofactor as a unit modulo `p`. -/
def middleUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∉ P) : (ZMod i.1)ˣ :=
  ZMod.unitOfCoprime (middleCofactor P i) (middleCofactor_coprime h i hrem)

@[simp] theorem coe_middleUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∉ P) :
    ((middleUnit h i hrem : (ZMod i.1)ˣ) : ZMod i.1) = middleCofactor P i :=
  ZMod.coe_unitOfCoprime _ _

theorem removed_not_dvd (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    ¬ i.1 ∣ modifiedModulus k y P := by
  rw [i.prime.dvd_iff_one_le_factorization (modifiedModulus_pos h).ne',
    factorization_active h i.2, ite_eq_left hrem]
  decide

theorem modified_coprime_removed_sq (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    Nat.Coprime (modifiedModulus k y P) (i.1 ^ 2) := by
  have hp : Nat.Coprime (modifiedModulus k y P) i.1 := by
    rw [Nat.coprime_comm, i.prime.coprime_iff_not_dvd]
    exact removed_not_dvd h i hrem
  exact hp.pow_right 2

/-- The modified modulus as a unit modulo `p²` for a removed prime. -/
def removedUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∈ P) : (ZMod (i.1 ^ 2))ˣ :=
  ZMod.unitOfCoprime (modifiedModulus k y P) (modified_coprime_removed_sq h i hrem)

@[simp] theorem coe_removedUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∈ P) :
    ((removedUnit h i hrem : (ZMod (i.1 ^ 2))ˣ) : ZMod (i.1 ^ 2)) =
      modifiedModulus k y P :=
  ZMod.coe_unitOfCoprime _ _

/-- The modulus attached to an active prime. -/
abbrev sieveModulus (i : SieveIndex k y) : ℕ :=
  i.1 ^ 2

/-- The actual forbidden multiplier classes. -/
def sieveForbidden (h : Ready k y P) (i : SieveIndex k y) :
    Finset (Fin (sieveModulus i)) := by
  classical
  by_cases hrem : i.1 ∈ P
  · simp only [sieveModulus]
    exact finResidues (pow_pos i.prime.pos 2)
      (topForbidden i.1 (k - i.1) i.prime.pos (removedUnit h i hrem))
  · simp only [sieveModulus]
    exact middleLift i.prime.pos
      (middleForbidden i.1 (k / i.1) (middleUnit h i hrem))

/-- The residue system consumed by the unconditional finite sieve. -/
def residueSystem (h : Ready k y P) :
    ResidueSystem (SieveIndex k y) where
  modulus := sieveModulus
  modulus_pos i := pow_pos i.prime.pos 2
  forbidden := sieveForbidden h
  pairwise_coprime := by
    intro i j hij
    have hijv : i.1 ≠ j.1 := fun heq ↦ hij (Subtype.ext heq)
    have hcop := (Nat.coprime_primes i.prime j.prime).2 hijv
    dsimp only [Function.onFun, sieveModulus]
    exact hcop.pow 2 2

/-- All indices are active; `attach` is the finite sieve index set. -/
def sieveIndices (k y : ℕ) : Finset (SieveIndex k y) := (sievePrimes k y).attach

@[simp] theorem mem_sieveIndices (i : SieveIndex k y) :
    i ∈ sieveIndices k y := Finset.mem_attach _ _

@[simp] theorem card_sieveIndices (k y : ℕ) :
    #(sieveIndices k y) = #(sievePrimes k y) := Finset.card_attach

theorem card_sieveIndices_le (k : ℕ) : #(sieveIndices k y) ≤ k := by
  rw [card_sieveIndices]
  apply (Finset.card_le_card ?_).trans_eq
    (show #(Finset.Icc 1 k) = k by simp)
  intro p hp
  have hdata := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  exact Finset.mem_Icc.mpr ⟨hdata.2.one_le, hdata.1⟩

theorem middle_u_lt (h : Ready k y P) (i : SieveIndex k y) :
    k / i.1 < i.1 := by
  rw [Nat.div_lt_iff_lt_mul i.prime.pos]
  exact h.active_square i.1 i.2

theorem card_sieveForbidden_middle (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    #(sieveForbidden h i) = i.1 * (k / i.1) := by
  unfold sieveForbidden
  split
  · contradiction
  · simp only [id_eq]
    rw [card_middleLift, card_middleForbidden (middle_u_lt h i)]

theorem card_sieveForbidden_removed (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    #(sieveForbidden h i) =
      i.1 * (k - i.1) + i.1 - (k - i.1) := by
  unfold sieveForbidden
  split
  · simp only [id_eq]
    rw [card_finResidues,
      card_topForbidden_eq i.prime.pos (removed_v_lt h i hrem)]
  · contradiction

theorem sieveDensity_middle (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    (residueSystem h).density i = (k / i.1 : ℕ) / (i.1 : ℝ) := by
  rw [ResidueSystem.density]
  change (#(sieveForbidden h i) : ℝ) / sieveModulus i = _
  rw [card_sieveForbidden_middle h i hrem, sieveModulus]
  push_cast
  field_simp

theorem sieveDensity_removed (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    (residueSystem h).density i =
      (i.1 * (k - i.1) + i.1 - (k - i.1) : ℕ) / (i.1 ^ 2 : ℝ) := by
  rw [ResidueSystem.density]
  change (#(sieveForbidden h i) : ℝ) / sieveModulus i = _
  rw [card_sieveForbidden_removed h i hrem, sieveModulus]
  norm_cast

theorem card_sieveForbidden_le_sq (_hk : 1 ≤ k)
    (h : Ready k y P) (i : SieveIndex k y) :
    #(sieveForbidden h i) ≤ k ^ 2 := by
  have hcard := (residueSystem h).card_forbidden_le_modulus i
  change #(sieveForbidden h i) ≤ k ^ 2
  apply hcard.trans
  change sieveModulus i ≤ k ^ 2
  exact Nat.pow_le_pow_left i.le_k 2

/-- A singleton sieve hit is exactly divisibility by its active prime. -/
theorem hits_singleton_iff_dvd_choose {t : ℕ} (h : Ready k y P)
    (ht : 0 < t) (i : SieveIndex k y) :
    (residueSystem h).Hits {i} t ↔
      i.1 ∣ (modifiedModulus k y P * t - 1).choose k := by
  rw [(residueSystem h).hits_singleton_iff]
  change (⟨t % sieveModulus i, Nat.mod_lt _ (by
      exact (residueSystem h).modulus_pos i)⟩ : Fin (sieveModulus i)) ∈
        sieveForbidden h i ↔ _
  have hMt : 0 < modifiedModulus k y P * t := Nat.mul_pos (modifiedModulus_pos h) ht
  by_cases hrem : i.1 ∈ P
  · simp only [sieveModulus, sieveForbidden, hrem, id_eq]
    change (⟨t % (i.1 ^ 2), Nat.mod_lt _ (pow_pos i.prime.pos 2)⟩ : Fin (i.1 ^ 2)) ∈
        finResidues (pow_pos i.prime.pos 2)
          (topForbidden i.1 (k - i.1) i.prime.pos (removedUnit h i hrem)) ↔ _
    rw [mem_finResidues_mod_iff]
    have hipk : i.1 ≤ k := i.le_k
    exact (prime_dvd_choose_iff_topForbidden_mul i.prime (removed_v_lt h i hrem)
      (by omega) (removedUnit h i hrem)
      (by simp) hMt rfl).symm
  · simp only [sieveModulus, sieveForbidden, hrem, id_eq]
    change (⟨t % (i.1 ^ 2), Nat.mod_lt _ (pow_pos i.prime.pos 2)⟩ : Fin (i.1 ^ 2)) ∈
        middleLift i.prime.pos
          (middleForbidden i.1 (k / i.1) (middleUnit h i hrem)) ↔ _
    rw [mem_middleLift_mod_iff]
    exact (prime_dvd_choose_iff_middleForbidden_mul i.prime
      (by simpa [pow_two] using h.active_square i.1 i.2) rfl (middle_u_lt h i)
      (middleUnit h i hrem) (modifiedModulus_eq_mul_middleCofactor h i hrem)
      hMt rfl (by simp)).symm

lemma small_witness_bound (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k) :
    k + 2 < modifiedModulus k y P := by
  have hp2 : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hp3 : 3 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_three⟩
  have hd2 := small_pow_dvd_modulus h hp2
  have hd3 := small_pow_dvd_modulus h hp3
  have hcop := ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow
    ((2 : ℕ).log k + 1) ((3 : ℕ).log k + 1)
  have hsize := Nat.le_of_dvd (modifiedModulus_pos h) (hcop.mul_dvd_of_dvd_of_dvd hd2 hd3)
  have hpow2 : k < 2 ^ ((2 : ℕ).log k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hpow3 : 3 ≤ 3 ^ ((3 : ℕ).log k + 1) := by
    rw [pow_succ]; have : 0 < 3 ^ (3 : ℕ).log k := by positivity
    omega
  have htimes := Nat.mul_le_mul_left (2 ^ ((2 : ℕ).log k + 1)) hpow3
  omega

lemma witness_of_survivor {T : ℕ} (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P)
    (hs : 0 < (residueSystem h).survivorCount (sieveIndices k y) T) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  classical
  rw [ResidueSystem.survivorCount] at hs
  have hnonempty := Finset.card_pos.mp hs
  obtain ⟨t, ht⟩ := hnonempty
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  let B := modifiedModulus k y P
  have htpos : 0 < t := ht.1.1
  have hBpos : 0 < B := modifiedModulus_pos h
  have hBtpos : 0 < B * t := Nat.mul_pos hBpos htpos
  refine ⟨B * t - 1, ?_, ?_, ?_⟩
  · have hB := small_witness_bound h hy hk
    have hmul : B ≤ B * t := by simpa using Nat.mul_le_mul_left B htpos
    change k + 2 < B at hB
    omega
  · have hprod : B * (t * primeProduct y.primesLE) ≤ B * primeProduct P :=
      Nat.mul_le_mul_left B ((Nat.mul_le_mul_right _ ht.1.2).trans hT)
    rw [← Nat.mul_assoc, show B * primeProduct P = _ from modifiedModulus_mul h] at hprod
    have hsize : B * t ≤ Nat.lcmUpto k := Nat.le_of_mul_le_mul_right hprod (smallProduct_pos y)
    omega
  · intro p hp hpd
    by_contra! hpk
    by_cases hsmall : p ∈ y.primesLE
    · exact prime_not_dvd_choose_mul_sub_one hp (Nat.lt_pow_succ_log_self hp.one_lt k)
        (small_pow_dvd_modulus h hsmall) hBtpos rfl hpd
    · let i : SieveIndex k y := ⟨p, Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpk, hp⟩, hsmall⟩⟩
      exact ht.2 i (mem_sieveIndices i) ((hits_singleton_iff_dvd_choose h htpos i).mpr hpd)

/-- A numerical sieve inequality suffices for a witness below the original lcm. -/

lemma sieveError_le_exp_density {ι : Type*} [DecidableEq ι]
    (sys : ResidueSystem ι) (I : Finset ι) (J : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hmod : ∀ i ∈ I, (sys.modulus i : ℝ) ≤ B) :
    (sys.sieveError I J : ℝ) ≤ B ^ J * Real.exp (sys.totalDensity I) := by
  classical
  rw [sys.sieveError_eq_sum_degrees]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (sys.totalDensity_nonneg I) (J + 1)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hdegreeJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsum : (∑ S ∈ I.powersetCard j, (sys.forbiddenProduct S : ℝ)) ≤
      B ^ J * sys.elementaryDensity I j := by
    rw [ResidueSystem.elementaryDensity, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hprod : (sys.combinedModulus S : ℝ) ≤ B ^ J := by
      rw [ResidueSystem.combinedModulus, Nat.cast_prod]
      calc
        (∏ i ∈ S, (sys.modulus i : ℝ)) ≤ ∏ _i ∈ S, B := by
          apply Finset.prod_le_prod₀
          · intro i _; positivity
          · intro i hi; exact hmod i (hsub hi)
        _ = B ^ j := by simp [hcard]
        _ ≤ B ^ J := pow_le_pow_right₀ hB hdegreeJ
    have hmodpos : (0 : ℝ) < sys.combinedModulus S := by
      exact_mod_cast sys.combinedModulus_pos S
    rw [sys.densityProduct_eq, ← mul_div_assoc, le_div_iff₀ hmodpos, mul_comm (B ^ J)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (sys.elementaryDensity_le_pow_div_factorial I j) (by positivity))
lemma witness_of_sieve_bound {T J : ℕ} {M : ℝ}
    (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P) (hJ : Odd J)
    (hhalf : ∀ i ∈ sieveIndices k y, (residueSystem h).density i ≤ 1 / 2)
    (hM : (residueSystem h).totalDensity (sieveIndices k y) ≤ M)
    (hnum : (k : ℝ) ^ (2 * J) * Real.exp M +
      (T : ℝ) * (M ^ (J + 1) / (J + 1).factorial) < (T : ℝ) * Real.exp (-2 * M)) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let sys := residueSystem h
  let I := sieveIndices k y
  have hMnonneg : 0 ≤ M := (sys.totalDensity_nonneg I).trans hM
  have hpow : sys.totalDensity I ^ (J + 1) / (J + 1).factorial ≤
      M ^ (J + 1) / (J + 1).factorial := by
    gcongr
    exact sys.totalDensity_nonneg I
  have hexp : Real.exp (-2 * M) ≤ Real.exp (-2 * sys.totalDensity I) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hs := sys.finiteSieve_exp_lower I T hJ hhalf
  have herrR := sieveError_le_exp_density sys I J
    (B := (k : ℝ) ^ 2) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k)))
    (fun i _ => by exact_mod_cast Nat.pow_le_pow_left i.le_k 2)
  rw [← pow_mul] at herrR
  have herrM := herrR.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hM) (by positivity : 0 ≤ (k : ℝ) ^ (2 * J)))
  have hpos : (0 : ℝ) < sys.survivorCount I T := by
    have hTnonneg : (0 : ℝ) ≤ T := by positivity
    have hcomp := mul_le_mul_of_nonneg_left (sub_le_sub hexp hpow) hTnonneg
    nlinarith only [hnum, hs, herrM, hcomp]
  exact witness_of_survivor h hy hk hT (by exact_mod_cast hpos)

lemma factorial_tail_six (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (6 * m) / (6 * m).factorial ≤ (2 : ℝ)⁻¹ ^ (6 * m) := by
  let N := 6 * m
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (0 : ℝ) ≤ m := by positivity
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * N) := by simpa using Real.sqrt_le_sqrt hpi
  have hbase : (2 : ℝ) * m ≤ (N : ℝ) / Real.exp 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hmr]
  have hpnonneg : 0 ≤ ((N : ℝ) / Real.exp 1) ^ N := by positivity
  have hlow : ((2 : ℝ) * m) ^ N ≤ N.factorial := by
    calc
      _ ≤ ((N : ℝ) / Real.exp 1) ^ N := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt hpnonneg
      _ ≤ _ := Stirling.le_factorial_stirling N
  change (m : ℝ) ^ N / N.factorial ≤ (2 : ℝ)⁻¹ ^ N
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) * m) ^ N := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

lemma exp_mul_nat_le_pow_two (a b : ℝ) (m n : ℕ)
    (hb : a ≤ b * Real.log 2) (hn : (n : ℝ) = b * m) :
    Real.exp (a * (m : ℝ)) ≤ (2 : ℝ) ^ n := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [hn]
  nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) m)]

lemma numeric_sieve_bound {k m H J : ℕ} (hm : 1 ≤ m)
    (hJ : J + 1 = 6 * m) (hH : 2 * J * ((2 : ℕ).log k + 1) + 5 * m + 2 ≤ H) :
    (k : ℝ) ^ (2 * J) * Real.exp m +
      (2 : ℝ) ^ H * ((m : ℝ) ^ (J + 1) / (J + 1).factorial) <
      (2 : ℝ) ^ H * Real.exp (-2 * (m : ℝ)) := by
  let L := (2 : ℕ).log k + 1
  have hk : (k : ℝ) ≤ 2 ^ L := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) k).le
  have hkpow : (k : ℝ) ^ (2 * J) ≤ (2 : ℝ) ^ (2 * J * L) := by
    calc
      _ ≤ ((2 : ℝ) ^ L) ^ (2 * J) := pow_le_pow_left₀ (Nat.cast_nonneg k) hk _
      _ = _ := by rw [← pow_mul, mul_comm L]
  have e3 : Real.exp (3 * (m : ℝ)) ≤ (2 : ℝ) ^ (5 * m) :=
    exp_mul_nat_le_pow_two 3 5 m _ (by linarith [Real.log_two_gt_d9]) (by push_cast; rfl)
  have e2 : Real.exp (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (3 * m) :=
    exp_mul_nat_le_pow_two 2 3 m _ (by linarith [Real.log_two_gt_d9]) (by push_cast; rfl)
  have tail := factorial_tail_six m hm
  have hdisc : (k : ℝ) ^ (2 * J) * Real.exp (3 * (m : ℝ)) ≤ (2 : ℝ) ^ H / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ (2 : ℝ) ^ (2 * J * L) * 2 ^ (5 * m) * 2 ^ 2 := by
        norm_num; gcongr
      _ = (2 : ℝ) ^ (2 * J * L + 5 * m + 2) := by simp only [pow_add]
      _ ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) hH
  have htail : ((m : ℝ) ^ (J + 1) / (J + 1).factorial) * Real.exp (2 * (m : ℝ)) ≤ 1 / 4 := by
    rw [hJ]
    calc
      _ ≤ (2 : ℝ)⁻¹ ^ (6 * m) * 2 ^ (3 * m) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (3 * m) := by
        rw [show 6 * m = 3 * m + 3 * m by omega, pow_add, mul_assoc, inv_pow,
          inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by norm_num
  refine lt_of_mul_lt_mul_right (a := Real.exp (2 * (m : ℝ))) ?_ (Real.exp_nonneg _)
  rw [add_mul, mul_assoc, ← Real.exp_add, show (m : ℝ) + 2 * m = 3 * m by ring,
    mul_assoc, mul_assoc, ← Real.exp_add, show (-2 : ℝ) * m + 2 * m = 0 by ring,
    Real.exp_zero, mul_one]
  have ht := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 2 ^ H by positivity)
  linarith [show (0 : ℝ) < 2 ^ H by positivity]

lemma middle_density_le (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∉ P) :
    (residueSystem h).density i ≤ (k : ℝ) / (i.1 : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  rw [sieveDensity_middle h i hi, div_le_div_iff₀ hp (sq_pos_of_pos hp)]
  have hdiv : (↑(k / i.1) : ℝ) * (i.1 : ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k i.1
  nlinarith [mul_le_mul_of_nonneg_right hdiv hp.le]

lemma removed_density_le (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∈ P) :
    (residueSystem h).density i ≤ ((k : ℝ) + 1) / i.1 - 1 := by
  rw [sieveDensity_removed h i hi]
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  have hnum : (↑(i.1 * (k - i.1) + i.1 - (k - i.1)) : ℝ) ≤
      (i.1 : ℝ) * ((k : ℝ) - i.1 + 1) := by
    have hsub := Nat.sub_le (i.1 * (k - i.1) + i.1) (k - i.1)
    calc
      _ ≤ (↑(i.1 * (k - i.1) + i.1) : ℝ) := by exact_mod_cast hsub
      _ = _ := by push_cast [Nat.cast_sub i.le_k]; ring
  calc
    _ ≤ (i.1 : ℝ) * ((k : ℝ) - i.1 + 1) / (i.1 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp; ring

lemma sieve_density_half (h : Ready k y P)
    (hsq : ∀ p ∈ sievePrimes k y, 2 * k ≤ p * p)
    (htop : ∀ p ∈ P, 2 * (k + 1) ≤ 3 * p) (i : SieveIndex k y) :
    (residueSystem h).density i ≤ 1 / 2 := by
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  by_cases hi : i.1 ∈ P
  · apply (removed_density_le h i hi).trans
    have hineq : (2 : ℝ) * ((k : ℝ) + 1) ≤ 3 * i.1 := by exact_mod_cast htop i.1 hi
    have hdiv : ((k : ℝ) + 1) / (i.1 : ℝ) ≤ 3 / 2 := by
      exact (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · apply (middle_density_le h i hi).trans
    have hineq : (2 : ℝ) * k ≤ i.1 * (i.1 : ℝ) := by exact_mod_cast hsq i.1 i.2
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by linarith [sq (i.1 : ℝ)])

def removedIn (a z : ℕ) : Finset ℕ := a.primesLE \ z.primesLE

lemma block_ready {a b y z k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) (hyz : y ≤ z)
    (hsq : 2 * b < (y + 1) * (y + 1)) (htop : b ≤ 2 * z) :
    Ready k y (removedIn a z) := by
  have data (p : ℕ) (hp : p ∈ removedIn a z) : p.Prime ∧ z < p ∧ p ≤ a := by
    rw [removedIn, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, lt_of_not_ge fun h => hp.2 ⟨h, hp.1.2⟩, hp.1.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hprime, hzp, hpa⟩ := data p hp
    rw [sievePrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨hpa.trans hak, hprime⟩, fun hpy => (hyz.trans_lt hzp).not_ge hpy.1⟩
  · intro p hp
    have hzp := (data p hp).2.1
    omega
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : y < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    have hpstep : y + 1 ≤ p := hlt
    have hmul := Nat.mul_le_mul hpstep hpstep
    omega

lemma block_local_density_le_half {a b y z k : ℕ} (hk : k ≤ b)
    (hsq : 2 * b < (y + 1) * (y + 1)) (hz : 2 * (b + 1) ≤ 3 * (z + 1))
    (h : Ready k y (removedIn a z)) (i : SieveIndex k y) :
    (residueSystem h).density i ≤ 1 / 2 := by
  apply sieve_density_half h _ _ i
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : y < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    have hpstep : y + 1 ≤ p := hlt
    have hmul := Nat.mul_le_mul hpstep hpstep
    omega
  · intro p hp
    have hpdata := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpdata.1).2
    have hlt : z < p := lt_of_not_ge fun hle =>
      hpdata.2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    omega

def densityMajorant (b : ℕ) (P : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ P then ((b : ℝ) + 1) / p - 1 else (b : ℝ) / (p : ℝ) ^ 2

lemma block_total_density_le {b : ℕ} (h : Ready k y P) (hk : k ≤ b)
    (hP : P ⊆ b.primesLE) : (residueSystem h).totalDensity (sieveIndices k y) ≤
      ∑ p ∈ sievePrimes b y, densityMajorant b P p := by
  classical
  unfold ResidueSystem.totalDensity sieveIndices
  calc
    (∑ i ∈ (sievePrimes k y).attach, (residueSystem h).density i) ≤
        ∑ i ∈ (sievePrimes k y).attach, densityMajorant b P (i : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.1 ∈ P
      · rw [densityMajorant, ite_eq_left hi]
        apply (removed_density_le h i hi).trans
        gcongr
      · rw [densityMajorant, ite_eq_right hi]
        apply (middle_density_le h i hi).trans
        gcongr
    _ = ∑ p ∈ sievePrimes k y, densityMajorant b P p := Finset.sum_attach _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpk, hpy⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpk
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hk, hprime⟩, hpy⟩
      · intro p hp _
        by_cases hmem : p ∈ P
        · rw [densityMajorant, ite_eq_left hmem]
          have hpdata := Nat.mem_primesLE.mp (hP hmem)
          have hpos : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
          have hp_le : (p : ℝ) ≤ b := by exact_mod_cast hpdata.1
          apply sub_nonneg.mpr
          apply (le_div_iff₀ hpos).mpr
          linarith
        · rw [densityMajorant, ite_eq_right hmem]
          positivity

lemma pow_log_product_le {S : Finset ℕ} (hpos : ∀ p ∈ S, 0 < p) :
    2 ^ (∑ p ∈ S, (2 : ℕ).log p) ≤ primeProduct S := by
  rw [← Finset.prod_pow_eq_pow_sum, primeProduct]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp =>
    Nat.pow_log_le_self _ (Nat.ne_of_gt (hpos p hp)))

lemma product_le_pow_clog (S : Finset ℕ) :
    primeProduct S ≤ 2 ^ (∑ p ∈ S, (2 : ℕ).clog p) := by
  rw [← Finset.prod_pow_eq_pow_sum, primeProduct]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p _ =>
    Nat.le_pow_clog (by decide) p)

lemma multiplier_fits {P : Finset ℕ} {y H : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hH : H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤ ∑ p ∈ P, (2 : ℕ).log p) :
    2 ^ H * primeProduct y.primesLE ≤ primeProduct P := by
  calc
    _ ≤ 2 ^ H * 2 ^ (∑ p ∈ y.primesLE, (2 : ℕ).clog p) :=
      Nat.mul_le_mul_left _ (product_le_pow_clog _)
    _ ≤ 2 ^ (∑ p ∈ P, (2 : ℕ).log p) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hH
    _ ≤ _ := pow_log_product_le fun p hp => (hP p hp).pos

def roundedQuotient (a d : ℕ) : ℕ := (a + d - 1) / d

lemma le_roundedQuotient {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (roundedQuotient a d : ℕ) := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdecomp := Nat.div_add_mod (a + d - 1) d
  have hmul : a ≤ d * roundedQuotient a d := by
    unfold roundedQuotient
    omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  simpa only [Nat.cast_mul, mul_comm] using (Nat.cast_le.mpr hmul : (a : ℝ) ≤ ↑(d * roundedQuotient a d))

def densityWeight (Q b : ℕ) (P : Finset ℕ) (p : ℕ) : ℕ :=
  if p ∈ P then roundedQuotient (Q * (b + 1)) p - Q
  else roundedQuotient (Q * b) (p * p)

lemma densityMajorant_le_weight {Q b : ℕ} {P : Finset ℕ} {p : ℕ}
    (hQ : 0 < Q) (hp : p ∈ b.primesLE) :
    (Q : ℝ) * densityMajorant b P p ≤ (densityWeight Q b P p : ℕ) := by
  have hpdata := Nat.mem_primesLE.mp hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
  by_cases hmem : p ∈ P
  · rw [densityMajorant, densityWeight, ite_eq_left hmem, ite_eq_left hmem]
    have hround := le_roundedQuotient (a := Q * (b + 1)) hpdata.2.pos
    push_cast at hround
    have hle : (Q : ℝ) ≤ (↑(Q * (b + 1)) : ℝ) / p := by
      apply (le_div_iff₀ hpR).mpr
      push_cast
      gcongr
      exact_mod_cast (hpdata.1.trans (Nat.le_succ b))
    have hQround : Q ≤ roundedQuotient (Q * (b + 1)) p := by
      exact_mod_cast (hle.trans (le_roundedQuotient hpdata.2.pos))
    rw [Nat.cast_sub hQround]
    rw [mul_sub, ← mul_div_assoc, mul_one]
    linarith
  · rw [densityMajorant, densityWeight, ite_eq_right hmem, ite_eq_right hmem, ← mul_div_assoc]
    simpa only [Nat.cast_mul, pow_two] using
      (le_roundedQuotient (a := Q * b) (Nat.mul_pos hpdata.2.pos hpdata.2.pos))

lemma block_density_budget {a b y z k m Q : ℕ} (hQ : 0 < Q)
    (hab : a ≤ b) (hk : k ≤ b) (h : Ready k y (removedIn a z))
    (hweight : ∑ p ∈ sievePrimes b y, densityWeight Q b (removedIn a z) p ≤ m * Q) :
    (residueSystem h).totalDensity (sieveIndices k y) ≤ m := by
  have hP : removedIn a z ⊆ b.primesLE := by
    intro p hp
    obtain ⟨hpa, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hpa.trans hab, hprime⟩
  apply (block_total_density_le h hk hP).trans
  have hscale : (0 : ℝ) < Q := by exact_mod_cast hQ
  apply le_of_mul_le_mul_left _ hscale
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ sievePrimes b y, (densityWeight Q b (removedIn a z) p : ℝ) :=
      Finset.sum_le_sum fun p hp => densityMajorant_le_weight hQ (Finset.mem_sdiff.mp hp).1
    _ ≤ (Q : ℝ) * m := by exact_mod_cast (hweight.trans_eq (Nat.mul_comm m Q))

/-- All assumptions on a block are finite integer inequalities. -/
lemma witnesses_in_block {a b y z m H k Q : ℕ} (hQ : 0 < Q)
    (hak : a ≤ k) (hkb : k ≤ b) (hk : 3 ≤ k) (hy : 3 ≤ y) (hyz : y ≤ z)
    (hsq : 2 * b < (y + 1) * (y + 1)) (htop : b ≤ 2 * z)
    (hhalf : 2 * (b + 1) ≤ 3 * (z + 1)) (hm : 1 ≤ m)
    (hweight : ∑ p ∈ sievePrimes b y, densityWeight Q b (removedIn a z) p ≤ m * Q)
    (hfit : H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤
      ∑ p ∈ removedIn a z, (2 : ℕ).log p)
    (hbits : 2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let h := block_ready hak hkb hyz hsq htop
  let J := 6 * m - 1
  have hJ : J + 1 = 6 * m := by dsimp [J]; omega
  have hodd : Odd J := by
    refine ⟨3 * m - 1, ?_⟩
    dsimp [J]
    omega
  have hlog : (2 : ℕ).log k ≤ (2 : ℕ).log b := Nat.log_mono_right hkb
  have hbudget : 2 * J * ((2 : ℕ).log k + 1) + 5 * m + 2 ≤ H := by
    apply le_trans _ hbits
    dsimp [J]
    gcongr
  have hnum := numeric_sieve_bound hm hJ hbudget
  exact witness_of_sieve_bound h hy hk
    (multiplier_fits (fun _ hp => removed_prime h hp) hfit) hodd
    (fun i _ => block_local_density_le_half hkb hsq hhalf h i)
    (block_density_budget hQ (hak.trans hkb) hkb h hweight)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnum)

def primesAbove (a z : ℕ) : List ℕ :=
  (certificatePrimes a).filter (fun p => z < p)

lemma primesAbove_eq (a z : ℕ) : (primesAbove a z).toFinset = a.primesLE \ z.primesLE := by
  ext p
  simp only [primesAbove, List.mem_toFinset, List.mem_filter, certificatePrimes_mem,
    decide_eq_true_eq, Finset.mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp]

lemma sum_primesAbove (a z : ℕ) (f : ℕ → ℕ) :
    ((primesAbove a z).map f).sum = ∑ p ∈ a.primesLE \ z.primesLE, f p := by
  have hn : (primesAbove a z).Nodup := (certificatePrimes_nodup a).filter _
  rw [← List.sum_toFinset f hn, primesAbove_eq]

lemma sum_certificatePrimes (a : ℕ) (f : ℕ → ℕ) :
    ((certificatePrimes a).map f).sum = ∑ p ∈ a.primesLE, f p := by
  rw [← List.sum_toFinset f (certificatePrimes_nodup a)]
  congr 1
  ext p
  simp [certificatePrimes_mem]

structure BlockCertificate where
  lo : ℕ
  hi : ℕ
  smallCutoff : ℕ
  removedCutoff : ℕ
  densityBound : ℕ
  multiplierBits : ℕ

def blockPrecision : ℕ := 2 ^ 48

def blockWeight (row : BlockCertificate) (p : ℕ) : ℕ :=
  if row.removedCutoff < p ∧ p ≤ row.lo then
    roundedQuotient (blockPrecision * (row.hi + 1)) p - blockPrecision
  else roundedQuotient (blockPrecision * row.hi) (p * p)

def checkBlock (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (((primesAbove b y).map (blockWeight row)).sum ≤ m * blockPrecision) &&
  decide (H + ((certificatePrimes y).map ((2 : ℕ).clog)).sum ≤
    ((primesAbove a z).map ((2 : ℕ).log)).sum)

lemma checkBlock_sound {row : BlockCertificate} {k : ℕ}
    (hc : checkBlock row = true) (ha : row.lo ≤ k) (hb : k ≤ row.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, sum_primesAbove,
    sum_certificatePrimes] at hc
  obtain ⟨⟨⟨h3, hab, hy, hyz, hsq, htop, hhalf, hm, hbits⟩, hw⟩, hfit⟩ := hc
  change a ≤ k at ha
  change k ≤ b at hb
  apply witnesses_in_block (show 0 < blockPrecision by decide) ha hb (h3.trans ha)
    hy hyz hsq htop hhalf hm _ hfit hbits
  refine le_trans ?_ hw
  unfold sievePrimes
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hmem : p ∈ removedIn a z ↔ z < p ∧ p ≤ a := by
    simp only [removedIn, Finset.mem_sdiff, Nat.mem_primesLE, hprime, and_true]
    omega
  simp [densityWeight, blockWeight, hmem]

lemma certificatePrimes_filter {a B : ℕ} (ha : a ≤ B) :
    (certificatePrimes B).filter (fun p => p ≤ a) = certificatePrimes a := by
  simp only [certificatePrimes, List.filter_filter]
  have hr : List.range (B + 1) = List.range (a + 1) ++
      List.range' (a + 1) (B - a) := by
    simp only [List.range_eq_range']
    have h := List.range'_append (s := 0) (m := a + 1) (n := B - a) (step := 1)
    simpa [show a + 1 + (B - a) = B + 1 by omega] using h.symm
  rw [hr, List.filter_append]
  have hleft : (List.range (a + 1)).filter (fun p => decide (p ≤ a) && decide p.Prime) =
      (List.range (a + 1)).filter (fun p => decide p.Prime) := by
    apply List.filter_congr
    intro p hp
    have hle : p ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hp)
    simp [hle]
  rw [hleft]
  suffices hnil : (List.range' (a + 1) (B - a)).filter
      (fun p => decide (p ≤ a) && decide p.Prime) = [] by simp [hnil]
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp hp
  have hnot : ¬p ≤ a := by omega
  simp [hnot]

def sumFilteredNat (xs : List ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ :=
  xs.foldl (fun total p => if keep p then total + f p else total) 0

lemma sumFilteredNat_eq (xs : List ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) :
    sumFilteredNat xs keep f = ((xs.filter keep).map f).sum := by
  rw [List.sum_eq_foldl_nat, List.foldl_map, List.foldl_filter]
  rfl

def sumPrimeInterval (lo hi : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, p :: rest =>
    if hi < p then acc
    else sumPrimeInterval lo hi f (if lo ≤ p then acc + f p else acc) rest

lemma sumPrimeInterval_eq {xs : List ℕ} (hsorted : xs.Pairwise (· ≤ ·))
    (lo hi : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    sumPrimeInterval lo hi f acc xs =
      xs.foldl (fun total p => if lo ≤ p ∧ p ≤ hi then total + f p else total) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hsorted
    by_cases hp : hi < p
    · rw [sumPrimeInterval, ite_eq_left hp]
      simp only [List.foldl_cons, not_le.mpr hp, and_false, ite_false]
      have hfilter : rest.filter (fun q => decide (lo ≤ q ∧ q ≤ hi)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have hqnot : ¬q ≤ hi := not_le.mpr (hp.trans_le (hall q hq))
        simp [hqnot]
      have heq : (fun total q => if lo ≤ q ∧ q ≤ hi then total + f q else total) =
          (fun total q => if decide (lo ≤ q ∧ q ≤ hi) then total + f q else total) := by
        funext total q
        simp
      rw [heq, ← List.foldl_filter, hfilter]
      rfl
    · rw [sumPrimeInterval, ite_eq_right hp, ih hrest]
      simp [not_lt.mp hp]

def checkBlockWithPrimes (primes : List ℕ) (B : ℕ) (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (sumFilteredNat primes (fun p => decide (y < p) && decide (p ≤ b)) (blockWeight row) ≤ m * blockPrecision) &&
  decide (H + sumFilteredNat primes (fun p => decide (p ≤ y)) ((2 : ℕ).clog) ≤ sumFilteredNat primes (fun p => decide (z < p) && decide (p ≤ a)) ((2 : ℕ).log))

lemma sumPrimeInterval_eq_filtered (xs : List ℕ) (hsorted : xs.Pairwise (· ≤ ·))
    (lo hi : ℕ) (f : ℕ → ℕ) :
    sumPrimeInterval lo hi f 0 xs =
      sumFilteredNat xs (fun p => decide (lo ≤ p) && decide (p ≤ hi)) f := by
  rw [sumPrimeInterval_eq hsorted]
  unfold sumFilteredNat
  congr 1
  funext n p
  by_cases hp : lo ≤ p <;> by_cases hq : p ≤ hi <;> simp [hp, hq]

def checkBlockWithSortedPrimes (primes : List ℕ) (B : ℕ)
    (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (sumPrimeInterval (y + 1) b (blockWeight row) 0 primes ≤ m * blockPrecision) &&
  decide (H + sumPrimeInterval 0 y ((2 : ℕ).clog) 0 primes ≤
    sumPrimeInterval (z + 1) a ((2 : ℕ).log) 0 primes)

lemma checkBlockWithSortedPrimes_eq (primes : List ℕ) (B : ℕ)
    (hsorted : primes.Pairwise (· ≤ ·)) (row : BlockCertificate) :
    checkBlockWithSortedPrimes primes B row = checkBlockWithPrimes primes B row := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlockWithSortedPrimes, checkBlockWithPrimes, sumPrimeInterval_eq_filtered _ hsorted,
    Nat.succ_le_iff, Nat.zero_le, decide_true, Bool.true_and]

lemma certificatePrimes_sorted (B : ℕ) :
    (certificatePrimes B).Pairwise (· ≤ ·) := List.pairwise_le_range.filter _

lemma checkBlockWithPrimes_sound {B : ℕ} {row : BlockCertificate}
    (h : checkBlockWithPrimes (certificatePrimes B) B row = true) : checkBlock row = true := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlockWithPrimes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hb, hy⟩, hs⟩, hw⟩, hf⟩ := h
  rw [sumFilteredNat_eq, ← List.filter_filter, certificatePrimes_filter hb, ← primesAbove] at hw
  rw [sumFilteredNat_eq, sumFilteredNat_eq, ← List.filter_filter,
    certificatePrimes_filter hy, certificatePrimes_filter ha, ← primesAbove] at hf
  simpa only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro hs hw) hf

def checkBlocks (primes : List ℕ) (B finish : ℕ) : ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithPrimes primes B row && checkBlocks primes B finish (row.hi + 1) tail

lemma checkBlocks_sound {B finish start k : ℕ} {rows : List BlockCertificate}
    (h : checkBlocks (certificatePrimes B) B finish start rows = true)
    (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkBlocks] at h; omega
  | cons row rows ih =>
      simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hrow : k ≤ row.hi
      · exact checkBlock_sound (checkBlockWithPrimes_sound h.1.2) (h.1.1.1 ▸ hstart) hrow
      · exact ih h.2 (by omega)

lemma exp_one_div_five_le_exp_neg_three_fifths :
    Real.exp 1 / 5 ≤ Real.exp (-(3 / 5 : ℝ)) := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity : 0 ≤ Real.exp (-(3 / 5 : ℝ)))
  rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3125)).mpr
  have heq : (5 : ℝ) = -3 + 8 := by norm_num
  rw [heq, Real.exp_add]
  have hexp8 : Real.exp 8 ≤ (3125 : ℝ) := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  exact mul_le_mul_of_nonneg_left hexp8 (Real.exp_nonneg _)

lemma factorial_tail_five {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (hdeg : 5 * M ≤ N) : M ^ N / (N.factorial : ℝ) ≤ Real.exp (-3 * M) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbasepos : (0 : ℝ) < (N : ℝ) / Real.exp 1 := by positivity
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * N) := by
    have hp : 1 ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
    simpa using Real.sqrt_le_sqrt hp
  have hfact : ((N : ℝ) / Real.exp 1) ^ N ≤ N.factorial := by
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hbasepos.le N) :
      ((N : ℝ) / Real.exp 1) ^ N ≤ Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N).trans
      (Stirling.le_factorial_stirling N)
  have hr : M / ((N : ℝ) / Real.exp 1) ≤ Real.exp 1 / 5 := by
    apply (div_le_iff₀ hbasepos).mpr
    calc
      _ ≤ (N : ℝ) / 5 := by linarith
      _ = _ := by field_simp
  calc
    _ ≤ M ^ N / ((N : ℝ) / Real.exp 1) ^ N :=
      div_le_div_of_nonneg_left (pow_nonneg hM _) (pow_pos hbasepos _) hfact
    _ = (M / ((N : ℝ) / Real.exp 1)) ^ N := (div_pow ..).symm
    _ ≤ Real.exp (-(3 / 5 : ℝ)) ^ N := pow_le_pow_left₀ (div_nonneg hM hbasepos.le)
      (hr.trans exp_one_div_five_le_exp_neg_three_fifths) _
    _ ≤ Real.exp (-3 * M) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)

lemma witness_of_log_budget {T J : ℕ} {M : ℝ}
    (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P) (hTpos : 0 < T)
    (hJ : Odd J) (hdegree : 5 * M ≤ ((J + 1 : ℕ) : ℝ)) (hM1 : 1 ≤ M)
    (hhalf : ∀ i ∈ sieveIndices k y, (residueSystem h).density i ≤ 1 / 2)
    (hM : (residueSystem h).totalDensity (sieveIndices k y) ≤ M)
    (hlog : ((2 * J : ℕ) : ℝ) * Real.log k + 3 * M + Real.log 2 ≤ Real.log T) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  apply witness_of_sieve_bound h hy hk hT hJ hhalf hM
  have hr := factorial_tail_five (show 0 ≤ M by linarith) (show 1 ≤ J + 1 by omega) hdegree
  have hE : Real.exp (3 * M) * ((k : ℝ) ^ (2 * J) * 2) ≤ T := by
    have h := (Real.le_log_iff_exp_le hTR).mp hlog
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hkR,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hsmall : Real.exp (2 * M) * Real.exp (-3 * M) < 1 / 2 := by
    rw [← Real.exp_add, show 2 * M + -3 * M = -M by ring, Real.exp_neg]
    have he : (2 : ℝ) < Real.exp M := Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr hM1)
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
    simpa using he
  refine lt_of_mul_lt_mul_right (a := Real.exp (2 * M)) ?_ (Real.exp_nonneg _)
  rw [add_mul, mul_assoc, ← Real.exp_add, show M + 2 * M = 3 * M by ring,
    mul_assoc, mul_assoc, ← Real.exp_add, show -2 * M + 2 * M = 0 by ring,
    Real.exp_zero, mul_one]
  have htail : M ^ (J + 1) / ↑(J + 1).factorial * Real.exp (2 * M) < 1 / 2 := by
    calc
      _ ≤ Real.exp (-3 * M) * Real.exp (2 * M) := mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)
      _ < _ := by simpa only [mul_comm] using hsmall
  have htailT := mul_lt_mul_of_pos_left htail hTR
  linarith only [hE, htailT]

lemma log_primeProduct {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    Real.log (primeProduct S : ℝ) = ∑ p ∈ S, Real.log p := by
  rw [primeProduct, Nat.cast_prod, Real.log_prod]
  intro p hmem
  exact Nat.cast_ne_zero.mpr (hp p hmem).ne_zero

lemma log_removedIn {a z : ℕ} (hz : z ≤ a) :
    Real.log (primeProduct (removedIn a z) : ℝ) = Chebyshev.theta a - Chebyshev.theta z := by
  have hsub : z.primesLE ⊆ a.primesLE := by
    intro p hp
    obtain ⟨hple, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hple.trans hz, hprime⟩
  unfold removedIn
  rw [log_primeProduct (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2),
    Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsub

lemma inv_sq_sum_le {y b : ℕ} (hy : 0 < y) (hb : y ≤ b) :
    (∑ n ∈ Finset.Ioc y b, ((n : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ := by
  have htel : (∑ n ∈ Finset.Ioc y b, ((n : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Ioc_succ_top hb]
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hy.trans_le hb
      have hstep : (((b + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (b : ℝ)⁻¹ - ((b + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        nlinarith
      push_cast at hstep ⊢
      linarith
  exact htel.trans (sub_le_self _ (by positivity))

lemma retained_mass_le {b y : ℕ} (hy : 0 < y) (hby : y ≤ b) (P : Finset ℕ) :
    (∑ p ∈ (sievePrimes b y \ P), (b : ℝ) / (p : ℝ) ^ 2) ≤ (b : ℝ) / y := by
  have hsubset : sievePrimes b y \ P ⊆ Finset.Ioc y b := by
    intro p hp
    obtain ⟨hpb, hpy⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpb, hprime⟩ := Nat.mem_primesLE.mp hpb
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hpy (Nat.mem_primesLE.mpr ⟨h, hprime⟩)), hpb⟩
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans
    (inv_sq_sum_le hy hby)

lemma card_removed_log_le {a z : ℕ} (hz : z ≤ a) (hzpos : 0 < z) :
    (#(removedIn a z) : ℝ) * Real.log z ≤ Chebyshev.theta a - Chebyshev.theta z := by
  rw [← log_removedIn hz]
  unfold removedIn
  rw [log_primeProduct (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  have hdata := Finset.mem_sdiff.mp hp
  have hprime := (Nat.mem_primesLE.mp hdata.1).2
  have hzp : z ≤ p := by
    by_contra! h
    exact hdata.2 (Nat.mem_primesLE.mpr ⟨h.le, hprime⟩)
  exact Real.log_le_log (by exact_mod_cast hzpos) (by exact_mod_cast hzp)

lemma block_total_density_le_separated {b : ℕ} (h : Ready k y P) (hk : k ≤ b)
    (hy : 0 < y) (hyb : y ≤ b) {U : ℝ}
    (hU : ∀ p ∈ P, ((b : ℝ) + 1) / p - 1 ≤ U) :
    (residueSystem h).totalDensity (sieveIndices k y) ≤ (b : ℝ) / y + (#P : ℝ) * U := by
  have hsub : P ⊆ sievePrimes b y := by
    intro p hp
    obtain ⟨hpk, hpy⟩ := Finset.mem_sdiff.mp (h.removed_active hp)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpk
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hk, hprime⟩, hpy⟩
  apply (block_total_density_le h hk (fun _ hp => (Finset.mem_sdiff.mp (hsub hp)).1)).trans
  have hsplit := Finset.sum_sdiff (f := densityMajorant b P) hsub
  rw [← hsplit]
  apply add_le_add
  · refine le_trans ?_ (retained_mass_le hy hyb P)
    apply Finset.sum_le_sum
    intro p hp
    rw [densityMajorant, ite_eq_right (Finset.mem_sdiff.mp hp).2]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    rw [densityMajorant, ite_eq_left hp]
    exact hU p hp

lemma log_multiplier_budget {a z y T : ℕ} (hz : z ≤ a)
    (hT : 0 < T)
    (hlog : Real.log T + Chebyshev.theta y ≤ Chebyshev.theta a - Chebyshev.theta z) :
    T * primeProduct y.primesLE ≤ primeProduct (removedIn a z) := by
  have hy := smallProduct_pos y
  have hd := primeProduct_pos (P := removedIn a z) fun _ hp =>
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hyR : (0 : ℝ) < primeProduct y.primesLE := by exact_mod_cast hy
  have hdR : (0 : ℝ) < primeProduct (removedIn a z) := by exact_mod_cast hd
  have hC := log_primeProduct (S := y.primesLE) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hC
  rw [← log_removedIn hz, ← hC, ← Real.log_mul hTp.ne' hyR.ne'] at hlog
  have hfit := (Real.log_le_log_iff (mul_pos hTp hyR) hdR).mp hlog
  exact_mod_cast hfit

lemma large_parameters {k : ℕ} (hk : 4000000 ≤ k) :
    let y := k / 192
    let z := 31 * k / 32
    3 ≤ y ∧ y ≤ z ∧ z ≤ k ∧ 2 * k < (y + 1) * (y + 1) ∧
      k ≤ 2 * z ∧ 2 * (k + 1) ≤ 3 * (z + 1) := by
  let y := k / 192
  let z := 31 * k / 32
  have hylo : 192 * (y + 1) > k := by dsimp [y]; omega
  have hybig : 2 * 192 ≤ y + 1 := by dsimp [y]; omega
  have hmul : 2 * 192 * (y + 1) ≤ (y + 1) * (y + 1) :=
    Nat.mul_le_mul_right _ hybig
  change 3 ≤ y ∧ y ≤ z ∧ z ≤ k ∧ 2 * k < (y + 1) * (y + 1) ∧
    k ≤ 2 * z ∧ 2 * (k + 1) ≤ 3 * (z + 1)
  exact ⟨by dsimp [y]; omega, by dsimp [y, z]; omega, by dsimp [z]; omega,
    (show 2 * k < 2 * 192 * (y + 1) by omega).trans_le hmul,
    by dsimp [z]; omega, by dsimp [z]; omega⟩

lemma odd_degree_from_density {M : ℝ} (hM : 0 ≤ M) :
    ∃ J : ℕ, Odd J ∧ 5 * M ≤ ((J + 1 : ℕ) : ℝ) ∧ (J : ℝ) ≤ 5 * M + 2 := by
  let d : ℕ := ⌈(5 * M - 1) / 2⌉₊
  refine ⟨2 * d + 1, ⟨d, rfl⟩, ?_, ?_⟩
  · have hceil := Nat.le_ceil ((5 * M - 1) / 2)
    push_cast
    linarith
  · by_cases h : 0 ≤ (5 * M - 1) / 2
    · have hceil := Nat.ceil_lt_add_one h
      push_cast
      linarith
    · have hd : d = 0 := by
        apply Nat.le_zero.mp
        apply Nat.ceil_le.mpr
        simpa only [Nat.cast_zero] using le_of_not_ge h
      simp [hd]
      linarith

lemma lower_cutoff_log {k : ℕ} (hk : 4000000 ≤ k) :
    (15 : ℝ) < Real.log (31 * k / 32 : ℕ) := by
  have hN : (3875000 : ℕ) ≤ 31 * k / 32 := by omega
  apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < 31 * k / 32 by omega))).2
  calc
    Real.exp 15 = (Real.exp 1) ^ (15 : ℕ) := by
      simp
    _ ≤ (2.72 : ℝ) ^ (15 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    _ < 3875000 := by norm_num
    _ ≤ (31 * k / 32 : ℕ) := by exact_mod_cast hN

lemma theta_window_from_explicit
    (hθ : ∀ x : ℝ, 3594641 ≤ x → |Chebyshev.theta x - x| ≤ (1 / 5) * x / Real.log x ^ 2)
    {k : ℕ} (hk : 4000000 ≤ k) :
    let z := 31 * k / 32
    (0.0294 : ℝ) * k ≤ Chebyshev.theta k - Chebyshev.theta z ∧
      Chebyshev.theta k - Chebyshev.theta z ≤ (0.0331 : ℝ) * k := by
  let z := 31 * k / 32
  change 0.0294 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z ∧
    Chebyshev.theta k - Chebyshev.theta z ≤ 0.0331 * (k : ℝ)
  have hzN : 3875000 ≤ z := by dsimp [z]; omega
  have hzkN : z ≤ k := by dsimp [z]; omega
  have hlogZ : 15 < Real.log (z : ℝ) := lower_cutoff_log hk
  have hlogK : 15 < Real.log (k : ℝ) := hlogZ.trans_le
    (Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hzkN))
  have hθbound (x : ℝ) (hx : 3594641 ≤ x) (hl : 15 < Real.log x) :
      |Chebyshev.theta x - x| ≤ x / 1125 := by
    apply (hθ x hx).trans
    calc
      _ ≤ (1 / 5) * x / 225 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
      _ = _ := by ring
  have hθz := abs_le.mp (hθbound z (by exact_mod_cast (show 3594641 ≤ z by omega)) hlogZ)
  have hθk := abs_le.mp (hθbound k (by exact_mod_cast (show 3594641 ≤ k by omega)) hlogK)
  have hzlowerN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzupperN : 32 * z ≤ 31 * k := by dsimp [z]; omega
  have hzlower : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzlowerN
  have hzupper : 32 * (z : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hzupperN
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  constructor <;> linarith

lemma log_ratio_bounds {k : ℕ} (hk : 4000000 ≤ k) :
    (15 : ℝ) < Real.log k ∧ Real.log (k : ℝ) / k ≤ 1 / 250000 := by
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 15 < Real.log (k : ℝ) := by
    have hz : 31 * k / 32 ≤ k := by omega
    exact (lower_cutoff_log hk).trans_le
      (Real.log_le_log (by exact_mod_cast (show 0 < 31 * k / 32 by omega)) (by exact_mod_cast hz))
  refine ⟨hlog, ?_⟩
  have hbase : Real.log (4000000 : ℝ) ≤ 16 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4000000)).2
    rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (2.7 : ℝ) ^ (16 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hm : Real.log (k : ℝ) / k ≤ Real.log (4000000 : ℝ) / 4000000 :=
    Real.log_div_self_antitoneOn (show Real.exp 1 ≤ 4000000 by linarith [Real.exp_one_lt_three])
      (show Real.exp 1 ≤ k by linarith [Real.exp_one_lt_three]) hkR
  exact hm.trans (by linarith)

lemma cutoff_log_ratio {k : ℕ} (hk : 4000000 ≤ k) :
    (0.997 : ℝ) * Real.log k ≤ Real.log (31 * k / 32 : ℕ) := by
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  let z := 31 * k / 32
  change _ ≤ Real.log (z : ℝ)
  have hzN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzR : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzN
  have hcut : (0.966 : ℝ) * k ≤ z := by linarith
  have hconst : -(0.04 : ℝ) ≤ Real.log 0.966 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
    nlinarith only [Real.add_one_le_exp (0.04 : ℝ)]
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 0.966) hkpos) hcut
  rw [Real.log_mul (by norm_num) hkpos.ne'] at hlog
  have hl := (log_ratio_bounds hk).1
  linarith

lemma infinite_density_budget {k : ℕ} (hk : 4000000 ≤ k)
    (hw : Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ) ≤ (0.0349 : ℝ) * k)
    (h : Ready k (k / 192) (removedIn k (31 * k / 32))) :
    (residueSystem h).totalDensity (sieveIndices k (k / 192)) ≤
      (0.00191 : ℝ) * k / Real.log k := by
  let y := k / 192
  let z := 31 * k / 32
  let P := removedIn k z
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨hlog, hratio⟩ := log_ratio_bounds hk
  have hlogpos : 0 < Real.log (k : ℝ) := by linarith
  have hzpos : 0 < z := by dsimp [z]; omega
  have hzy : z ≤ k := by dsimp [z]; omega
  have hypos : 0 < y := by dsimp [y]; omega
  have hyk : y ≤ k := by dsimp [y]; omega
  have hyR : (0 : ℝ) < y := by exact_mod_cast hypos
  have hzN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzR : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzN
  have hyN : k ≤ 192 * y + 191 := by dsimp [y]; omega
  have hyRN : (k : ℝ) ≤ 192 * (y : ℝ) + 191 := by exact_mod_cast hyN
  have hym : (191 : ℝ) ≤ y := by exact_mod_cast (show 191 ≤ y by dsimp [y]; omega)
  have hret : (k : ℝ) / y ≤ 193 := (div_le_iff₀ hyR).mpr (by linarith)
  have htop : ∀ p ∈ P, ((k : ℝ) + 1) / p - 1 ≤ 0.0323 := by
    intro p hp
    have hpdata := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpdata.1).2
    have hzp : z < p := lt_of_not_ge fun hle =>
      hpdata.2 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hzpR : (z : ℝ) ≤ p := by exact_mod_cast hzp.le
    have hdiv : ((k : ℝ) + 1) / p ≤ 1.0323 := (div_le_iff₀ hpR).mpr (by linarith)
    linarith
  have hcardlog := (card_removed_log_le hzy hzpos).trans hw
  have hcomparison : 0.997 * Real.log (k : ℝ) ≤ Real.log (z : ℝ) := cutoff_log_ratio hk
  have hun : (0 : ℝ) ≤ #P := by positivity
  have hcard : (#P : ℝ) ≤ 0.0351 * k / Real.log k := by
    apply (le_div_iff₀ hlogpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hcomparison hun
    nlinarith only [hmul, hcardlog, show 0 ≤ (k : ℝ) by positivity]
  have hsum := block_total_density_le_separated h (le_refl k) hypos hyk htop
  have hratio' : Real.log (k : ℝ) ≤ k / 250000 := by
    have hmul := (div_le_iff₀ hkpos).mp hratio
    linarith
  have h193 : (193 : ℝ) ≤ 0.000772 * k / Real.log k := by
    apply (le_div_iff₀ hlogpos).mpr
    linarith
  have hremoved := mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 0.0323)
  have hpositive : (0 : ℝ) ≤ (k : ℝ) / Real.log k := div_nonneg hkpos.le hlogpos.le
  calc
    _ ≤ (k : ℝ) / y + (#P : ℝ) * 0.0323 := hsum
    _ ≤ _ := by
      have hret' := hret.trans h193
      have hretNorm : (k : ℝ) / y ≤ 0.000772 * ((k : ℝ) / Real.log k) := by
        simpa only [mul_div_assoc] using hret'
      have hremovedNorm : (#P : ℝ) * 0.0323 ≤ 0.00113373 * ((k : ℝ) / Real.log k) := by
        convert hremoved using 1; ring
      rw [mul_div_assoc]
      linarith only [hretNorm, hremovedNorm, hpositive]

/-- Effective infinite-range step using the prime weight in a single short interval. -/
lemma witness_infinite_of_theta_window
    (k : ℕ) (hk : 4000000 ≤ k)
    (hwindow : (0.0276 : ℝ) * k ≤ Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ))
    (hwindowUpper : Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ) ≤ (0.0349 : ℝ) * k) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let y := k / 192
  let z := 31 * k / 32
  let M : ℝ := 0.00191 * k / Real.log k
  let q : ℝ := Real.exp (0.0202 * k)
  let T : ℕ := ⌊q⌋₊
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨hlog, hratio⟩ := log_ratio_bounds hk
  have hlogpos : (0 : ℝ) < Real.log k := by linarith
  have hlogub : Real.log (k : ℝ) ≤ k / 250000 := by
    have hm := (div_le_iff₀ hkpos).mp hratio
    linarith
  have hmone : 1 ≤ M := by
    dsimp [M]
    apply (le_div_iff₀ hlogpos).mpr
    linarith
  have hmub : M ≤ (0.00191 / 15 : ℝ) * k := by
    dsimp [M]
    calc
      _ ≤ 0.00191 * (k : ℝ) / 15 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  obtain ⟨hy, hyz, hz, hsq, htop, hhalf⟩ := large_parameters hk
  let h : Ready k y (removedIn k z) :=
    block_ready (le_refl k) (le_refl k) hyz hsq htop
  have hyN : 192 * y ≤ k := by dsimp [y]; omega
  have hyR : 192 * (y : ℝ) ≤ k := by exact_mod_cast hyN
  have hlogFour : Real.log (4 : ℝ) ≤ 1.387 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hsmall : Chebyshev.theta y ≤ 0.00723 * (k : ℝ) := by
    calc
      _ ≤ Real.log 4 * (y : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ 1.387 * (y : ℝ) := mul_le_mul_of_nonneg_right hlogFour (by positivity)
      _ ≤ _ := by linarith
  have hq2 : (2 : ℝ) ≤ q := by
    have hn : (1 : ℝ) ≤ 0.0202 * (k : ℝ) := by linarith
    exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hn)
  have hTpos : 0 < T := Nat.floor_pos.mpr (by linarith)
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  have hTupper : (T : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hTlower : q / 2 ≤ (T : ℝ) := by
    have hl := Nat.lt_floor_add_one q
    change q < (T : ℝ) + 1 at hl
    linarith
  have hlogUpper : Real.log (T : ℝ) ≤ 0.0202 * k := by
    have hn := Real.log_le_log hTR hTupper
    simpa [q, Real.log_exp] using hn
  have hlogTwo : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogLower : 0.0201 * (k : ℝ) ≤ Real.log T := by
    have hn := Real.log_le_log (by dsimp [q]; positivity : 0 < q / 2) hTlower
    rw [Real.log_div (by dsimp [q]; positivity) (by norm_num)] at hn
    simp only [q, Real.log_exp] at hn
    linarith
  have hTfit := log_multiplier_budget hz hTpos
    (show Real.log (T : ℝ) + Chebyshev.theta y ≤ Chebyshev.theta k - Chebyshev.theta z by
      change 0.0276 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z at hwindow
      linarith)
  obtain ⟨J, hodd, hdegree, hJ⟩ := odd_degree_from_density (show 0 ≤ M by linarith)
  apply witness_of_log_budget h hy (by omega) hTfit hTpos hodd hdegree hmone
    (fun i _ => block_local_density_le_half (le_refl k) hsq hhalf h i)
    (infinite_density_budget hk hwindowUpper h)
  have hMlog : M * Real.log (k : ℝ) = 0.00191 * k :=
    div_mul_cancel₀ _ hlogpos.ne'
  have hmul := mul_le_mul_of_nonneg_right hJ hlogpos.le
  have hdiscrepancy : ((2 * J : ℕ) : ℝ) * Real.log k ≤ 0.0191 * k + 4 * Real.log k := by
    push_cast
    nlinarith only [hmul, hMlog]
  linarith only [hdiscrepancy, hlogub, hlogTwo, hmub, hlogLower, hkR]

lemma prime_power_correction {x : ℝ} (hx : 100000000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 0.004 * x := by
  have hxpos : 0 < x := by linarith
  have hExp2 : Real.exp 2 ≤ (100000000 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 2
    norm_num at h ⊢
    linarith
  have hlog8 : Real.log (100000000 : ℝ) ≤ 20 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (show (100000000 : ℝ) ≤ (2.7 : ℝ) ^ (20 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hs8 : Real.sqrt (100000000 : ℝ) = 10000 := by norm_num
  have hratio := Real.log_div_sqrt_antitoneOn
    (show Real.exp 2 ≤ 100000000 from hExp2) (show Real.exp 2 ≤ x from hExp2.trans hx) hx
  change Real.log x / Real.sqrt x ≤ Real.log 100000000 / Real.sqrt 100000000 at hratio
  rw [hs8] at hratio
  have hlog : Real.log x ≤ 0.002 * Real.sqrt x := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hxpos)).mp
    linarith
  have hsquare := Real.sq_sqrt hxpos.le
  exact (Chebyshev.psi_sub_theta_le (by linarith)).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x), hsquare])

lemma theta_from_psi_uniform
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    {x : ℝ} (hx : 100000000 ≤ x) :
    x * (1 - 0.0055) ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ x * (1 + 0.0015) := by
  have hl : 17 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact ((pow_le_pow_left₀ (Real.exp_nonneg 1) (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 17).trans (by norm_num : (2.72 : ℝ) ^ (17 : ℕ) ≤ 100000000)).trans hx
  have hs : x / (40 * Real.log x) ≤ 0.0015 * x := by
    calc
      _ ≤ x / (40 * 17) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  have hpsi := abs_le.mp ((hψ x hx).trans hs)
  have hcorr := prime_power_correction hx
  have htp := Chebyshev.theta_le_psi x
  constructor <;> linarith

lemma theta_from_psi_large
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    {x : ℝ} (hx : 100000000 ≤ x) :
    x * (1 - 0.0021) ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ x * (1 + 0.0015) := by
  have hp := theta_from_psi_uniform hψ hx
  have hxp : 0 < x := by linarith
  have hs10 : Real.sqrt (100000000 : ℝ) = 10000 := by norm_num
  have hC := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hr2 : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hbound {v : ℝ} (hv : 0 ≤ v) : Chebyshev.psi v ≤ (Real.log 4 + 4) * v :=
    Chebyshev.psi_le_const_mul_self hv
  have hbound2 : Chebyshev.psi (Real.sqrt x) ≤ 5.4 * Real.sqrt x := by
    have hl : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    exact (hbound (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hr3 : x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x / 20 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    have hbase : (20 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have ht := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 20 ^ (6 : ℝ))
        (show (20 : ℝ) ^ (6 : ℝ) ≤ x by
          rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]; norm_num; linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20),
        show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at ht
      exact ht
    calc
      _ ≤ x ^ (3 : ℝ)⁻¹ * x ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hxp.le _)
      _ = _ := by rw [← Real.rpow_add hxp, Real.sqrt_eq_rpow]; norm_num
  have hr5 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ 5.4 * (Real.sqrt x / 20) := by
    have hbound3 := hbound (Real.rpow_nonneg hxp.le (3 : ℝ)⁻¹)
    have hl : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    calc
      _ ≤ (Real.log 4 + 4) * x ^ (3 : ℝ)⁻¹ := hbound3
      _ ≤ 5.4 * (Real.sqrt x / 20) := by
        gcongr
        linarith
  have hCsmall : Chebyshev.psi x - Chebyshev.theta x ≤ 6 * Real.sqrt x := by
    rw [hr2] at hC
    have h5 := (Chebyshev.psi_mono hr5).trans h3
    have hs0 := Real.sqrt_nonneg x
    have hh : 5.4 * (Real.sqrt x / 20) = 0.27 * Real.sqrt x := by ring
    rw [hh] at h3 h5
    linarith
  have hs : (10000 : ℝ) ≤ Real.sqrt x := by
    rw [← hs10]; exact Real.sqrt_le_sqrt hx
  have hfactor : Chebyshev.psi x - Chebyshev.theta x ≤ 0.0006 * x := by
    have hp := Real.sq_sqrt hxp.le
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
    nlinarith only [hCsmall, hp, hm]
  have hl : 17 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact ((pow_le_pow_left₀ (Real.exp_nonneg 1) (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 17).trans (by norm_num : (2.72 : ℝ) ^ (17 : ℕ) ≤ 100000000)).trans hx
  have he : x / (40 * Real.log x) ≤ 0.0015 * x := by
    calc
      _ ≤ x / (40 * 17) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  exact ⟨by linarith only [(abs_le.mp ((hψ x hx).trans he)).1, hfactor], hp.2⟩

lemma witness_of_schoenfeld
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    (k : ℕ) (hk : 104000000 ≤ k) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let z : ℕ := 31 * k / 32
  have hz : 100000000 ≤ z := by dsimp [z]; omega
  have hk0 : 100000000 ≤ k := by omega
  have hkZ := theta_from_psi_large hψ (show (100000000 : ℝ) ≤ z by exact_mod_cast hz)
  have hkK := theta_from_psi_large hψ (show (100000000 : ℝ) ≤ k by exact_mod_cast hk0)
  have hzloN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzhiN : 32 * z ≤ 31 * k := by dsimp [z]; omega
  have hzlo : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzloN
  have hzhi : 32 * (z : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hzhiN
  have hkR : (104000000 : ℝ) ≤ k := by exact_mod_cast hk
  apply witness_infinite_of_theta_window k (by omega)
  · change 0.0276 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z
    linarith only [hkK.1, hkZ.2, hzhi, hkR]
  · change Chebyshev.theta k - Chebyshev.theta z ≤ 0.0349 * (k : ℝ)
    linarith only [hkK.2, hkZ.1, hzlo, hkR]

def checkSortedBlocks (primes : List ℕ) (B finish : ℕ) : ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithSortedPrimes primes B row && checkSortedBlocks primes B finish (row.hi + 1) tail

lemma checkSortedBlocks_eq (primes : List ℕ) (B finish start : ℕ)
    (rows : List BlockCertificate) (hsorted : primes.Pairwise (· ≤ ·)) :
    checkSortedBlocks primes B finish start rows = checkBlocks primes B finish start rows := by
  induction rows generalizing start with
  | nil => rfl
  | cons row tail ih => simp [checkSortedBlocks, checkBlocks,
      checkBlockWithSortedPrimes_eq primes B hsorted, ih]

def checkExtendedBlocks (B finish start : ℕ) (rows : List BlockCertificate) : Bool :=
  let primes := sievedPrimes B
  checkSortedBlocks primes B finish start rows

lemma checkExtendedBlocks_sound {B finish start k : ℕ} {rows : List BlockCertificate}
    (h : checkExtendedBlocks B finish start rows = true)
    (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  unfold checkExtendedBlocks at h
  rw [sievedPrimes_eq, checkSortedBlocks_eq _ _ _ _ _ (certificatePrimes_sorted B)] at h
  exact checkBlocks_sound h hstart hfinish
def prefixSums (weight : ℕ → ℕ) (points : List ℕ) (xs : List ℕ)
    (total : ℕ) : List (ℕ × ℕ) :=
  match points with
  | [] => []
  | b :: bs =>
    let (chunk, rest) := xs.span fun p => p ≤ b
    let total' := chunk.foldl (fun n p => n + weight p) total
    (b, total') :: prefixSums weight bs rest total'

def filteredSum (weight : ℕ → ℕ) (keep : ℕ → Bool) (xs : List ℕ) : ℕ :=
  ((xs.filter keep).map weight).sum

lemma foldl_add_weight (xs : List ℕ) (weight : ℕ → ℕ) (total : ℕ) :
    xs.foldl (fun n p => n + weight p) total = total + (xs.map weight).sum := by
  rw [← List.foldl_map]
  nth_rw 1 [← Nat.add_zero total]
  rw [List.foldl_assoc, List.sum_eq_foldl_nat]

lemma takeWhile_eq_filter_sorted {xs : List ℕ} (hxs : xs.Pairwise (· ≤ ·)) (b : ℕ) :
    xs.takeWhile (fun p => decide (p ≤ b)) = xs.filter (fun p => decide (p ≤ b)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hall, hs⟩ := List.pairwise_cons.1 hxs
    by_cases hp : p ≤ b
    · simp [hp, ih hs]
    · have he : xs.filter (fun p => decide (p ≤ b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        simpa using fun h : q ≤ b => hp ((hall q hq).trans h)
      simp [hp, he]

lemma dropWhile_eq_filter_sorted {xs : List ℕ} (hxs : xs.Pairwise (· ≤ ·)) (b : ℕ) :
    xs.dropWhile (fun p => decide (p ≤ b)) = xs.filter (fun p => decide (b < p)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hall, hs⟩ := List.pairwise_cons.1 hxs
    by_cases hp : p ≤ b
    · simp [hp, not_lt_of_ge hp, ih hs]
    · have he : xs.filter (fun p => decide (b < p)) = xs := by
        apply List.filter_eq_self.mpr
        intro q hq
        exact decide_eq_true ((lt_of_not_ge hp).trans_le (hall q hq))
      simp [hp, lt_of_not_ge hp, he]

lemma filteredSum_split (weight : ℕ → ℕ) (keep select : ℕ → Bool) (xs : List ℕ) :
    filteredSum weight keep xs = filteredSum weight keep (xs.filter select) +
      filteredSum weight keep (xs.filter (fun n => !select n)) := by
  unfold filteredSum
  rw [← List.sum_append, ← List.map_append, ← List.filter_append]
  exact ((List.filter_append_perm select xs).filter keep |>.map weight).sum_eq.symm

lemma filteredSum_le_split (weight : ℕ → ℕ) (xs : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    filteredSum weight (fun p => decide (p ≤ b)) xs =
      filteredSum weight (fun p => decide (p ≤ a)) xs +
      filteredSum weight (fun p => decide (p ≤ b)) (xs.filter (fun p => decide (a < p))) := by
  rw [filteredSum_split weight _ (fun p => decide (p ≤ a)) xs]
  simp only [filteredSum, List.filter_filter]
  congr 2
  · congr 1
    apply List.filter_congr
    intro p _
    by_cases hp : p ≤ a
    · simp [hp, hp.trans hab]
    · simp [hp]
  · congr 1
    apply List.filter_congr
    intro p _
    by_cases hp : p ≤ a
    · simp [hp, not_lt_of_ge hp]
    · simp [hp, lt_of_not_ge hp]

lemma lookup_prefixSums (weight : ℕ → ℕ) (xs : List ℕ)
    (hxs : xs.Pairwise (· ≤ ·)) (points : List ℕ) (hpoint : points.Pairwise (· ≤ ·))
    (b : ℕ) (hb : b ∈ points) (a : ℕ) (ha : ∀ x ∈ points, a ≤ x) :
    (prefixSums weight points (xs.filter (fun p => decide (a < p)))
      (filteredSum weight (fun p => decide (p ≤ a)) xs)).lookup b =
        some (filteredSum weight (fun p => decide (p ≤ b)) xs) := by
  induction points generalizing a with
  | nil => simp at hb
  | cons c cs ih =>
    have hac := ha c (by simp)
    have hcs := (List.pairwise_cons.mp hpoint).2
    have hacs := (List.pairwise_cons.mp hpoint).1
    have hs := hxs.filter (fun p => decide (a < p))
    have hrest : (xs.filter (fun p => decide (a < p))).filter (fun p => decide (c < p)) =
        xs.filter (fun p => decide (c < p)) := by
      simp only [List.filter_filter]
      congr 1
      funext p
      by_cases hp : c < p
      · simp [hp, hac.trans_lt hp]
      · simp [hp]
    simp only [prefixSums, List.span_eq_takeWhile_dropWhile, takeWhile_eq_filter_sorted hs,
      dropWhile_eq_filter_sorted hs, foldl_add_weight, hrest]
    have htotal : filteredSum weight (fun p => decide (p ≤ a)) xs +
      (((xs.filter (fun p => decide (a < p))).filter (fun p => decide (p ≤ c))).map weight).sum =
      filteredSum weight (fun p => decide (p ≤ c)) xs :=
      (filteredSum_le_split weight xs hac).symm
    simp only [htotal]
    by_cases he : b = c
    · subst b
      simp
    · have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left he
      have hbeq : (b == c) = false := beq_eq_false_iff_ne.mpr he
      simpa only [List.lookup_cons, hbeq] using ih hcs hb' c hacs

def prefixTable (weight : ℕ → ℕ) (points : List ℕ) (xs : List ℕ) :=
  prefixSums weight (points.mergeSort (fun a b => a ≤ b)) xs 0

lemma lookup_prefixTable (weight : ℕ → ℕ) (xs : List ℕ)
    (hxs : xs.Pairwise (· ≤ ·)) (hpos : ∀ p ∈ xs, 0 < p) (points : List ℕ)
    (b : ℕ) (hb : b ∈ points) :
    (prefixTable weight points xs).lookup b = some (filteredSum weight (fun p => decide (p ≤ b)) xs) := by
  unfold prefixTable
  have hpos' : xs.filter (fun p => decide (0 < p)) = xs :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true (hpos p hp)
  have hzero : xs.filter (fun p => decide (p ≤ 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simpa using Nat.ne_of_gt (hpos p hp)
  have hsorted := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simpa only [decide_eq_true_eq] using (fun (a b c : ℕ) => Nat.le_trans (n := a) (m := b) (k := c)))
    (by intro a b; simp [Nat.le_total]) points
  simp only [decide_eq_true_eq] at hsorted
  have hb' := (List.mergeSort_perm points (fun a b => decide (a ≤ b))).mem_iff.mpr hb
  have h := lookup_prefixSums weight xs hxs _ hsorted b hb' 0 (by intros; omega)
  simpa only [hpos', filteredSum, hzero, List.map_nil, List.sum_nil] using h


lemma rq_le_of_le_mul {a d n : ℕ} (hd : 0 < d) (h : a ≤ d * n) : roundedQuotient a d ≤ n := by
  unfold roundedQuotient
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul, Nat.mul_comm n d]
  omega

lemma le_mul_rq (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ d * roundedQuotient a d := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdecomp := Nat.div_add_mod (a + d - 1) d
  unfold roundedQuotient
  omega

lemma rq_mul_le (a c : ℕ) {d : ℕ} (hd : 0 < d) :
    roundedQuotient (a * c) d ≤ c * roundedQuotient a d := by
  apply rq_le_of_le_mul hd
  calc
    a * c ≤ (d * roundedQuotient a d) * c := Nat.mul_le_mul_right c (le_mul_rq _ hd)
    _ = d * (c * roundedQuotient a d) := by ac_rfl

lemma filteredSum_interval (weight : ℕ → ℕ) (xs : List ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    filteredSum weight (fun p => decide (p ≤ b)) xs - filteredSum weight (fun p => decide (p ≤ a)) xs =
      filteredSum weight (fun p => decide (a < p ∧ p ≤ b)) xs := by
  rw [filteredSum_le_split weight xs hab, Nat.add_sub_cancel_left]
  unfold filteredSum
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro p _
  by_cases hp : p ≤ b <;> simp [hp]

lemma map_sum_le (xs : List ℕ) (f g : ℕ → ℕ) (h : ∀ p ∈ xs, f p ≤ g p) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma map_sum_sub (xs : List ℕ) (f : ℕ → ℕ) (Q : ℕ) (h : ∀ p ∈ xs, Q ≤ f p) :
    (xs.map (fun p => f p - Q)).sum = (xs.map f).sum - Q * xs.length := by
  have hsum : (xs.map (fun p => f p - Q)).sum + Q * xs.length = (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have hp := h p (by simp)
      have hs := ih fun q hq => h q (by simp [hq])
      omega
  omega

lemma rq_lower (Q c p : ℕ) (hp : 0 < p) (hpc : p ≤ c) : Q ≤ c * roundedQuotient Q p := by
  exact (le_mul_rq Q hp).trans (Nat.mul_le_mul_right _ hpc)

lemma sum_map_if (xs : List ℕ) (f : ℕ → ℕ) (keep : ℕ → Bool) :
    (xs.map (fun p => if keep p then f p else 0)).sum = ((xs.filter keep).map f).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases hp : keep p <;> simp [hp, ih]

lemma aggregateRoundedWeight (primes : List ℕ) (a b y z Q : ℕ) (hya : y ≤ z)
    (hab : a ≤ b) (hpos : ∀ p ∈ primes, 0 < p) :
    filteredSum (fun p => if z < p ∧ p ≤ a then roundedQuotient (Q * (b + 1)) p - Q
      else roundedQuotient (Q * b) (p * p)) (fun p => decide (y < p ∧ p ≤ b)) primes ≤
    b * filteredSum (fun p => roundedQuotient Q (p * p)) (fun p => decide (y < p ∧ p ≤ b)) primes +
    ((b + 1) * filteredSum (roundedQuotient Q) (fun p => decide (z < p ∧ p ≤ a)) primes -
      Q * filteredSum (fun _ => 1) (fun p => decide (z < p ∧ p ≤ a)) primes) := by
  let keep := fun p : ℕ => decide (y < p ∧ p ≤ b)
  let removed := fun p : ℕ => decide (z < p ∧ p ≤ a)
  have hnest : (primes.filter keep).filter removed = primes.filter removed := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases hp : z < p ∧ p ≤ a
    · simp [keep, removed, hp, hya.trans_lt hp.1, hp.2.trans hab]
    · simp [removed, hp]
  have hB (p : ℕ) (hp : p ∈ primes.filter keep) : 0 < p :=
    hpos p (List.mem_of_mem_filter hp)
  have hr := map_sum_le (primes.filter keep)
      (fun p => if z < p ∧ p ≤ a then roundedQuotient (Q * (b + 1)) p - Q else roundedQuotient (Q * b) (p * p))
      (fun p => b * roundedQuotient Q (p * p) +
          if removed p then (b + 1) * roundedQuotient Q p - Q else 0) (by
        intro p hp
        have hpos' := hB p hp
        by_cases he : z < p ∧ p ≤ a
        · simp only [removed, he]
          exact (Nat.sub_le_sub_right (rq_mul_le _ _ hpos') _).trans (Nat.le_add_left _ _)
        · simpa [removed, he] using rq_mul_le Q b (Nat.mul_pos hpos' hpos'))
  refine hr.trans_eq ?_
  simp only [List.sum_map_add, List.sum_map_mul_left]
  congr 1
  unfold filteredSum
  change ((primes.filter keep).map (fun p => if removed p then (b + 1) * roundedQuotient Q p - Q else 0)).sum = _
  rw [sum_map_if, hnest]
  rw [map_sum_sub _ _ _ (by
    intro p hp
    have hmem : z < p ∧ p ≤ a := by simpa [removed] using (List.mem_filter.mp hp).2
    exact rq_lower Q (b + 1) p (hpos p (List.mem_of_mem_filter hp)) (hmem.2.trans (hab.trans (by omega))))]
  change ((primes.filter removed).map (fun p => (b + 1) * roundedQuotient Q p)).sum -
    Q * (primes.filter removed).length =
    (b + 1) * ((primes.filter removed).map (roundedQuotient Q)).sum -
      Q * ((primes.filter removed).map (fun _ => 1)).sum
  rw [List.sum_map_mul_left]
  simp

def blockPoints (rows : List BlockCertificate) : List ℕ :=
  rows.flatMap fun row => [row.lo, row.hi, row.smallCutoff, row.removedCutoff]

structure PrimePrefixTables where
  inverse : List (ℕ × ℕ)
  inverseSquare : List (ℕ × ℕ)
  count : List (ℕ × ℕ)
  log : List (ℕ × ℕ)
  upperLog : List (ℕ × ℕ)

def makePrefixTables (primes : List ℕ) (rows : List BlockCertificate) : PrimePrefixTables :=
  let points := blockPoints rows
  ⟨prefixTable (roundedQuotient blockPrecision) points primes,
    prefixTable (fun p => roundedQuotient blockPrecision (p * p)) points primes,
    prefixTable (fun _ => 1) points primes,
    prefixTable Nat.log2 points primes,
    prefixTable ((2 : ℕ).clog) (rows.map BlockCertificate.smallCutoff) primes⟩

def prefixValue (table : List (ℕ × ℕ)) (point : ℕ) : ℕ :=
  (table.lookup point).getD 0

def intervalValue (table : List (ℕ × ℕ)) (lo hi : ℕ) : ℕ :=
  prefixValue table hi - prefixValue table lo

lemma prefixValue_spec (weight : ℕ → ℕ) (primes : List ℕ)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p) {points : List ℕ}
    {b : ℕ} (hb : b ∈ points) :
    prefixValue (prefixTable weight points primes) b =
      filteredSum weight (fun p => decide (p ≤ b)) primes := by
  rw [prefixValue, lookup_prefixTable weight primes hs hp points b hb]
  rfl

lemma intervalValue_spec (weight : ℕ → ℕ) (primes : List ℕ)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p) {points : List ℕ}
    {a b : ℕ} (ha : a ∈ points) (hb : b ∈ points) (hab : a ≤ b) :
    intervalValue (prefixTable weight points primes) a b =
      filteredSum weight (fun p => decide (a < p ∧ p ≤ b)) primes := by
  rw [intervalValue, prefixValue_spec weight primes hs hp hb,
    prefixValue_spec weight primes hs hp ha, filteredSum_interval weight primes hab]

def checkBlockWithPrefix (B : ℕ) (table : PrimePrefixTables) (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ z ≤ a ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (b * intervalValue table.inverseSquare y b +
    ((b + 1) * intervalValue table.inverse z a - blockPrecision * intervalValue table.count z a) ≤
      m * blockPrecision) &&
  decide (H + prefixValue table.upperLog y ≤ intervalValue table.log z a)

lemma checkBlockWithPrefix_sound (primes : List ℕ) (B : ℕ) (rows : List BlockCertificate)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p)
    {row : BlockCertificate} (hr : row ∈ rows)
    (h : checkBlockWithPrefix B (makePrefixTables primes rows) row = true) :
    checkBlockWithPrimes primes B row = true := by
  have hlo : row.lo ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hhi : row.hi ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hy : row.smallCutoff ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hz : row.removedCutoff ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hy' : row.smallCutoff ∈ rows.map BlockCertificate.smallCutoff := List.mem_map_of_mem hr
  obtain ⟨a, b, y, z, m, H⟩ := row
  change a ∈ blockPoints rows at hlo
  change b ∈ blockPoints rows at hhi
  change y ∈ blockPoints rows at hy
  change z ∈ blockPoints rows at hz
  change y ∈ rows.map BlockCertificate.smallCutoff at hy'
  simp only [checkBlockWithPrefix, makePrefixTables, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hB, h3, hab, h3y, hyz, hza, hsq, htop, hhalf, hm, hbits⟩, hw⟩, hfit⟩ := h
  have hw' := of_decide_eq_true hw
  have hfit' := of_decide_eq_true hfit
  have hyb := hyz.trans (hza.trans hab)
  rw [intervalValue_spec _ _ hs hp hy hhi hyb, intervalValue_spec _ _ hs hp hz hlo hza,
    intervalValue_spec _ _ hs hp hz hlo hza] at hw'
  rw [prefixValue_spec _ _ hs hp hy', intervalValue_spec _ _ hs hp hz hlo hza] at hfit'
  have hsum := aggregateRoundedWeight primes a b y z blockPrecision hyz hab hp
  simp only [checkBlockWithPrimes, Bool.and_eq_true, decide_eq_true_eq, sumFilteredNat_eq]
  refine ⟨⟨⟨hB, h3, hab, h3y, hyz, hsq, htop, hhalf, hm, hbits⟩, ?_⟩, ?_⟩
  · change filteredSum (fun p => if z < p ∧ p ≤ a then
      roundedQuotient (blockPrecision * (b + 1)) p - blockPrecision
      else roundedQuotient (blockPrecision * b) (p * p))
      (fun p => decide (y < p) && decide (p ≤ b)) primes ≤ m * blockPrecision
    simpa only [Bool.decide_and] using hsum.trans hw'
  · have hlog : Nat.log2 = (2 : ℕ).log := funext fun _ => Nat.log2_eq_log_two
    simpa only [filteredSum, Bool.decide_and, hlog] using hfit'

def checkPrefixBlocks (table : PrimePrefixTables) (B finish : ℕ) :
    ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithPrefix B table row && checkPrefixBlocks table B finish (row.hi + 1) tail

lemma checkPrefixBlocks_sound (primes : List ℕ) (B finish : ℕ) (all : List BlockCertificate)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p)
    (rows : List BlockCertificate) (hsub : ∀ row ∈ rows, row ∈ all) (start : ℕ)
    (h : checkPrefixBlocks (makePrefixTables primes all) B finish start rows = true) :
    checkBlocks primes B finish start rows = true := by
  induction rows generalizing start with
  | nil => exact h
  | cons row tail ih =>
    simp only [checkPrefixBlocks, checkBlocks, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkBlockWithPrefix_sound primes B all hs hp (hsub row (by simp)) h.1.2⟩,
      ih (fun t ht => hsub t (by simp [ht])) _ h.2⟩

def checkPrefixCertificate (B finish start : ℕ) (rows : List BlockCertificate) : Bool :=
  let primes := sievedPrimes B
  checkPrefixBlocks (makePrefixTables primes rows) B finish start rows

lemma checkPrefixCertificate_sound {B finish start : ℕ} {rows : List BlockCertificate}
    (h : checkPrefixCertificate B finish start rows = true) :
    checkBlocks (certificatePrimes B) B finish start rows = true := by
  unfold checkPrefixCertificate at h
  rw [sievedPrimes_eq] at h
  exact checkPrefixBlocks_sound _ _ _ rows (certificatePrimes_sorted B)
    (fun p hp => (Nat.mem_primesLE.mp (certificatePrimes_mem.mp hp)).2.pos) rows
    (fun _ hmem => hmem) start h

end

end Erdos1095.Effective

end LCMWitness

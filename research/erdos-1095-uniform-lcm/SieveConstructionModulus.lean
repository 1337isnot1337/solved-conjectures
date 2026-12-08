import Erdos1095.Arithmetic.Lcm

set_option autoImplicit false

open scoped BigOperators

namespace ErdosSelfridgeInterval

/-- The four integer parameters of a finite multiplier-sieve block. -/
structure SieveBlock where
  lower : Nat
  upper : Nat
  cutoff : Nat
  omittedAbove : Nat

/-- The range and separation inequalities tested before the prime sums in `bridge.py`. -/
def SieveBlock.Geometry (block : SieveBlock) : Prop :=
  let a := block.lower
  let b := block.upper
  let y := block.cutoff
  let z := block.omittedAbove
  3 ≤ y ∧ y < z ∧ z < a ∧ a ≤ b ∧ b < 2 * z ∧ 2 * b < y * y ∧ 2 * (b - z + 1) < z

namespace SieveBlock

def smallPrimes (block : SieveBlock) : Finset Nat :=
  (Finset.range (block.cutoff + 1)).filter Nat.Prime

def omittedPrimes (block : SieveBlock) : Finset Nat :=
  (Finset.Ioc block.omittedAbove block.lower).filter Nat.Prime

@[simp] theorem mem_smallPrimes {block : SieveBlock} {p : Nat} :
    p ∈ block.smallPrimes ↔ p.Prime ∧ p ≤ block.cutoff := by
  simp [smallPrimes, and_comm]

@[simp] theorem mem_omittedPrimes {block : SieveBlock} {p : Nat} :
    p ∈ block.omittedPrimes ↔ p.Prime ∧ block.omittedAbove < p ∧ p ≤ block.lower := by
  simp [omittedPrimes, and_comm]

def smallProduct (block : SieveBlock) : Nat := ∏ p ∈ block.smallPrimes, p

def omittedProduct (block : SieveBlock) : Nat := ∏ p ∈ block.omittedPrimes, p

/-- The construction multiplies the interval LCM by the small-prime product and
divides by the omitted-prime product from the finite block. -/
def constructionModulus (block : SieveBlock) (k : Nat) : Nat :=
  Chebyshev.lcmUpto k * block.smallProduct / block.omittedProduct

theorem omittedProduct_dvd {block : SieveBlock} {k : Nat} (ha : block.lower ≤ k) :
    block.omittedProduct ∣ Chebyshev.lcmUpto k := by
  apply Chebyshev.prod_primes_dvd_lcmUpto
  · exact fun _ hp => (mem_omittedPrimes.mp hp).1
  · exact fun _ hp => (mem_omittedPrimes.mp hp).2.2.trans ha

private theorem smallProduct_ne_zero (block : SieveBlock) : block.smallProduct ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (mem_smallPrimes.mp hp).1.ne_zero

theorem constructionModulus_pos {block : SieveBlock} {k : Nat} (ha : block.lower ≤ k) :
    0 < block.constructionModulus k := by
  have hd := omittedProduct_dvd (block := block) ha
  have hlcm := Chebyshev.lcmUpto_pos k
  have hdiv := Nat.div_pos (Nat.le_of_dvd hlcm hd) (Nat.pos_of_dvd_of_pos hd hlcm)
  rw [constructionModulus, Chebyshev.lcmUpto_mul_div_eq hd]
  exact Nat.mul_pos hdiv (Nat.pos_of_ne_zero (smallProduct_ne_zero block))

theorem constructionModulus_mul_omitted {block : SieveBlock} {k : Nat}
    (ha : block.lower ≤ k) :
    block.constructionModulus k * block.omittedProduct =
      Chebyshev.lcmUpto k * block.smallProduct := by
  exact Nat.div_mul_cancel ((omittedProduct_dvd ha).trans (dvd_mul_right _ _))

private theorem constructionModulus_factorization {block : SieveBlock} {k p : Nat}
    (hk : 1 ≤ k) (ha : block.lower ≤ k) (hp : p.Prime) :
    (block.constructionModulus k).factorization p =
      p.log k + (if p ∈ block.smallPrimes then 1 else 0) -
        (if p ∈ block.omittedPrimes then 1 else 0) := by
  rw [constructionModulus, Chebyshev.factorization_lcmUpto_mul_div (omittedProduct_dvd ha)
    (smallProduct_ne_zero block), Chebyshev.factorization_lcmUpto hk hp]
  unfold smallProduct omittedProduct
  rw [Chebyshev.factorization_prod_primes (fun _ h => (mem_smallPrimes.mp h).1),
    Chebyshev.factorization_prod_primes (fun _ h => (mem_omittedPrimes.mp h).1)]

private theorem not_mem_smallPrimes {block : SieveBlock} {p : Nat} (hp : block.cutoff < p) :
    p ∉ block.smallPrimes :=
  fun h => (Nat.not_le_of_gt hp) (mem_smallPrimes.mp h).2

theorem constructionModulus_coprime_omitted {block : SieveBlock} {k p : Nat}
    (g : block.Geometry) (ha : block.lower ≤ k) (hb : k ≤ block.upper)
    (hmem : p ∈ block.omittedPrimes) :
    (block.constructionModulus k).Coprime p := by
  obtain ⟨hp, hzp, hpa⟩ := mem_omittedPrimes.mp hmem
  have hcut := g.2.1.trans hzp
  have hpk := hpa.trans ha
  have htwice := hb.trans_lt (g.2.2.2.2.1.trans_le (Nat.mul_le_mul_left 2 hzp.le))
  have hsquare := Nat.mul_le_mul_right p hp.two_le
  have hlog : p.log k = 1 := Nat.log_eq_one_iff'.mpr ⟨hpk, by omega⟩
  have hk := hp.one_le.trans hpk
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd,
    hp.dvd_iff_one_le_factorization (constructionModulus_pos ha).ne',
    constructionModulus_factorization hk ha hp,
    ite_eq_right (not_mem_smallPrimes hcut), ite_eq_left hmem, hlog]
  decide

theorem constructionModulus_retained_cofactor {block : SieveBlock} {k p : Nat}
    (g : block.Geometry) (ha : block.lower ≤ k) (hb : k ≤ block.upper)
    (hp : p.Prime) (hpk : p ≤ k) (hcut : block.cutoff < p) (hnot : p ∉ block.omittedPrimes) :
    ∃ b, block.constructionModulus k = p * b ∧ b.Coprime p := by
  have hsq := Nat.mul_le_mul hcut.le hcut.le
  have hsquare := (Nat.mul_le_mul_left 2 hb).trans_lt (g.2.2.2.2.2.1.trans_le hsq)
  have hlog : p.log k = 1 := Nat.log_eq_one_iff'.mpr ⟨hpk, by omega⟩
  let M := block.constructionModulus k
  have hpos : 0 < M := constructionModulus_pos ha
  have hfac : M.factorization p = 1 := by
    rw [constructionModulus_factorization (hp.one_le.trans hpk) ha hp,
      ite_eq_right (not_mem_smallPrimes hcut), ite_eq_right hnot, hlog]
  have hdvd : p ∣ M := (hp.dvd_iff_one_le_factorization hpos.ne').mpr (by omega)
  obtain ⟨b, heq⟩ := hdvd
  refine ⟨b, heq, ?_⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have hs : p ^ 2 ∣ M := by
    rw [heq, pow_two]
    exact Nat.mul_dvd_mul_left p hd
  have htwo := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hs
  omega

/-- The construction includes one additional power of each small prime. -/
theorem pow_log_succ_dvd_constructionModulus {block : SieveBlock} {k p : Nat}
    (g : block.Geometry) (ha : block.lower ≤ k)
    (hmem : p ∈ block.smallPrimes) :
    p ^ (p.log k + 1) ∣ block.constructionModulus k := by
  obtain ⟨hp, hsmall⟩ := mem_smallPrimes.mp hmem
  have hk : 1 ≤ k := by
    have hyz := g.2.1
    have hza := g.2.2.1
    omega
  have hnot : p ∉ block.omittedPrimes := by
    intro homit
    exact (not_mem_smallPrimes (g.2.1.trans (mem_omittedPrimes.mp homit).2.1)) hmem
  rw [hp.pow_dvd_iff_le_factorization (constructionModulus_pos ha).ne',
    constructionModulus_factorization hk ha hp, ite_eq_left hmem, ite_eq_right hnot, Nat.sub_zero]

end SieveBlock

end ErdosSelfridgeInterval

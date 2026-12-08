import SieveConstructionModulus
import Erdos1095.Arithmetic.Forbidden

set_option autoImplicit false

namespace ErdosSelfridgeInterval

namespace SieveBlock

private theorem constructionModulus_lower {block : SieveBlock} {k : Nat}
    (g : block.Geometry) (ha : block.lower ≤ k) :
    k + 2 < block.constructionModulus k := by
  have hsmall {p : Nat} (hp : p.Prime) (hp3 : p ≤ 3) :
      p ∈ block.smallPrimes := by
    exact mem_smallPrimes.mpr ⟨hp, hp3.trans g.1⟩
  have hpow := pow_log_succ_dvd_constructionModulus g ha (hsmall Nat.prime_two (by decide))
  have hthree : 3 ∣ block.constructionModulus k := by
    apply dvd_trans _ (pow_log_succ_dvd_constructionModulus g ha
      (hsmall Nat.prime_three (by decide)))
    exact dvd_pow_self _ (by omega)
  have hcop : Nat.Coprime 3 2 := by decide
  have hdiv := (hcop.pow_right (Nat.log 2 k + 1)).mul_dvd_of_dvd_of_dvd hthree hpow
  have hlower := Nat.le_of_dvd (constructionModulus_pos ha) hdiv
  have hlog := Nat.lt_pow_succ_log_self Nat.prime_two.one_lt k
  omega

/-- A positive multiplier within the block's product budget gives a witness
as soon as it avoids the retained and omitted bad events. -/
theorem witness_of_surviving_multiplier {block : SieveBlock} {k t : Nat}
    (g : block.Geometry) (ha : block.lower ≤ k)
    (ht : 0 < t)
    (hbudget : t * block.smallProduct ≤
      block.omittedProduct)
    (havoid : ∀ p, p.Prime → block.cutoff < p → p ≤ k →
      ¬ p ∣ (block.constructionModulus k * t - 1).choose k) :
    Erdos1095.Witness k (block.constructionModulus k * t - 1) := by
  have hpos := Nat.mul_pos (constructionModulus_pos ha) ht
  refine ⟨?_, ?_, ?_⟩
  · have hmul : block.constructionModulus k ≤ block.constructionModulus k * t := by
      simpa using Nat.mul_le_mul_left (block.constructionModulus k) (show 1 ≤ t by omega)
    have hlower := constructionModulus_lower g ha
    omega
  · let D := block.omittedProduct
    have hD : 0 < D := Nat.pos_of_dvd_of_pos (omittedProduct_dvd ha) (Chebyshev.lcmUpto_pos k)
    have hmul : (block.constructionModulus k * t) * D ≤ Chebyshev.lcmUpto k * D := by
      calc
        _ = (block.constructionModulus k * D) * t := by ac_rfl
        _ = Chebyshev.lcmUpto k * (t * block.smallProduct) := by
          rw [show block.constructionModulus k * D =
            Chebyshev.lcmUpto k * block.smallProduct from
              constructionModulus_mul_omitted ha]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hbudget
    have hup := Nat.le_of_mul_le_mul_right hmul hD
    omega
  · intro p hp hpk
    by_cases hsmall : p ≤ block.cutoff
    · exact Erdos1095.prime_not_dvd_choose_mul_sub_one hp
        (Nat.lt_pow_succ_log_self hp.one_lt k)
        (pow_log_succ_dvd_constructionModulus g ha (mem_smallPrimes.mpr ⟨hp, hsmall⟩)) hpos rfl
    · exact havoid p hp (Nat.lt_of_not_ge hsmall) hpk

end SieveBlock

end ErdosSelfridgeInterval

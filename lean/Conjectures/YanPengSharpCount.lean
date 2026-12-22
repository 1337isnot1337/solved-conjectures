import Conjectures.YanPengSharpHost

/-! Count ordered tuples lost to the exclusions. There are at
most h m^r, whether or not the parts have r vertices. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

theorem host_count (r h m : ℕ) :
    (h*m).descFactorial r ≤ r.factorial * (host r h m).card + h*m^r := by
  have bound := within_card r h m
  have cap : r.factorial * (within r h m).card ≤ h*m^r := by
    refine (Nat.mul_le_mul_left r.factorial bound).trans ?_
    rw [Nat.mul_left_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left h (Nat.descFactorial_le_pow m r)
  have all : complete r (h*m) ⊆ host r h m ∪ within r h m := by
    intro e he
    by_cases bad : e ∈ within r h m
    · exact mem_union_right _ bad
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,bad⟩)
  have d := Nat.mul_le_mul_left r.factorial ((card_le_card all).trans (card_union_le _ _))
  rw [complete,card_powersetCard,card_univ,Fintype.card_fin,
    ← Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_add] at d
  exact d.trans (Nat.add_le_add_left cap _)

theorem host_count_real (r h m : ℕ) :
    (((h*m).descFactorial r):ℝ) ≤
      r.factorial * ((host r h m).card:ℝ) + h*(m:ℝ)^r := by
  exact_mod_cast host_count r h m

end Sharp
end YanPengSparsePerfection

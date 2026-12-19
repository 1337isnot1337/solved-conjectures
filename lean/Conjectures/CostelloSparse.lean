import Conjectures.CostelloFree
import Conjectures.CostelloChains

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

variable {i j : I}

theorem lonely (hi : a i ≠ 0) (hh : ∀ j, j ≠ i → a j = 0) : Converges a := by
  apply empty_limit
  rintro ⟨n,x,hx⟩
  rw [in_solutions,OddEquation.value,sum_eq_single i] at hx
  · exact mul_ne_zero hi (by positivity) hx
  · intro j _ hj;rw [hh _ hj,zero_mul]
  · simp

def Two (a : I → ℤ) (i j : I) :=
  j ≠ i ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ ∀ l, l ≠ i → l ≠ j → a l = 0

theorem Two.value (h : Two a i j) (x : I → Fin n) :
    OddEquation.value a x = a i * ((x i).val+1:ℤ) + a j * ((x j).val+1:ℤ) := by
  rw [OddEquation.value,← add_sum_erase _ _ (mem_univ i),sum_eq_single j]
  · intro l hl hj;rw [h.2.2.2 _ (mem_erase.mp hl).1 hj,zero_mul]
  · simp [h.1]

theorem Two.ratio (h : Two a i j) (x : I → Fin n) (hx : x ∈ solutions a n) :
    ((x i).val+1)*(a i).natAbs = ((x j).val+1)*(a j).natAbs := by
  rw [in_solutions,h.value,add_eq_zero_iff_eq_neg] at hx
  have hs := congrArg Int.natAbs hx
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,mul_comm,mul_comm (a j).natAbs] at hs
  have ht (l : I) : Int.natAbs ((x l).val+1:ℤ) = (x l).val+1 := by omega
  rw [ht,ht] at hs
  exact hs

theorem Two.same (h : Two a i j) (he : (a i).natAbs = (a j).natAbs)
    (x : I → Fin n) (hx : x ∈ solutions a n) : x i = x j := by
  have hs := h.ratio x hx
  rw [he] at hs
  have hh := Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr h.2.2.1) hs
  exact Fin.ext (Nat.add_right_cancel hh)

theorem Two.limit (h : Two a i j) : Converges a := by
  rcases lt_trichotomy (a i).natAbs (a j).natAbs with hl|he|hg
  · exact chain_limit i j hl (fun x hx => h.ratio x hx)
  · by_cases hs : ∃ (n : ℕ) (x : I → Fin n), x ∈ solutions a n
    · obtain ⟨m,v,hv⟩ := hs
      have hv' := h.same he v hv
      rw [in_solutions,h.value,hv',← add_mul] at hv
      have ha := (mul_eq_zero.mp hv).resolve_right (by positivity)
      have : Nonempty I := ⟨i⟩
      refine ⟨_,flat_limit (flat_duplicate (a:=a) h.1 ?_)⟩
      intro n x
      refine ⟨fun hx => h.same he x (in_solutions.mpr hx),fun hx => ?_⟩
      rw [h.value,hx,← add_mul,ha,zero_mul]
    · exact empty_limit hs
  · exact chain_limit j i hg (fun x hx => (h.ratio x hx).symm)

end
end Costello

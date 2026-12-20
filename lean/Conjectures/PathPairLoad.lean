import Conjectures.PathPairCosts

namespace PathPair.Price
open Finset Real
open scoped Classical
noncomputable section

variable {I A P : Type} [DecidableEq I] [DecidableEq P]
  {S : Finset P} {p : P} {R : P → A → Finset I} {f : P → Option A}

theorem add_visit (hp : p ∈ S) (R : P → A → Finset I) (f : P → Option A) (i : I) :
    load R S f i =
      load R (S.erase p) f i + if i ∈ route R p (f p) then 1 else 0 := by
  unfold load
  have eq : ((S.erase p).filter fun a => i ∈ route R a (f a)) =
      (S.filter fun a => i ∈ route R a (f a)).erase p := by
    ext a
    simp only [mem_erase,mem_filter,and_assoc]
  rw [eq,card_erase_eq_ite]
  by_cases h : i ∈ route R p (f p)
  · have hm : p ∈ S.filter fun a => i ∈ route R a (f a) := mem_filter.mpr ⟨hp,h⟩
    have := card_pos.mpr ⟨p,hm⟩
    rw [ite_eq_left hm,ite_eq_left h]
    omega
  · simp [h]

theorem swap_visit (hp : p ∈ S) (R : P → A → Finset I) (f : P → Option A)
    (a : Option A) (i : I) :
    load R S (Function.update f p a) i =
      load R (S.erase p) f i + if i ∈ route R p a then 1 else 0 := by
  rw [add_visit hp,Function.update_self]
  have eq : load R (S.erase p) (Function.update f p a) i =
      load R (S.erase p) f i := by
    unfold load
    refine congrArg card (filter_congr fun q hq => ?_)
    rw [Function.update_of_ne (mem_erase.mp hq).1]
  rw [eq]

theorem swap_fee (hp : p ∈ S) (f : P → Option A) (a : Option A) :
    (∑ q ∈ S, fee (Function.update f p a q)) + fee (f p) =
      (∑ q ∈ S, fee (f q)) + fee a := by
  have eq : ∑ q ∈ S.erase p, fee (Function.update f p a q) =
      ∑ q ∈ S.erase p, fee (f q) := by
    refine sum_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (mem_erase.mp hq).1]
  rw [← add_sum_erase _ _ hp,← add_sum_erase S (fun q => fee (f q)) hp,eq,
    Function.update_self]
  ring

end
end PathPair.Price

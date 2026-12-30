import Conjectures.PureOUnimodality.FiveVariables
import Conjectures.PureOUnimodality.Positive

/-!
# Quartics in twelve variables

The end of the proof that a set of quartics in twelve variables has at least as many cubic divisors
as quadric divisors, or at least as many as it has members.
-/

namespace PureOUnimodality

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {S : Finset (Multiset V)}

/-- Removing quartics with private cubics does not lower `s - c`. -/
theorem card_le_of_peelable (hP : ¬ HasRobust S) : S.card ≤ (sh S).card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at hn; omega
  obtain ⟨w, hw, hJ⟩ := exists_private hne fun h => hP ⟨S, Subset.rfl, h⟩
  have h1 := ih _ (hn ▸ card_erase_lt_of_mem hw) (fun h => hP (h.mono (erase_subset _ _))) rfl
  obtain ⟨h2, h3, -⟩ := erase_counts hw
  have h4 := card_pos.2 (nonempty_iff_ne_empty.2 hJ)
  omega

/-- In twelve variables `h₂ > h₃` and `h₃ < h₄` are incompatible. -/
theorem no_dip (hV : Fintype.card V = 12) (hS : Quartics S)
    (hp : (sh S).card < (sh (sh S)).card) : S.card ≤ (sh S).card := by
  by_contra! hs
  have h1 := hOne_of_card hV hS hp hs
  have hP : sh (sh S) ⊆ mon univ 2 := fun u hu => mem_mon.2 ⟨hS.sh_sh u hu, fun _ _ => mem_univ _⟩
  have h2 := card_le_card hP
  rw [card_mon, card_univ, hV] at h2
  simp only [Nat.multichoose] at h2
  have h3 : lam S ≤ 75 := by unfold lam; omega
  have h4 : HasRobust S := by
    by_contra h
    have := card_le_of_peelable h
    omega
  have h5 := (om_bound hV hS h1 h3).2 h4
  -- there are at most twelve squares
  have h6 : ((sh (sh S)).filter fun u => u.toFinset.card = 1).card ≤ 12 := by
    rw [← hV, ← card_univ]
    refine card_le_card_of_surjOn (fun x => {x, x}) fun u hu => ?_
    obtain ⟨hu, h⟩ := mem_filter.1 hu
    obtain ⟨x, hx⟩ := card_eq_one.1 h
    refine ⟨x, mem_coe.2 (mem_univ x), ?_⟩
    have h7 : u = Multiset.replicate u.card x := Multiset.eq_replicate_card.2 fun y hy => by
      have : y ∈ u.toFinset := Multiset.mem_toFinset.2 hy
      simpa [hx] using this
    rw [h7, hS.sh_sh u hu]
    rfl
  have h8 : 6 * ((sh (sh S)).card : ℤ) - 12 ≤ ∑ u ∈ sh (sh S), wt u := by
    have h9 : ∑ u ∈ sh (sh S), wt u = ∑ u ∈ sh (sh S),
        (6 - if u.toFinset.card = 1 then (1 : ℤ) else 0) :=
      sum_congr rfl fun u _ => by unfold wt; split_ifs <;> norm_num
    rw [h9, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    omega
  unfold om at h5
  omega

end PureOUnimodality

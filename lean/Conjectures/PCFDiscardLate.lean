import Conjectures.PCFDiscardDefs

/-! The inverse-rank bound controls the chance of reading past the cutoff. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem Slot.nonempty (h : Slot ε n Q R J A L B S) (hx : x ∈ S) : (L x).Nonempty := by
  have := h.pos
  have := h.order_pos
  have e : 0 < ((L x).card:ℝ) := lt_of_lt_of_le (by positivity) (h.spare x hx)
  exact card_pos.mp (by exact_mod_cast e)

private theorem packing {a p : ℝ} (h : Rates ε Q R J)
    (ha : ε/2*Q ≤ a) (bound : J*p ≤ Q/a) : p ≤ ε/4 := by
  have he := h.pos
  have hQ : (0:ℝ) < Q := by exact_mod_cast h.order_pos
  have hJ : (0:ℝ) < J := by
    by_contra! e
    nlinarith only [h.early,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) e]
  have lo : 0 < a := lt_of_lt_of_le (by positivity) ha
  apply le_of_mul_le_mul_left _ hJ
  apply bound.trans
  rw [div_le_iff₀ lo]
  nlinarith only [mul_le_mul_of_nonneg_right h.early hQ.le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ J*(ε/4) by positivity)]

theorem Slot.late (h : Slot ε n Q R J A L B S) (hx : x ∈ S) :
    prob (fun ω : Tape V C => ∃ c, select (L x) (ω x) = some c ∧ lateAt A J ω x c) ≤ ε/4 := by
  let P (w : Equiv.Perm (C ⊕ V)) := ∃ c, select (L x) w = some c ∧
    Sum.inl c ∉ early (liftSet V (A x)) J w
  refine (prob_coord x P).le.trans ?_
  have sub : liftSet V (L x) ⊆ liftSet V (A x) := map_subset_map.mpr (h.sub _ hx)
  have hn : (liftSet V (L x)).Nonempty := by
    rw [← card_pos,liftSet_card]
    exact card_pos.mpr (h.nonempty hx)
  apply packing h.toRates (h.spare _ hx)
  have le := pick_late sub hn J
  rw [liftSet_card,liftSet_card,h.lists _ hx] at le
  apply le_trans _ le
  refine mul_le_mul_of_nonneg_left (prob_mono ?_) (Nat.cast_nonneg _)
  rintro w ⟨c,e,t⟩
  exact ⟨Sum.inl c,select_some.mp e,t⟩

end Discard

end
end PCF

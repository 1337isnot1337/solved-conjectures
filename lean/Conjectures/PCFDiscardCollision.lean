import Conjectures.PCFDiscardLate

/-! Condition on the other proposals before bounding a single match. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

omit [Fintype C] [DecidableEq C] in
theorem resample {W : Type} [Fintype W] [Nonempty W]
    (S : Finset V) (E : (V → W) → Prop) {a : ℝ}
    (bound : ∀ u : V → W, prob (fun v => E (mix S u v)) ≤ a) : prob E ≤ a := by
  rw [← prob_mix S E,prob_bind]
  exact (avg_mono bound).trans_eq (avg_const _)

theorem Slot.atom (h : Slot ε n Q R J A L B S) (hx : x ∈ S) (c : Option C) :
    prob (fun ω : Tape V C => select (L x) (ω x) = c) ≤ 2/(ε*Q) := by
  have pos := h.pos
  have hp := h.order_pos
  refine (prob_coord x (fun w : Equiv.Perm (C ⊕ V) => select (L x) w = c)).le.trans ?_
  cases c with
  | none =>
    simp [prob,select_nonempty (h.nonempty hx),avg_const]
    positivity
  | some c =>
    by_cases hc : c ∈ L x
    · rw [select_prob _ hc]
      have lo : (0:ℝ) < (L x).card := by exact_mod_cast card_pos.mpr (h.nonempty hx)
      rw [← one_div,div_le_div_iff₀ lo (by positivity)]
      linarith only [h.spare x hx]
    have none : ∀ w : Equiv.Perm (C ⊕ V), select (L x) w ≠ some c :=
      fun _ e => hc (select_mem e)
    simp [prob,none,avg_const]
    positivity

theorem Slot.pair (h : Slot ε n Q R J A L B S) (hy : y ∈ S) (hne : x ≠ y) :
    prob (fun ω : Tape V C => select (L y) (ω y) = select (L x) (ω x)) ≤ 2/(ε*Q) := by
  apply resample {y}
  intro u
  simpa [mix,hne] using h.atom hy (select (L x) (u x))

theorem Slot.inner (h : Slot ε n Q R J A L B S) (x : V) :
    prob (fun ω : Tape V C => ∃ y ∈ S.erase x,
      select (L y) (ω y) = select (L x) (ω x)) ≤ (S.card:ℝ)*(2/(ε*Q)) := by
  have := h.pos
  refine (prob_exists (S.erase x) (fun y (ω : Tape V C) =>
    select (L y) (ω y) = select (L x) (ω x))).trans ?_
  have est := sum_le_sum (s := S.erase x) (fun y hy =>
    h.pair (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)
  rw [sum_const,nsmul_eq_mul] at est
  exact est.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le)
    (by positivity))

theorem Slot.outer (h : Slot ε n Q R J A L B S) (hx : x ∈ S) :
    prob (fun ω : Tape V C => select (L x) (ω x) ∈ B x) ≤ ((B x).card:ℝ)*(2/(ε*Q)) := by
  refine (prob_mono (F := fun ω : Tape V C => ∃ c ∈ B x, select (L x) (ω x) = c)
    (fun ω hs => ⟨_,hs,rfl⟩)).trans ?_
  refine (prob_exists (B x) (fun c (ω : Tape V C) => select (L x) (ω x) = c)).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := B x) (fun c _ => h.atom hx c))

end Discard

end
end PCF

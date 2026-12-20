import Conjectures.PCFScheduled

namespace PCF
open Finset
noncomputable section

variable {V C : Type} {R n : ℕ} {f : V → Option C} {σ : V → Fin R}
  {S : Finset V} {δ : ℝ}

theorem past_sum (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    (past f σ i S).card = ∑ j ∈ range i, (slot f σ j S).card := by
  simp only [slot_filter]
  rw [sum_card_fiberwise_eq_card_filter (holes f S) (range i) (fun x => (σ x).val)]
  congr 1
  ext x
  simp [past,holes,and_assoc]

theorem holes_proposers (f : V → Option C) (S : Finset V) :
    (holes f S).card + (proposers f S).card = S.card := by
  simpa only [holes,proposers,ne_eq] using card_filter_add_card_filter_not (s:=S)
    (p:=fun i => f i = none)

theorem past_left (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    (past f σ i S).card + (left f σ i S).card = (holes f S).card := by
  have e : past f σ i S = (holes f S).filter fun x => (σ x).val < i := by
    ext x
    simp [past,holes,and_assoc]
  have e' : left f σ i S = (holes f S).filter fun x => ¬ (σ x).val < i := by
    ext x
    simp [left,holes,and_assoc]
  rw [e,e']
  exact card_filter_add_card_filter_not _

theorem Scheduled.slot_bound (h : Scheduled f σ S n δ) (i : ℕ) (hi : i < R) :
    ((slot f σ i S).card:ℝ) ≤ ((S.card:ℝ) + δ*n)/R := by
  have hle : ((holes f S).card:ℝ) ≤ S.card :=
    by exact_mod_cast (card_le_card (filter_subset _ S) : (holes f S).card ≤ S.card)
  rw [add_div,add_comm]
  exact (sub_le_iff_le_add.mp (abs_le.mp (h i hi)).2).trans
    (add_le_add_right (div_le_div_of_nonneg_right hle (by positivity)) _)

theorem Scheduled.slot_upper (h : Scheduled f σ S n δ) (hn : S.card ≤ n)
    (hd : δ ≤ 1) (i : ℕ) (hi : i < R) :
    ((slot f σ i S).card:ℝ) ≤ 2*n/R := by
  refine (h.slot_bound i hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs : (S.card:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hs,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)]

theorem Scheduled.slot_upper' (h : Scheduled f σ S n δ) (hn : S.card ≤ 2*n)
    (hd : δ ≤ 1) (i : ℕ) (hi : i < R) :
    ((slot f σ i S).card:ℝ) ≤ 3*n/R := by
  refine (h.slot_bound i hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs : (S.card:ℝ) ≤ 2*n := by exact_mod_cast hn
  linarith only [hs,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)]

end
end PCF

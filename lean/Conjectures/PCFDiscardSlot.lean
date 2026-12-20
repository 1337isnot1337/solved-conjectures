import Conjectures.PCFDiscardScore

/-! Resampling a slot leaves the history up to its beginning fixed. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}

omit [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem slot_sub (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    slot f σ i S ⊆ slot f σ i univ :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

theorem old_stage (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (u v : Tape V C) (S : Finset V) (i : ℕ) :
    stage N A f σ (mix (slot f σ i S) u v) i = stage N A f σ u i := by
  apply stage_read
  intro x hx
  have out : x ∉ slot f σ i S :=
    fun h => (mem_filter.mp hx).2.2.ne (mem_filter.mp h).2.2
  exact ite_eq_right out

theorem current (rates : Rates ε Q R J)
    (lists : ∀ x, (A x).card = Q) (hn : n ≤ Q)
    (size : ((slot f σ i S).card:ℝ) ≤ 3*n/R)
    (outside : ∀ x ∈ S, ((slot f σ i (N x)).card:ℝ) ≤ 2*Q/R)
    (spares : ∀ x ∈ S, ∀ ω, ε/2*Q ≤ ((spare N A (stage N A f σ ω i) x).card:ℝ))
    (u : Tape V C) :
    Slot ε n Q R J A (spare N A (stage N A f σ u i))
      (outsideColors N A (stage N A f σ u i) (slot f σ i univ) u) (slot f σ i S) := by
  refine ⟨rates,size,hn,fun x _ => lists x,fun _ _ => sdiff_subset,
    fun x hx => spares x (mem_filter.mp hx).1 u,?_⟩
  intro x hx
  apply le_trans _ (outside x (mem_filter.mp hx).1)
  apply Nat.cast_le.mpr
  unfold outsideColors
  refine card_image_le.trans (card_le_card ?_)
  intro y hy
  obtain ⟨adj,hit⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨adj,(mem_filter.mp hit).2⟩

theorem round_tail (sn : Simple N) (rates : Rates ε Q R J)
    (lists : ∀ x, (A x).card = Q) (hn : n ≤ Q)
    (size : ((slot f σ i S).card:ℝ) ≤ 3*n/R)
    (outside : ∀ x ∈ S, ((slot f σ i (N x)).card:ℝ) ≤ 2*Q/R)
    (spares : ∀ x ∈ S, ∀ ω, ε/2*Q ≤ ((spare N A (stage N A f σ ω i) x).card:ℝ)) :
    prob (fun ω => ε*n/R <
      ((trouble A J ω (stage N A f σ ω (i+1)) (slot f σ i S)).card:ℝ)) ≤
      exp (-((ε/(100*R))^2/16)*n) := by
  apply resample (slot f σ i S)
  intro u
  have h := current rates lists hn size outside spares u
  apply le_trans _ h.tail
  apply prob_mono
  intro v bad
  rw [stage,old_stage] at bad
  exact lt_of_lt_of_le bad (Nat.cast_le.mpr (card_le_card
    (dominates sn u v (slot_sub f σ i S) h)))

end Discard

end
end PCF

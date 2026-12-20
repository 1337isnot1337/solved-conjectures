import Conjectures.PathPairSwap

namespace PathPair.Price
open Finset Real
open scoped Classical
noncomputable section

variable {I A P : Type} [DecidableEq I]
    {t : ℝ} {C : I → ℕ} {R : P → A → Finset I} {S : Finset P}
    {f : P → Option A} {p : P}

def gain (t : ℝ) (C : I → ℕ) (R : P → A → Finset I) (S : Finset P)
    (f : P → Option A) (p : P) :=
  charge R (fun i => credit t (C i) (load R S f i)) p (f p)

def Stable (t : ℝ) (C : I → ℕ) (R : P → A → Finset I) (S : Finset P)
    (f : P → Option A) :=
  ∀ p ∈ S, ∀ a, gain t C R S f p ≤ charge R (fun i => toll t (C i) (load R S f i)) p a

theorem stable_exists [Fintype P] [Fintype A] [Fintype I] (ht : 0 < t)
    (C : I → ℕ) (R : P → A → Finset I) (S : Finset P) : ∃ f, Stable t C R S f := by
  classical
  obtain ⟨f,_,min⟩ := exists_min_image univ (expense t C R S)
    ⟨fun _ => none,mem_univ _⟩
  refine ⟨f,fun p hp a => ?_⟩
  have h := min (Function.update f p a) (mem_univ _)
  exact le_of_add_le_add_left ((add_le_add_left h _).trans (swap_expense ht C hp R f a))

theorem Stable.le_one (h : Stable t C R S f) (hp : p ∈ S) : gain t C R S f p ≤ 1 := by
  simpa [charge,fee,route] using h p hp none

theorem Stable.clipped (h : Stable t C R S f) (hp : p ∈ S) (a : A) :
    gain t C R S f p ≤ min 1 (∑ i ∈ R p a, toll t (C i) (load R S f i)) := by
  refine le_min (h.le_one hp) ?_
  simpa [charge,fee,route] using h p hp (some a)

theorem Stable.capacity (h : Stable t C R S f) (ht : 0 < t) (i : I) :
    load R S f i ≤ C i := by
  by_contra! bad
  have hp : 0 < load R S f i := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hs,hi⟩ := mem_filter.mp hp
  have a := h.le_one hs
  have b := full ht bad.le
  have c : credit t (C i) (load R S f i) ≤
      ∑ j ∈ route R p (f p), credit t (C j) (load R S f j) :=
    single_le_sum (fun _ _ => (credit_pos _ _ _).le) hi
  have d : 0 ≤ fee (f p) := by unfold fee; split <;> norm_num
  unfold gain charge at a
  linarith only [a,b,c,d]

end
end PathPair.Price

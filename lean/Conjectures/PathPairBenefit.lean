import Conjectures.PathPairOptimal

namespace PathPair.Price
open Finset Real
open scoped Classical
noncomputable section

variable {P I A : Type} [Fintype I] [DecidableEq I] {t κ ρ : ℝ}
    {C : I → ℕ} {R : P → A → Finset I} {S : Finset P} {f : P → Option A}

def active (S : Finset P) (f : P → Option A) := S.filter fun p => f p ≠ none

theorem gain_sum (t : ℝ) (C : I → ℕ) (R : P → A → Finset I) (S : Finset P)
    (f : P → Option A) : ∑ p ∈ S, gain t C R S f p =
      ((S.card:ℝ) - (active S f).card) + ∑ i, load R S f i * credit t (C i) (load R S f i) := by
  unfold gain charge
  rw [sum_add_distrib]
  congr 1
  · have h : S.card = (S.filter fun p => f p = none).card + (active S f).card :=
      (card_filter_add_card_filter_not (s := S) (fun p => f p = none)).symm
    unfold fee
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,h,Nat.cast_add,add_sub_cancel_right]
  · let w (i : I) := credit t (C i) (load R S f i)
    have eq (p : P) : ∑ i ∈ route R p (f p), w i =
        ∑ i, if i ∈ route R p (f p) then w i else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl (fun p _ => eq p),sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem skip_bound {B : ℕ} {E : ℝ} (ht : 0 < t) (hk : 0 < κ)
    (he : ρ * exp t ≤ 1 - κ) (hb : ∀ i, B ≤ C i)
    (h : ∑ p ∈ S, gain t C R S f p ≤
      ∑ i, (ρ * C i * toll t (C i) (load R S f i)) + E) :
    (S.card:ℝ) - (active S f).card ≤ E + 2*(∑ i, (C i:ℝ))*exp (-(t*κ)*B) := by
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    underload ht hk he (hb i) (load R S f i)
  rw [sum_add_distrib,← sum_mul,← mul_sum] at h₁
  rw [gain_sum] at h
  linarith only [h,h₁]

omit [Fintype I] in
theorem lookup [Nonempty A] (R : P → A → Finset I) (S : Finset P)
    (f : P → Option A) : ∃ a : P → A, ∀ i,
      ((active S f).filter (fun p => i ∈ R p (a p))).card = load R S f i := by
  let a := fun p => (f p).getD (Classical.arbitrary A)
  refine ⟨a,fun i => ?_⟩
  unfold load
  apply congrArg card
  ext p
  rw [mem_filter,mem_filter]
  cases he : f p <;> simp [active,he,a,route]

end
end PathPair.Price

import Conjectures.ABSSPartCondition

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]
    {L : V → V → Prop} {x u z : V} {S : Finset V} {T : Finset (Perm V)} {q : ℝ}

/-- Counting subsets of successful tests gives the exponential moment
without any independence assumption between slots. -/
theorem partner_subsets (S : Finset V) (x : V) (σ : Perm V) (L : V → V → Prop) :
    (2:ℝ)^(partners L x S σ).card =
      ∑ U ∈ S.powerset, if ∀ y ∈ U, L (σ x) (σ y) then (1:ℝ) else 0 := by
  have e : (S.powerset.filter fun U => ∀ y ∈ U, L (σ x) (σ y)) =
      (partners L x S σ).powerset := by
    ext U
    simp only [mem_filter,mem_powerset,partners]
    constructor
    · exact fun ⟨s,h⟩ y m => mem_filter.mpr ⟨s m,h y m⟩
    exact fun h => ⟨fun _ m => (mem_filter.mp (h m)).1,fun _ m => (mem_filter.mp (h m)).2⟩
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem hit_moment (L : V → V → Prop) (x : V) (S : Finset V) (T : Finset (Perm V)) :
    ∑ σ ∈ T, (2:ℝ)^(partners L x S σ).card = ∑ U ∈ S.powerset, vol (hit L x U T) := by
  simp_rw [partner_subsets]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro U _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

open Real

theorem moment (hn : 5 ≤ Fintype.card V) (nq : 0 ≤ q) (high : q ≤ 1)
    (a : cap L q) (h : Holds u T) (hx : x ∉ S) (hu : u ∉ S) :
    (∑ σ ∈ T, (2:ℝ)^(partners L x S σ).card) ≤ exp (q/5*vol S) * vol T := by
  rw [hit_moment]
  have bound (U) (m : U ∈ S.powerset) :
      vol (hit L x U T) ≤ (q/5)^U.card * vol T :=
    hit_bound hn nq high a h (fun w => hx (mem_powerset.mp m w))
      (fun w => hu (mem_powerset.mp m w))
  refine (sum_le_sum bound).trans ?_
  have e : ∑ U ∈ S.powerset, (q/5)^U.card = (1+q/5)^S.card := by
    simpa only [prod_const] using (prod_one_add (f:=fun _ : V => q/5) S).symm
  rw [← sum_mul,e]
  apply mul_le_mul_of_nonneg_right _ (vol_nonneg _)
  rw [vol,mul_comm (q/5),exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (q/5)]) _
end
end ABSS.Part

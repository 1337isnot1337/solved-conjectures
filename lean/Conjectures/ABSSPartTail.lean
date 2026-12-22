import Conjectures.ABSSPartExp

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]
    {L : V → V → Prop} {x u z : V} {S : Finset V} {T : Finset (Perm V)} {q : ℝ}

open Real

def bad (q : ℝ) (L : V → V → Prop) (x : V) (S : Finset V) : Finset (Perm V) :=
  univ.filter fun σ : Perm V => q * vol S < vol (partners L x S σ)

def risk (q b : ℝ) := 4 * exp (-(q*b)/4)

omit [Fintype V] in
theorem partner_erase (x u : V) (S : Finset V) (σ : Perm V) (L : V → V → Prop) :
    (2:ℝ)^(partners L x S σ).card ≤ 4 * 2^(partners L x ((S.erase x).erase u) σ).card := by
  have h : partners L x S σ ⊆ insert x (insert u (partners L x ((S.erase x).erase u) σ)) := by
    intro y m
    obtain ⟨l,r⟩ := mem_filter.mp m
    by_cases hx : y = x
    · exact mem_insert.mpr (Or.inl hx)
    by_cases hu : y = u
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hu))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_erase.mpr ⟨hu,mem_erase.mpr ⟨hx,l⟩⟩,r⟩))
  have w := (card_le_card h).trans ((card_insert_le _ _).trans
    (Nat.add_le_add (card_insert_le _ _) le_rfl))
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) w).trans ?_
  rw [pow_succ,pow_succ]
  exact le_of_eq (by ring)

theorem level {σ : Perm V} (m : σ ∈ bad q L x S) :
    exp (q*vol S/2) ≤ (2:ℝ)^(partners L x S σ).card := by
  have log2 : (1:ℝ)/2 ≤ log 2 := by
    have w := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at w
    linarith
  rw [← exp_log (by positivity : (0:ℝ) < 2^(partners L x S σ).card),log_pow,exp_le_exp]
  have a : q*vol S < ((partners L x S σ).card:ℝ) := (mem_filter.mp m).2
  linarith [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) (partners L x S σ).card)]

theorem tail (hn : 5 ≤ Fintype.card V) (nq : 0 ≤ q) (high : q ≤ 1)
    (a : cap L q) (h : Holds u T) {b : ℝ} (lo : b ≤ vol S) :
    vol (bad q L x S ∩ T) ≤ risk q b * vol T := by
  let U := (S.erase x).erase u
  have hx : x ∉ U := fun m => notMem_erase _ _ (mem_erase.mp m).2
  have hu : u ∉ U := notMem_erase _ _
  have ev := moment hn nq high a h hx hu
  have step : ∀ σ ∈ bad q L x S ∩ T,
      exp (q*vol S/2) ≤ 4*(2:ℝ)^(partners L x U σ).card :=
    fun σ m => (level (mem_inter.mp m).1).trans (partner_erase _ _ _ _ _)
  have lc := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,← mul_sum] at lc
  apply le_of_mul_le_mul_right _ (exp_pos (q*vol S/2))
  refine lc.trans ?_
  have mono := sum_le_sum_of_subset_of_nonneg (f:=fun σ : Perm V =>
    (2:ℝ)^(partners L x U σ).card)
    (show bad q L x S ∩ T ⊆ T from inter_subset_right) (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (mono.trans ev) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have sz : vol U ≤ vol S := vol_mono ((erase_subset _ _).trans (erase_subset _ _))
  have fac : exp (q/5 * vol U) ≤ exp (-(q*b)/4) * exp (q*vol S/2) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left sz nq, mul_le_mul_of_nonneg_left lo nq,
      mul_nonneg nq (vol_nonneg S)]
  unfold risk
  linarith only [mul_le_mul_of_nonneg_right fac (vol_nonneg T)]
end
end ABSS.Part

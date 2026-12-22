import Conjectures.UlamMomentEqual
import Conjectures.UlamMomentAxis

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {x y : I → Fin n}

theorem injection_count (pn : 0 < n) (few : 2*(Fintype.card I)^2 ≤ n) :
    (n:ℝ)^Fintype.card I ≤ 2*((univ.filter (Injective : (I → Fin n) → Prop)).card:ℝ) := by
  have _ : NeZero n := ⟨pn.ne'⟩
  have h : prob (fun w : I → Fin n => ¬ Injective w) ≤ 1/2 := by
    refine (collision (I:=I) (id : Fin n → Fin n) (v:=(n:ℝ)⁻¹)
      (by positivity) (fun a => by simpa using (prob_singleton a).le)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have : 2*(Fintype.card I:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast few
    linarith
  have b : 1/2 ≤ prob (fun w : I → Fin n => w ∈ univ.filter Injective) := by
    apply le_trans _ (prob_mono (E:=Injective) (fun _ u => mem_filter.mpr ⟨mem_univ _,u⟩))
    linarith only [h,complementary (Injective : (I → Fin n) → Prop)]
  rw [Embed.prob_mem,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at b
  have := (le_div_iff₀ (by positivity)).mp b
  linarith

theorem agrees_high (pn : 0 < n) (few : 2*(Fintype.card I)^2 ≤ n)
    (hx : Injective x) (hy : Injective y) :
    (n:ℝ)^Fintype.card I * prob (agrees x y) ≤ 2 := by
  refine (mul_le_mul_of_nonneg_right (injection_count (I:=I) pn few)
    (prob_nonneg (agrees x y))).trans ?_
  rw [mul_assoc,agrees_count hx hy,mul_one]

theorem move_prob (E F : Equiv.Perm (Fin n) → Prop) :
    prob (fun σ : Move n => E σ.1 ∧ F σ.2) = prob E * prob F := by
  rw [prob_bind,mul_comm]
  conv_rhs => arg 2; unfold prob
  rw [← avg_mul]
  congr 1
  funext x
  by_cases e : E x
  · simp [e]
  simp [e,prob,avg_const]

end
end Ulam.Moment

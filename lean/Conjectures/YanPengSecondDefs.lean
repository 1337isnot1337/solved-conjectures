import Conjectures.YanPengSparsePerfection.Lagrange

/-! The comparison host is the complete r-graph with one missing edge. -/

namespace YanPengSparsePerfection

open Finset

def deleted (r : ℕ) {q : ℕ} (e : Finset (Fin q)) : Finset (Finset (Fin q)) :=
  (complete r q).erase e

theorem deleted_uniform (r : ℕ) {q : ℕ} (e : Finset (Fin q)) : IsUniform r (deleted r e) :=
  fun _ h => complete_uniform r q _ (mem_of_mem_erase h)

variable {r q : ℕ} {e : Finset (Fin q)}

theorem deleted_cost (he : e.card = r) (x : Fin q → ℝ) :
    lagPoly r (deleted r e) x + (r.factorial:ℝ) * ∏ i ∈ e, x i =
      lagPoly r (complete r q) x := by
  unfold lagPoly deleted
  have mem : e ∈ complete r q := mem_powersetCard.mpr ⟨subset_univ _,he⟩
  rw [← mul_add,sum_erase_add _ _ mem]

theorem deleted_lower (he : e.card = r) (hq : 0 < q) :
    dval r q - (r.factorial:ℝ)/(q:ℝ)^r ≤ lagrangian r (deleted r e) := by
  let u := fun _ : Fin q => 1/(q:ℝ)
  have hu : u ∈ simplex (Fin q) := by
    refine ⟨fun _ => by unfold u; positivity,?_⟩
    simp only [u,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hval : lagPoly r (complete r q) u = dval r q := by
    unfold lagPoly complete dval
    have := esym_uniform r (univ : Finset (Fin q)) (1/(q:ℝ))
    unfold esym at this
    rw [show u = (fun _ => 1/(q:ℝ)) from rfl,this,
      Nat.descFactorial_eq_factorial_mul_choose,card_univ,Fintype.card_fin]
    push_cast
    rw [div_pow,one_pow]
    ring
  have eq := deleted_cost he u
  rw [hval,show (∏ i ∈ e, u i) = 1/(q:ℝ)^r by simp [u,he],← mul_div_assoc,mul_one] at eq
  apply le_trans _ (lagPoly_le_lagrangian r _ hu)
  linarith only [eq]

end YanPengSparsePerfection

import Conjectures.UlamOddTall
import Conjectures.UlamOddAlignDefs

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {Q : System (Fin n)} {T : Finset (Fin n)}

theorem row_core (a : Uniform (d+1) Q) (inside : ∀ e ∈ Q, e ⊆ T) (W : Finset (Fin n)) :
    Q.card ≤ W.card^(d+1) + ∑ x ∈ T \ W, degree Q x := by
  have sub : avoid Q (T \ W) ⊆ powersetCard (d+1) W := by
    intro e he
    obtain ⟨q,dis⟩ := mem_avoid.mp he
    apply mem_powersetCard.mpr
    refine ⟨?_,a e q⟩
    intro x hx
    by_contra no
    exact disjoint_left.mp dis hx (mem_sdiff.mpr ⟨inside _ q hx,no⟩)
  exact (avoid_loss _ _).trans (Nat.add_le_add_right
    ((card_le_card sub).trans (power_bound _ _)) _)

theorem row_mass (hd : 1 ≤ d) (a : Uniform (d+1) Q) (inside : ∀ e ∈ Q, e ⊆ T)
    {t : ℝ} (pos : 0 < t) (size : t^(d+1) ≤ 4*(Q.card:ℝ)) :
    t^(d+1) ≤ 8 * ∑ x ∈ T, min (degree Q x:ℝ) (t^d) := by
  let W := T.filter fun x => t^d ≤ (degree Q x:ℝ)
  let f (x : Fin n) := min (degree Q x:ℝ) (t^d)
  have compare {S} (s : S ⊆ T) : ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x :=
    sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => le_min (by positivity) (by positivity))
  have high : (W.card:ℝ)*t^d ≤ ∑ x ∈ T, f x := by
    apply le_trans _ (compare (filter_subset _ _ : W ⊆ T))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hx => le_min (mem_filter.mp hx).2 le_rfl
  by_cases rich : t ≤ 4*(W.card:ℝ)
  · have est := mul_le_mul_of_nonneg_right rich (pow_nonneg pos.le d)
    rw [pow_succ']
    change t*t^d ≤ 8 * ∑ x ∈ T, f x
    linarith [show 0 ≤ (W.card:ℝ)*t^d by positivity]
  have low : (∑ x ∈ T \ W, (degree Q x:ℝ)) ≤ ∑ x ∈ T, f x := by
    apply le_trans _ (compare (show T \ W ⊆ T from sdiff_subset))
    apply sum_le_sum
    intro x hx
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    exact le_min le_rfl (le_of_not_ge fun h => j (mem_filter.mpr ⟨i,h⟩))
  have few : 16*(W.card:ℝ)^(d+1) ≤ t^(d+1) := by
    calc
      _ ≤ (4:ℝ)^(d+1)*(W.card:ℝ)^(d+1) := by
        have e : (16:ℝ) = 4^2 := by norm_num
        rw [e]
        gcongr <;> first | omega | norm_num
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (le_of_not_ge rich) _
  have count : (Q.card:ℝ) ≤ (W.card:ℝ)^(d+1) + ∑ x ∈ T \ W, (degree Q x:ℝ) := by
    exact_mod_cast row_core a inside W
  change t^(d+1) ≤ 8 * ∑ x ∈ T, f x
  linarith [show 0 ≤ t^(d+1) by positivity]

end Low

end
end Ulam.Odd

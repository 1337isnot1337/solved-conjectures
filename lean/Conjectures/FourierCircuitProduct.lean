import Conjectures.FourierCircuitSample

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

namespace Circuits
open ABSS Real
variable {G : Type} [Fintype G] [DecidableEq G]

def missed (F : Finset (Finset G)) (ω : G → Bool) := ∀ T ∈ F, ¬hit T ω

omit [Fintype G] [DecidableEq G] in
theorem hit_local {T : Finset G} {u v : G → Bool} (h : ∀ x ∈ T, u x = v x) :
    hit T u ↔ hit T v :=
  ⟨fun l x hx => (h x hx).symm.trans (l x hx),fun l x hx => (h x hx).trans (l x hx)⟩

theorem miss_prob (F : Finset (Finset G)) (p : ℝ) (dis : Apart F) :
    chance (draw p) (missed F) = ∏ T ∈ F, (1-p^T.card) := by
  induction F using Finset.induction_on with
  | empty => simp [chance_eq,avg,missed,draw_sum]
  | @insert T F out ih =>
    have df : Apart F := fun _ h _ k n => dis (mem_insert_of_mem h) (mem_insert_of_mem k) n
    let E := fun ω : G → Bool => ¬hit T ω
    have eq : missed (insert T F) = fun ω => E ω ∧ missed F ω := by
      ext ω
      simp [missed,E]
    have f : chance (draw p) E = 1-p^T.card := by
      rw [show E = fun ω => ¬hit T ω from rfl,chance_not (draw_sum p),hit_prob]
    rw [eq,draw,law_independent (coin_sum p) T E (missed F)]
    · rw [← show draw p = law (coin (G:=G) p) from rfl,f,ih df,prod_insert out]
    · exact fun _ _ h => not_congr (hit_local h)
    intro u v h
    have e (S : Finset G) (m : S ∈ F) : ¬hit S u ↔ ¬hit S v := by
      have d : Disjoint S T := dis (mem_insert_of_mem m) (mem_insert_self _ _)
        (by rintro rfl; exact out m)
      exact not_congr (hit_local fun x hx => h x (disjoint_left.mp d hx))
    exact ⟨fun c S m => (e _ m).mp (c _ m),fun c S m => (e _ m).mpr (c _ m)⟩

theorem miss_bound {p a : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1)
    (F : Finset (Finset G)) (dis : Apart F) (many : a ≤ (F.card:ℝ))
    (short : ∀ T ∈ F, T.card ≤ 7) :
    chance (draw p) (missed F) ≤ exp (-(a*p^7)) := by
  rw [miss_prob F p dis]
  calc
    _ ≤ ∏ _ ∈ F, exp (-(p^7)) := by
      apply prod_le_prod₀
      · exact fun _ _ => sub_nonneg.mpr (pow_le_one₀ lo hi)
      intro T ht
      linarith only [pow_le_pow_of_le_one lo hi (short T ht),add_one_le_exp (-(p^7))]
    _ = exp (F.card * (-(p^7))) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := by
      rw [mul_neg,exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right many (by positivity)


end Circuits
end
end FourierDim

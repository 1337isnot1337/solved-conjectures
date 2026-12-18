import Conjectures.CostelloUnits

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {a : I → ℤ} {q : ℕ} [NeZero q] {ε : ℝ}

theorem form_change (ha : Rich a) (hu : InvertibleAt a q)
    {f g : I → ZMod q → ℝ} (hf : ∀ i, UnitRange (f i))
    {i : I} (he : ∀ j, j ≠ i → f j = g j) (hε : 0 ≤ ε)
    (hd : ∀ t, ‖hat (f i) t - hat (g i) t‖ ≤ ε) :
    |form a f - form a g| ≤ ε := by
  obtain ⟨j,k,hj,hk,hkj,haj,hak⟩ := ha.others i
  have hb (t : ZMod q) :
      ‖(∏ u, hat (f u) ((a u:ZMod q)*t)) - ∏ u, hat (g u) ((a u:ZMod q)*t)‖ ≤
        ε * (‖hat (f j) ((a j:ZMod q)*t)‖ * ‖hat (f k) ((a k:ZMod q)*t)‖) := by
    have hh : (∏ u ∈ univ.erase i, hat (g u) ((a u:ZMod q)*t)) =
        ∏ u ∈ univ.erase i, hat (f u) ((a u:ZMod q)*t) :=
      prod_congr rfl fun u h => by rw [he _ (mem_erase.mp h).1]
    have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hj,mem_univ _⟩
    have hk' : k ∈ (univ.erase i).erase j := mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hk,mem_univ _⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun u => hat (g u) ((a u:ZMod q)*t)) (mem_univ i),hh,← sub_mul,norm_mul,
      norm_prod,← mul_prod_erase _ _ hj',← mul_prod_erase _ _ hk']
    apply mul_le_mul (hd _) _ (by positivity) hε
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun u _ => hat_le (hf u) _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,form_hat,form_hat,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun t _ => hb t).trans
  rw [← mul_sum]
  exact mul_le_of_le_one_right hε (cross (hu j haj) (hu k hak) (hf j) (hf k))

theorem mono_change (ha : Rich a) (hu : InvertibleAt a q)
    {f g : ZMod q → ℝ} (hf : UnitRange f) (hg : UnitRange g) (hε : 0 ≤ ε)
    (hd : ∀ t, ‖hat f t - hat g t‖ ≤ ε) :
    |mono a f - mono a g| ≤ Fintype.card I * ε := by
  let v (s : Finset I) := form a (fun i => if i ∈ s then f else g)
  have h (s : Finset I) : |v s - mono a g| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp [v,mono]
    | @insert i s hi ih =>
      have hh : |v (insert i s) - v s| ≤ ε := by
        refine form_change ha hu (i:=i) (fun _ => ?_) ?_ hε ?_
        · split <;> assumption
        · intro j hj;simp [hj]
        · intro t;simpa [hi] using hd t
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ (v s) _).trans (add_le_add hh ih)
  simpa [v,mono] using h univ

end
end Costello

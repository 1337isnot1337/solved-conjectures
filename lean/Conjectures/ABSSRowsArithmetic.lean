import Conjectures.ABSSRowsPrices

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section



theorem charge_price {b m M K X : ℝ} (large : 1024 ≤ X) (hb : 0 ≤ b) (width : b ≤ X)
    (mass : X^17 ≤ m) (hm : 0 ≤ M) (big : M ≤ X^61)
    (tail : tiny b K ≤ (X^200)⁻¹) :
    charge b (X^10) m M K ≤ 12/X^5 := by
  have hx : 1 ≤ X := by linarith
  have xp : 0 < X := by linarith
  have mp : 0 < m := lt_of_lt_of_le (by positivity) mass
  have rn : 0 ≤ rowCost b (X^10) m := by unfold rowCost; positivity
  have tn : 0 ≤ tiny b K := by unfold tiny; positivity
  have sq : M^2 ≤ X^122 := by
    calc
      _ ≤ (X^61)^2 := by gcongr
      _ = _ := by rw [← pow_mul]
  have cu : M^3 ≤ X^183 := by
    calc
      _ ≤ (X^61)^3 := by gcongr
      _ = _ := by rw [← pow_mul]
  have pair : 2*M^2*X^10 ≤ X^133 := by
    calc
      _ ≤ X*X^122*X^10 := by gcongr; linarith only [large]
      _ = _ := by ring
  obtain ⟨a,b⟩ := collision_price large hb width mass
  unfold charge
  refine (add_le_add (add_le_add (add_le_add (add_le_add a
    (monomial hx sq rn b (by decide))) (monomial hx pair rn b (by decide)))
    (monomial hx sq tn tail (by decide))) (monomial hx cu tn tail (by decide))).trans ?_
  exact le_of_eq (by ring)

theorem affordable {B p K X : ℝ} {b : ℕ} (large : 1024 ≤ X) (hB : 0 < B)
    (hp : 0 < p) (hb : 0 < b) (width : (b:ℝ) ≤ X) (mass : X^17 ≤ p*B/2)
    (big : 2*B ≤ X^61) (tail : tiny b K ≤ (X^200)⁻¹) : Budget B (X^10) p K b := by
  have hx : 1 ≤ X := by linarith
  have xp : 0 < X := by linarith
  refine ⟨hb,hB,hp,by positivity,?_,?_,?_⟩
  · calc
      _ ≤ X*X := by gcongr; linarith only [large]
      _ = X^2 := by ring
      _ ≤ X^17 := pow_le_pow_right₀ hx (by decide)
      _ ≤ _ := mass
  · calc
      _ ≤ X*X^10 := by gcongr; linarith only [large]
      _ = X^11 := by ring
      _ ≤ X^17 := pow_le_pow_right₀ hx (by decide)
      _ ≤ _ := mass
  have cost := charge_price large (Nat.cast_nonneg _) width mass (by positivity) big tail
  calc
    _ ≤ 8*(4*(b:ℝ))*(12/X^5) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = 384*(b:ℝ)/X^5 := by ring
    _ ≤ X*X/X^5 := by gcongr; linarith only [large]
    _ ≤ 1 := by
      rw [div_le_one (by positivity),← pow_two]
      exact pow_le_pow_right₀ hx (by decide)
end
end ABSS.Rows

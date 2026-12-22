import Conjectures.FastJLScale

/-! Existence and cost of the layer used at each active level. -/
namespace FastJL
open Real
noncomputable section

variable {I : Type} [Fintype I] {a b l p m : ℕ}

theorem layer_sqrt (hb : 1 < b) (hl : 0 < l) :
    8 ≤ damping b l * √(↑(size b l^4 : ℕ) : ℝ) := by
  have he : 8 ≤ size b l :=
    (show 8 ≤ 2^3 by decide).trans ((Nat.pow_le_pow_left hb _).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 16*l)))
  have hz : 0 < size b l := by omega
  rw [damping,Nat.cast_pow,show (4:ℕ) = 2*2 by rfl,pow_mul,sqrt_sq (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)

theorem layer_order (ha : 2^a = b) (l : ℕ) :
    2^(a*(16*l)*4) = size b l^4 := by
  rw [pow_mul,pow_mul,ha,size]

theorem layer_dvd (hI : Fintype.card I = (b^1024)^p) (hl : l ≤ p) :
    Fintype.card I = Fintype.card I / size b l^4 * size b l^4 := by
  symm
  apply Nat.div_mul_cancel
  rw [hI,← heavy_size b hl]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (8:ℕ) ≠ 0)) _

theorem scale_layer (ha : 2^a = b) (hb : 1 < b) (hI : Fintype.card I = (b^1024)^p)
    (hp : 0 < l) (hl : l ≤ p) :
    ∃ L : Layer I (capSize b p l) (damping b l),
      L.A.cost ≤ 3*↑(a*(16*l)*4:ℕ)*(Fintype.card I:ℝ) := by
  have hh : 2 ≤ size b l^4 :=
    (show 2 ≤ size b l from hb.trans_le (size_ge hb hp)).trans
      (le_self_pow₀ (hb.le.trans (size_ge hb hp)) (by decide))
  exact layer (layer_dvd hI hl) (layer_order ha _) hh (layer_sqrt hb hp)
    ((heavy_size b hl).le.trans_eq hI.symm)

def unitCost (a m : ℕ) : ℝ := (m+m)*(3*a*64)+(m+m+1)
theorem unitCost_pos (a m : ℕ) : 0 < unitCost a m := by unfold unitCost; positivity

theorem scale_cost (hp : 0 < l) {r : ℕ} {ρ : ℝ} {L : Layer I r ρ}
    (hc : L.A.cost ≤ 3*↑(a*(16*l)*4:ℕ)*(Fintype.card I:ℝ)) (w : Dice I m) :
    (L.chain (m+m) w).cost ≤ unitCost a m*l*Fintype.card I := by
  have h₁ : 1 ≤ (l:ℝ) := by exact_mod_cast hp
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show (0:ℝ) ≤ ((m:ℝ)+m+1)*Fintype.card I by positivity)
  rw [Layer.chain_cost,unitCost]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl).trans ?_
  push_cast
  linarith

end
end FastJL

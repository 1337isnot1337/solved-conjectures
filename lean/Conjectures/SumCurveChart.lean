import Conjectures.SumCurveSeating
import Conjectures.SumCurveLiftSupply

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

variable {S T X : Type} [Fintype S] [Fintype X]

/-- All but a controlled number of target sums can be made by one
of the prescribed pairs, with a bounded number of choices per label. -/
def Chart (P : Plan true 2 (2*n) S T) (t Q x : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : T → Y → ℤ) (B : Finset ℕ),
    Q*t*Fintype.card Y ≤ (Q+2)*x ∧ B.card ≤ errors Q*x^2 ∧
    (∀ a, P.mark a < n → ∀ y, F a y ∈ Icc (1:ℤ) ((n+6:ℤ)*x^2)) ∧
    ∀ j < 2*n*x^2, j ∉ B → ∃ (p : S) (d : Fin 2 → Y),
      F (P.team p 0) (d 0) + F (P.team p 1) (d 1) = (j:ℤ)+2

def gaps (D : Finset ℕ) (P : ℕ) :=
  (D ×ˢ range P).image fun i => P*i.1+i.2

theorem gaps_card (D : Finset ℕ) (P : ℕ) : (gaps D P).card ≤ D.card * P :=
  card_image_le.trans_eq (by rw [card_product,card_range])

theorem gaps_miss {D : Finset ℕ} (h : j ∉ gaps D P) (hp : 0 < P) :
    j/P ∉ D :=
  fun hj => h (mem_image.mpr ⟨(j/P,j%P),mem_product.mpr
    ⟨hj,mem_range.mpr (Nat.mod_lt _ hp)⟩,Nat.div_add_mod _ _⟩)

variable (G : Stage true 2 (2*n) m S T X)

theorem inside (ht : G.Tight) (ω : G.Ω) (v : (T × Fin m) × X)
    (h : G.P.mark v.1.1 < n) : G.mark ω v < (n+2:ℤ)*G.b^2 := by
  have hu := G.tight_U ht
  rw [Stage.U,add_mul,add_mul,add_mul] at hu
  have hb : n*G.V ≤ (n+2)*G.b^2 := by
    rw [add_mul]
    simp only [mul_assoc] at hu
    omega
  have hf : (G.fine (G.digit ω v) : ℤ) < G.V := by exact_mod_cast G.fine_lt _
  rw [Stage.mark]
  have hm := mul_le_mul_of_nonneg_right (show G.P.mark v.1.1 + 1 ≤ n by omega)
    (Int.natCast_nonneg G.V)
  have hn : (n:ℤ)*G.V ≤ (n+2:ℤ)*G.b^2 := by exact_mod_cast hb
  linarith

theorem below (hb : 0 < b) (hP : 0 < P) (hp : (n+5)*P ≤ (n+6)*u^2)
    {x a : ℤ} (ha : a < (n+2:ℤ)*b^2) (hx : 0 ≤ x ∧ x ≤ P*(a+3)) :
    x+1 ∈ Icc (1:ℤ) ((n+6:ℤ)*(↑(b*u:ℕ):ℤ)^2) := by
  have h₁ : (n+5:ℤ)*P ≤ (n+6:ℤ)*u^2 := by exact_mod_cast hp
  have h₂ : (1:ℤ) ≤ (b:ℤ)^2 := by exact_mod_cast (show 1 ≤ b^2 from pow_pos hb 2)
  have hl : a+3 < (n+5:ℤ)*b^2 := by linarith
  have ht := mul_lt_mul_of_pos_left hl (by positivity : 0 < (P:ℤ))
  have hh := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (b:ℤ))
  rw [mem_Icc,Nat.cast_mul,mul_pow]
  constructor <;> linarith

end
end SumCurve

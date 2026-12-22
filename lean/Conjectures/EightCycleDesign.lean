import Conjectures.EightCycleSeparator

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {u p b n k l : ℕ} {I J F : Type*}


structure Design (U V : Type*) [Fintype U] [Fintype V] (N M Q b : ℕ)
    (R : U → V → Prop) : Prop where
  indices : Fintype.card U = N*Q
  size : Fintype.card V = M*Q
  block : ∀ e, (neighbors R e).card = M
  through : ∀ w, (neighbors (flip R) w).card = N
  thin : ∀ C, Twice R C → b * C.card < N

def cols (k : ℕ) := k*k + (2*k+2)

theorem rows_count (k : ℕ) : Fintype.card (Width k) = k+2 := by
  simp [Width, Fintype.card_option]

theorem digit_count (k : ℕ) : Fintype.card (Digits k) = cols k := by
  simp [Digits,cols,Fintype.card_sum,Fintype.card_prod]

theorem board_count (I J F : Type*) [Fintype I] [Fintype J] [Fintype F]
    [h : Fintype (Board I J F)] :
    Fintype.card (Board I J F) = Fintype.card F ^ (Fintype.card I * Fintype.card J) := by
  let v : Fintype (Board I J F) := Pi.instFintype
  rw [Subsingleton.elim h v]
  unfold Board
  rw [Fintype.card_fun,Fintype.card_prod]

theorem neighbors_card {U V : Type*} {R : U → V → Prop} {x : U} {n : ℕ}
    (i j : Fintype V) (h : (@neighbors U V i R x).card = n) :
    (@neighbors U V j R x).card = n := by rwa [Subsingleton.elim j i]

variable [Fintype J] [Nonempty J] [Fact p.Prime]

theorem design (hu : 0 < u) (hk : k < u) (hb : 0 < b) (hup : u ≤ p)
    (hp : Fintype.card J * u^(k+1) < p)
    (h₁ : 2*factor (Width k × J) b ≤ p) (h₂ : budget k J b < p) :
    Design (Index (Width k) J (Digits k) (ZMod p))
      (Point (Width k) J (Digits k) (ZMod p) (slopes J k u p))
      (p^((k+2)*Fintype.card J)) (u^(k*k*Fintype.card J))
      (p^((k+2)*cols k)) b (allows (T:=slopes J k u p)) := by
  have hi : Fintype.card (Board (Width k) J (ZMod p)) = p^((k+2)*Fintype.card J) := by
    rw [board_count,rows_count,ZMod.card]
  have ho : Fintype.card (Board (Width k) (Digits k) (ZMod p)) = p^((k+2)*cols k) := by
    rw [board_count,rows_count,digit_count,ZMod.card]
  have he : (slopes J k u p).card = u^(k*k*Fintype.card J) := by
    rw [slopes_size _ _ hu hup,← pow_mul,← pow_mul,mul_assoc]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Index
    rw [Fintype.card_prod,hi,ho]
  · unfold Point
    rw [Fintype.card_prod,Fintype.card_coe,he,ho]
  · intro e
    exact neighbors_card _ _ ((set_size (slopes J k u p) e).trans he)
  · intro w
    rw [← hi]
    have ht := multiplicity w
    rw [board_count] at ht ⊢
    exact neighbors_card _ _ ht
  · intro C hc
    rw [← hi]
    exact small_family hu hk hb hp h₁ h₂ hc

end
end EightCycle.Copies

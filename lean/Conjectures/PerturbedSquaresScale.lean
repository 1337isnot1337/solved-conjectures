import Conjectures.PerturbedSquaresCells

/-! Uniform power saving on one rectangle of the addition table. -/

namespace PerturbedSquares
open Finset
noncomputable section

def threshold (L H M P : ℕ) := L^40 * (4^10*((2*H)^2)^5*(2*M)^9)^4 * P

lemma small_error {L z D X P m H M R : ℕ}
    (hx : X ≤ m^2) (hD : D^20 ≤ P*X) (hm : threshold L H M P ≤ m)
    (hr : R ≤ M*m) (hz : z^10 ≤ 4^10*((2*H)^2*D)^5*(2*R)^9) :
    L*z ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : (40 : ℕ) ≠ 0)).mp
  calc
    _ = L^40 * (z^10)^4 := by rw [mul_pow,← pow_mul]
    _ ≤ L^40 * (4^10*((2*H)^2*D)^5*(2*(M*m))^9)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hz.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr) _))) _)
    _ = L^40 * (4^10*((2*H)^2)^5*(2*M)^9)^4 * D^20 * m^36 := by ring
    _ ≤ L^40 * (4^10*((2*H)^2)^5*(2*M)^9)^4 * (P*m^2) * m^36 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hD.trans (Nat.mul_le_mul_left _ hx)))
    _ = threshold L H M P * m^38 := by unfold threshold; ring
    _ ≤ m*m^38 := Nat.mul_le_mul_right _ hm
    _ = m^39 := (pow_succ' m 38).symm
    _ ≤ _ := by
      by_cases h : m = 0
      · simp [h]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)

lemma small_occupied {R M m L w n : ℕ} (hw : w*n ≤ 2*R) (hn : 2*M*L ≤ n)
    (hr : R ≤ M*m) (hM : 0 < M) : L*w ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*M by positivity)
  calc
    _ = w*(2*M*L) := by ring
    _ ≤ w*n := Nat.mul_le_mul_left _ hn
    _ ≤ _ := hw
    _ ≤ 2*(M*m) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

lemma small_group {E : Finset ℕ} {X H D M m P t T : ℕ} {a b : ℕ → ℕ} {A B : Set ℕ}
    (hH : 0 < H) (hd : 1 ≤ D) (hD : DivisorBound X D) (hM : 0 < M)
    (ha : ∀ i ∈ E, a i ∈ A) (hb : ∀ i ∈ E, b i ∈ B)
    (he : ∀ i ∈ E, a i + b i = i^2)
    (hx : ∀ i ∈ E, H ≤ i ∧ i^2+H ≤ X)
    (hp : ∀ i ∈ E, ∀ j ∈ E, a i + b j ≤ X)
    (hs : X ≤ m^2) (hP : D^20 ≤ P*X) (hm : threshold (6*t*T) H M P ≤ m)
    (hA : 2*M*(6*t*T) ≤ (cut A H).card) (hB : 2*M*(6*t*T) ≤ (cut B H).card)
    (hr : (cut (sums A B) X).card ≤ M*m) :
    (2*t*T)*E.card ≤ m := by
  obtain ⟨u,v,hu,hv,hz⟩ := images_bound hH hd hD ha hb he hx hp
  have h₁ := small_occupied hu hB hr hM
  have h₂ := small_occupied hv hA hr hM
  have h₃ := small_error hs hP hm hr hz
  have h₄ := Nat.mul_le_mul_left (6*t*T) (show E.card ≤ u+v+(E.card-u-v) by omega)
  linarith only [h₁,h₂,h₃,h₄]

lemma div_group {α : Type} (E : Finset α) (f : α → ℕ) {m t T : ℕ} (ht : 0 < t)
    (hf : ∀ i ∈ E, f i < t)
    (hb : ∀ j < t, 2*t*T*(E.filter fun i => f i = j).card ≤ m) :
    2*T*E.card ≤ m := by
  have hf' : Set.MapsTo f (↑E) (↑(range t)) := fun _ hi => mem_range.mpr (hf _ hi)
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [card_eq_sum_card_fiberwise hf',← mul_assoc,show t*(2*T)=2*t*T by ring,mul_sum]
  exact (sum_le_sum fun j hj => hb j (mem_range.mp hj)).trans_eq (by simp)

end
end PerturbedSquares

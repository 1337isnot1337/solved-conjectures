import Conjectures.PathPairWord
import Conjectures.PathPairDefs

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

open Filter Real
variable {n m Q d : ℕ} {P σ : ℝ}

theorem prod_range (hm : 0 < m) (mq : m ≤ Q) (hσ : 1 ≤ σ*m)
    (lo : (m:ℝ)^d ≤ P) (hi : P ≤ (Q:ℝ)^d) :
    ∃ q : Fin d → ℕ, (∀ k, m ≤ q k ∧ q k ≤ Q) ∧ P ≤ Fintype.card (Word q) ∧
      (Fintype.card (Word q):ℝ) ≤ P*(1+σ) := by
  let ok (u : ℕ) := P ≤ u ∧ ∃ q : Fin d → ℕ, (∀ k, m ≤ q k ∧ q k ≤ Q) ∧ ∏ k, q k = u
  have seed : ∃ u, ok u :=
    ⟨Q^d,by exact_mod_cast hi,fun _ => Q,fun _ => ⟨mq,le_rfl⟩,by simp⟩
  obtain ⟨le,q,hq,e⟩ := Nat.find_spec seed
  refine ⟨q,hq,?_⟩
  have eq : Fintype.card (Word q) = Nat.find seed := by simpa [Word,Fintype.card_pi] using e
  rw [eq]
  refine ⟨le,?_⟩
  have pos : 0 < σ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hσ) (by positivity)
  by_cases h : ∀ k, q k = m
  · simp only [h,prod_const,card_univ,Fintype.card_fin] at e
    rw [← e,Nat.cast_pow]
    exact lo.trans (le_mul_of_one_le_right (le_trans (by positivity) lo) (by linarith))
  obtain ⟨k,hk⟩ := not_forall.mp h
  let v := ∏ i ∈ univ.erase k, q i
  have hv : 0 < v := prod_pos fun i _ => hm.trans_le (hq i).1
  have split : q k * v = Nat.find seed := (mul_prod_erase _ _ (mem_univ k)).trans e
  have gt : m < q k := (hq k).1.lt_of_ne (Ne.symm hk)
  let r := Function.update q k (q k - 1)
  have bounds : ∀ i, m ≤ r i ∧ r i ≤ Q := by
    intro i
    by_cases he : i = k
    · have := (hq k).2
      simp only [r,he,update_self]
      omega
    simpa [r,he] using hq i
  have size : ∏ i, r i = (q k - 1)*v := by
    rw [← mul_prod_erase _ _ (mem_univ k)]
    simp only [r,update_self]
    exact congrArg ((q k - 1) * ·) (prod_congr rfl fun i h => update_of_ne (mem_erase.mp h).1 _ _)
  have less : (q k - 1)*v < Nat.find seed := by
    rw [← split]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hv
  have below : (((q k - 1)*v : ℕ) : ℝ) < P :=
    lt_of_not_ge fun a => Nat.find_min seed less ⟨a,r,bounds,size⟩
  have hs := hσ.trans (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ ↑(q k - 1) by
    exact_mod_cast (by omega : m ≤ q k - 1)) pos.le)
  rw [← split,Nat.cast_mul]
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at below
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hs
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg v)] :
    _ ≤ ((q k:ℝ)-1)*v*(1+σ)) (mul_le_mul_of_nonneg_right below.le (by positivity))

end
end PathPair

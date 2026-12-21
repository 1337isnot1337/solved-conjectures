import Conjectures.RohrbachCounts

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def copies (w : ℕ → ℝ) (t i : ℕ) := ⌈(t:ℝ) * w i⌉₊ + 1

def mark (w : ℕ → ℝ) (t : ℕ) (x : Labels n (copies w t)) : ℕ := x.1.val

theorem abundant (w : ℕ → ℝ) (hi : i < n) :
    (t:ℝ) * w i + 1 ≤ amount (mark (n:=n) w t) i := by
  let f := mark (n:=n) w t
  have hm : copies w t i ≤ amount f i := by
    rw [amount,num_card]
    let g : Fin (copies w t i) → {x // f x = i} :=
      fun j => ⟨⟨⟨i,hi⟩,j⟩,rfl⟩
    have hg : Function.Injective g := by
      intro a b he
      have ht := congrArg (fun x : {x // f x = i} => x.val.2.val) he
      exact Fin.ext ht
    let _ : DecidablePred (fun x => f x = i) := fun _ => Classical.propDecidable _
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  apply le_trans _ (Nat.cast_le.mpr hm)
  rw [copies,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.le_ceil _) _

theorem Weights.budget (p : Weights n w) (h : (2:ℝ)*n ≤ t*((k:ℝ) - total n w)) :
    Fintype.card (Labels n (copies w t)) ≤ k*t := by
  unfold Labels
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  have hl : (↑(∑ i ∈ range n, copies w t i) : ℝ) ≤ ∑ i ∈ range n, ((t:ℝ)*w i + 2) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    have hm := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg t) (p.pos i))
    rw [copies,Nat.cast_add,Nat.cast_one]
    linarith
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hl
  unfold total at h
  have hp : (↑(∑ i ∈ range n, copies w t i) : ℝ) ≤ (k:ℝ)*t := by linarith
  exact_mod_cast hp

theorem room (hw : total n w < k) (Q : ℕ) :
    ∃ x : ℕ, 0 < x ∧ n*(4*k) ≤ (Q+1)*x ∧
      (2:ℝ)*n ≤ (↑((Q+1)*x:ℕ):ℝ)*((k:ℝ) - total n w) := by
  have hd : 0 < (k:ℝ) - total n w := sub_pos.mpr hw
  obtain ⟨m,hm⟩ := exists_nat_gt (2*n / ((k:ℝ)-total n w))
  let x := m+n*(4*k)+1
  have hx : 0 < x := by unfold x;omega
  have hu : x ≤ (Q+1)*x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ht : m ≤ (Q+1)*x := (show m ≤ x by unfold x;omega).trans hu
  exact ⟨x,hx,(show n*(4*k) ≤ x by unfold x;omega).trans hu,
    (div_le_iff₀ hd).mp (hm.le.trans (Nat.cast_le.mpr ht))⟩

end
end Rohrbach

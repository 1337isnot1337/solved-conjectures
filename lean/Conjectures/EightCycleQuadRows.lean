import Conjectures.EightCycleQuadGrid

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {h k : ℕ}

/-- With fewer than k far vertices, one of them is enough to
restrict all the possible neighbours to a set of size at most h. -/
def badRows (R : A → B → Prop) (h k : ℕ) (c : Bool) (w : A × B → Bool) : Prop :=
  ∃ x ∈ univ, ∃ z ∈ univ.erase x, ∃ s ∈ range (k+1), ∃ U ∈ powersetCard s univ,
    ∃ T ∈ (candidates R x z).powerset, hits R (4*h+4*k^2) c U T w

theorem prob_rows (u : GraphBounds R h) (c : Bool) (hk : 4 ≤ k)
    (hs : Fintype.card A + Fintype.card B ≤ 2^(k/8)) :
    prob (badRows R h k c) ≤ 1/16 := by
  have ha : (univ : Finset A).card ≤ 2^(k/8) := by rw [card_univ]; omega
  have hl : (range (k+1)).card ≤ 2^k := by rw [card_range]; exact Nat.lt_two_pow_self
  unfold badRows
  refine le_trans ?_ (rows_cost h k hk)
  refine union_le ha (by positivity) ?_
  intro x _
  refine union_le ((card_erase_le (a:=x)).trans ha) (by positivity) ?_
  intro z hz
  refine union_le hl (by positivity) ?_
  intro s hs'
  have sk := Nat.le_of_lt_succ (mem_range.mp hs')
  refine union_le (patterns sk (by simpa using ha) (by exact Nat.pow_pos (by decide))) (by positivity) ?_
  intro U _
  have ht : (candidates R x z).powerset.card ≤ 2^h := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (candidates_card u (mem_erase.mp hz).1.symm)
  refine union_le ht (by positivity) ?_
  intro T _
  exact prob_hits _ _ _ _ _

end
end EightCycle.Quad

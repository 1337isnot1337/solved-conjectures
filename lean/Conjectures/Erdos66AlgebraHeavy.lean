module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraHeavy.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTileBounds
public import Conjectures.Erdos66RemoteCyclic

/-!
Section 4.2. Compare the mass of repeated table entries with the set of
ordered pairs having another pair at exactly the same ordinary sum.
-/

@[expose] public section

namespace Erdos66.Digit.Tile

open Finset Remote

variable {Q n : ℕ}

def duplicate (T : Tile Q) (n : ℕ) : Finset (ℕ × ℕ) :=
  (cyclicPairs Q T.D T.D n).filter fun x ↦
    ∃ y ∈ cyclicPairs Q T.D T.D n, y ≠ x ∧ y.1 + y.2 = x.1 + x.2 ∧
      T.τ y.1 = T.τ x.1 ∧ T.τ y.2 = T.τ x.2

private def signature (T : Tile Q) (x : ℕ × ℕ) : Bool × Fin Q × Fin Q :=
  (decide (Q ≤ x.1 + x.2), T.τ x.1, T.τ x.2)

private theorem signature_eq {T : Tile Q} (hn : n < Q) {e : Bool} {u v : Fin Q}
    {x : ℕ × ℕ} (hx : x ∈ (T.table T).pairs n false e)
    (hl : (T.τ x.1, T.τ x.2) = (u, v)) :
    x ∈ cyclicPairs Q T.D T.D n ∧ signature T x = (e, u, v) ∧
      x.1 + x.2 = n + Q * e.toNat := by
  obtain ⟨hD, hs⟩ := Block.mem_pairs.mp hx
  change x.1 + x.2 + 0 = n + Q * e.toNat at hs
  rw [add_zero] at hs
  refine ⟨mem_cyclicPairs.mpr ⟨hD, ?_⟩, Prod.ext ?_ hl, hs⟩
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  · change decide (Q ≤ x.1 + x.2) = e
    rw [hs]
    cases e <;> simp [not_le.mpr hn]

private theorem repeat_le (T : Tile Q) (hn : n < Q) (e : Bool) (u v : Fin Q) :
    repeated ((T.table T).entry n false e u v) ≤
      ((T.duplicate n).filter fun x ↦ signature T x = (e, u, v)).card := by
  let S := ((T.table T).fiber u v).pairs n false e
  have hmem (x : ℕ × ℕ) (hx : x ∈ S) :
      x ∈ (T.table T).pairs n false e ∧ (T.τ x.1, T.τ x.2) = (u,v) := by
    obtain ⟨⟨ha,hb⟩,hs⟩ := Block.mem_pairs.mp hx
    obtain ⟨hx₁,he₁⟩ := ((T.table T).mem_fiber_left u v x.1).mp ha
    obtain ⟨hx₂,he₂⟩ := ((T.table T).mem_fiber_right u v x.2).mp hb
    exact ⟨Block.mem_pairs.mpr ⟨⟨hx₁,hx₂⟩,hs⟩, Prod.ext he₁ he₂⟩
  change repeated S.card ≤ _
  unfold repeated
  split
  · exact Nat.zero_le _
  · rename_i h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge h)
    apply card_le_card
    intro x hx
    obtain ⟨hx', hxL⟩ := hmem x hx
    obtain ⟨hcx, hsx, hex⟩ := signature_eq (T := T) hn hx' hxL
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_cases hax : a = x
      · exact ⟨b, hb, by rw [← hax]; exact Ne.symm hab⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨hy', hyL⟩ := hmem y hy
    obtain ⟨hcy, _, hey⟩ := signature_eq (T := T) hn hy' hyL
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcx, y, hcy, hyx, hey.trans hex.symm,
      Prod.mk.inj (hyL.trans hxL.symm)⟩, hsx⟩

theorem heavy_le_duplicate (T : Tile Q) {n : ℕ} (hn : n < Q) :
    (T.table T).heavy n false ≤ (T.duplicate n).card := by
  have hs : Set.MapsTo (signature T) (T.duplicate n) (univ : Finset (Bool × Fin Q × Fin Q)) :=
    fun _ _ ↦ mem_univ _
  rw [card_eq_sum_card_fiberwise hs, Fintype.sum_prod_type]
  unfold Labeled.heavy Labeled.heavyRow
  apply sum_le_sum
  intro e _
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ repeat_le T hn e u v

end Erdos66.Digit.Tile

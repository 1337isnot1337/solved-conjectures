import Conjectures.Asides.Xkcd2529Witness
import Conjectures.Asides.Xkcd2529Selected

/-! # Bounds for exceptional blocks -/

namespace MarbleWalk
open Finset Slots
open scoped Classical
noncomputable section

theorem diameter_shift (x : Point) (w : Path) : diameter (shift x w) = diameter w := by
  have le (v : Path) (z : Point) : diameter (shift z v) ≤ diameter v := by
    refine Finset.sup_le fun p hp => Finset.sup_le fun q hq => ?_
    obtain ⟨p,hp₁,rfl⟩ := shift_mem.mp (List.mem_toFinset.mp hp)
    obtain ⟨q,hq₁,rfl⟩ := shift_mem.mp (List.mem_toFinset.mp hq)
    have e : dist (z+p) (z+q) = dist p q := by simp [dist]
    exact e.trans_le (le_diameter hp₁ hq₁)
  exact le_antisymm (le w x) (by simpa using le (shift x w) (-x))

theorem Slots.scan_shift (w : Path) (f : Bool) (p q : ℕ) (x : Point) :
    scan (shift x w) f p q = scan w f p q :=
  sum_congr rfl fun _ _ => congrArg bit (propext (occurs_shift _ _ _ _))

theorem Slots.scan_local (w : Path) (f : Bool) (p q : ℕ) :
    scan (piece w p (q+1)) f 0 q ≤ scan w f p q := by
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  by_cases e : occurs (piece w p (q+1)) f (0+i)
  · obtain ⟨x,hx⟩ := e
    rw [zero_add] at hx
    have len := congrArg List.length hx
    simp only [slot_length,piece,List.length_take,List.length_drop] at len
    rw [piece_piece _ (by omega)] at hx
    exact (bit_le _).trans_eq (bit_true (show occurs w f (p+i) from ⟨x,hx⟩)).symm
  · rw [bit_false e]
    exact bit_nonneg _

namespace Blocks

variable {N k h p : ℕ} {D α u z : ℝ}

theorem bad_local : LocalEvent (fun w => ¬Good N h D α p w) := by
  intro w x
  simp only [Good,tight,scan_shift,piece_shift,diameter_shift,imp_self]

theorem good_piece (hs : Scale N h D) (w : Path) (p : ℕ) :
    Good N h D α 0 (piece w p (N+1)) ↔ Good N h D α p w := by
  have lg := hs.large
  have sm := hs.small
  have e (f : Bool) (j : ℕ) (hj : j+margin N+18 ≤ N+1) :
      scan (piece w p (N+1)) f j (margin N) = scan w f (p+j) (margin N) := by
    refine sum_congr rfl fun i hi => congrArg bit (propext (occurs_same ?_))
    have := mem_range.mp hi
    have sz : size f ≤ 18 := by cases f <;> decide
    rw [piece_piece _ (by omega),add_assoc p]
  have hc : center N p - 2*h = p + (center N 0 - 2*h) := by
    unfold center
    unfold margin at *
    omega
  unfold Good tight
  rw [e false 0 (by unfold margin at *; omega),e true (0+far N)
    (by unfold far; unfold margin at *; omega),zero_add (far N),Nat.add_zero p,hc,
    piece_piece _ (by unfold center; unfold margin at *; omega)]

theorem many_bad (hs : Scale N h D) (hk : 0 < k) (ex : Excess N u)
    (hp : chance N (fun w => ¬Good N h D α 0 w) ≤ Real.exp z)
    {S : Finset ℕ} (hS : S ⊆ range (k-1)) :
    chance (N*k) (fun w => S ⊆ badSet N k h D α w) ≤
      Real.exp (((k:ℝ)+1)*u + S.card*z) := by
  have size : N*k = (N-N/2) + N*(k-1) + N/2 := by
    have e : N*(k-1) + N = N*k := by rw [← Nat.mul_succ,show (k-1).succ = k by omega]
    omega
  apply selected_chance hk size (by omega) (by omega) bad_local ex hp hS
  intro w hw j hj
  have e := (mem_filter.mp (hw hj)).2
  have len : N*j + (N+1) ≤ N*(k-1) + 1 := by
    have := Nat.mul_le_mul_left N (mem_range.mp (hS hj))
    rw [Nat.mul_succ] at this
    omega
  rw [piece_piece _ len,good_piece hs]
  exact e

private theorem few_slots (ex : Excess N u) (hp : p+margin N ≤ N) {f : Bool}
    (hf : chance (margin N) (fun w => scan w f 0 (margin N) < α*margin N) ≤ Real.exp z) :
    chance N (fun w => scan w f p (margin N) < α*margin N) ≤ Real.exp (3*u+z) := by
  apply window_chance ex hp _ _ hf
  · intro v x
    simp only [scan_shift, imp_self]
  · intro w hw
    exact (scan_local w f p _).trans_lt hw

theorem one_bad (hs : Scale N h D) (ex : Excess N u)
    (hp : ∀ f, chance (margin N) (fun w => scan w f 0 (margin N) < α*margin N) ≤ Real.exp z)
    (hd : chance (4*h) (fun w => h < D * diameter w) ≤ Real.exp z) :
    chance N (fun w => ¬Good N h D α 0 w) ≤ 3 * Real.exp (3*u+z) := by
  have lg := hs.large
  have sm := hs.small
  have h₁ := few_slots ex (p := 0) (by unfold margin; omega) (hp false)
  have h₂ := few_slots ex (p := 0+far N) (by unfold far; unfold margin at *; omega) (hp true)
  have h₃ : chance N (fun w => ¬tight D h w (center N 0)) ≤ Real.exp (3*u+z) := by
    refine window_chance ex (s := center N 0-2*h)
      (by unfold center; unfold margin at *; omega) ?_ ?_ hd
    · intro v x
      simp only [diameter_shift, imp_self]
    · exact fun _ hw => lt_of_not_ge hw
  unfold Good
  simp only [not_and_or,not_le]
  apply (chance_union _ _ _).trans
  apply (add_le_add h₁ ((chance_union _ _ _).trans (add_le_add h₂ h₃))).trans
  exact le_of_eq (by ring)

end Blocks
end
end MarbleWalk

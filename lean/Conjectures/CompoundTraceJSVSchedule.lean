import Conjectures.CompoundTraceJSVRegular

/-!
# A column-by-column path from unit to target weights

In each round a single column can increase, by a factor at most two.
This bounds the change of every matching weight, even for a matching
with one deleted edge.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset

variable {n : ℕ}

def rounds (n h : ℕ) := n*h

def level (h t : ℕ) (j : Fin n) := min h (t-j.val*h)

def atTime (M : Input n) (h t : ℕ) (i j : Fin n) :=
  min (M i j) (2^level h t j)

theorem initial {M : Input n} (hm : ∀ i j, 1 ≤ M i j) (h : ℕ) :
    atTime M h 0 = fun _ _ => 1 := by
  funext i j
  simp [atTime,level,hm]

theorem terminal {M : Input n} {h : ℕ} (hm : ∀ i j, M i j ≤ 2^h) :
    atTime M h (rounds n h) = M := by
  funext i j
  have last := Nat.mul_le_mul_right h j.isLt
  rw [Nat.succ_mul] at last
  have hl : level h (rounds n h) j = h := by unfold level rounds; omega
  rw [atTime,hl,min_eq_left (hm i j)]

theorem atTime_pos {M : Input n} (hm : ∀ i j, 1 ≤ M i j) (h t : ℕ) (i j : Fin n) :
    1 ≤ atTime M h t i j := le_min (hm _ _) (by exact Nat.one_le_two_pow)

theorem atTime_le (M : Input n) (h t : ℕ) (i j : Fin n) :
    atTime M h t i j ≤ 2^h :=
  (min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) (min_le_left _ _))

theorem increment (M : Input n) (h t : ℕ) (i j : Fin n) :
    atTime M h t i j ≤ atTime M h (t+1) i j ∧
      atTime M h (t+1) i j ≤ 2 * atTime M h t i j := by
  have lo : level h t j ≤ level h (t+1) j := by unfold level; omega
  have hi : level h (t+1) j ≤ level h t j + 1 := by unfold level; omega
  have hi' := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  rw [pow_succ] at hi'
  unfold atTime
  exact ⟨min_le_min le_rfl (Nat.pow_le_pow_right (by decide) lo),by omega⟩

theorem fixed (M : Input n) {h t : ℕ} (hh : 0 < h) (i j : Fin n) (hj : j.val ≠ t/h) :
    atTime M h (t+1) i j = atTime M h t i j := by
  have eq : level h (t+1) j = level h t j := by
    unfold level
    rcases lt_or_gt_of_ne hj with a|a
    · have ht := (Nat.le_div_iff_mul_le hh).mp (show j.val+1 ≤ t/h from a)
      rw [Nat.succ_mul] at ht
      omega
    have ht := (Nat.div_lt_iff_lt_mul hh).mp a
    omega
  rw [atTime,eq,atTime]

theorem matching_step (M : Input n) {h t : ℕ} (ht : t < rounds n h)
    (σ : Fin n → Fin n) (s : Finset (Fin n)) :
    let weight := fun r => ∏ j ∈ s, atTime M h r (σ j) j
    weight t ≤ weight (t+1) ∧ weight (t+1) ≤ 2 * weight t := by
  have hh : 0 < h := by
    by_contra! he
    simp [rounds,Nat.eq_zero_of_le_zero he] at ht
  let a : Fin n := ⟨t/h,(Nat.div_lt_iff_lt_mul hh).mpr ht⟩
  dsimp only
  refine ⟨prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => (increment M h t _ j).1),?_⟩
  by_cases ha : a ∈ s
  · have e : ∏ j ∈ s.erase a, atTime M h (t+1) (σ j) j =
        ∏ j ∈ s.erase a, atTime M h t (σ j) j :=
      prod_congr rfl fun j hj => fixed M hh _ j fun h =>
        (mem_erase.mp hj).1 (Fin.ext h)
    rw [← mul_prod_erase s (fun j => atTime M h (t+1) (σ j) j) ha,
      ← mul_prod_erase s (fun j => atTime M h t (σ j) j) ha,e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (increment _ _ _ _ _).2
  have e : ∏ j ∈ s, atTime M h (t+1) (σ j) j = ∏ j ∈ s, atTime M h t (σ j) j :=
    prod_congr rfl fun j hj => fixed M hh _ j fun h =>
      ha (Fin.ext (show j.val = a.val from h) ▸ hj)
  rw [e]
  omega

end CompoundTrace.RandomTape.JSV

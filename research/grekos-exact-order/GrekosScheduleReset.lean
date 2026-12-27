import GrekosFourResets
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card

/-!
# Simultaneous nonfree resets for all orders

A block has B resets and one special digit. At a reset the position
within the block is reduced modulo each row length. As in the period
thirteen construction in GrekosFourResets, we can bound gaps even
across special digits. In the general case every m consecutive reset
positions suffice for a candidate with fewer than m terms.
-/

namespace GrekosSchedule
open Finset

/-- A pair records the row length and the occupied slot, numbered from
zero. Repeated pairs impose the same condition. Singletons impose none. -/
def Reset (B : ℕ) (occ : Finset (ℕ × ℕ)) (j : ℕ) : Prop :=
  j % (B+1) < B ∧ ∀ p ∈ occ, j % (B+1) % p.1 ≠ p.2

variable {B m : ℕ} {occ : Finset (ℕ × ℕ)}

/-- Any desired pair of slots occurs in every full middle block. -/
theorem middle_pair {u v : ℕ} (hu : u < m) (hv : v < m+1) (block : ℕ) :
    let B := m*(m+1)
    ∃ j, block*(B+1) ≤ j ∧ j < block*(B+1)+B ∧
      j % (B+1) % m = u ∧ j % (B+1) % (m+1) = v := by
  let B := m*(m+1)
  have co : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (by simp)
  let r := Nat.chineseRemainder co u v
  have lt : r.val < B := Nat.chineseRemainder_lt_mul co u v (by omega) (by omega)
  refine ⟨block*(B+1)+r.val, Nat.le_add_right .., Nat.add_lt_add_left lt _, ?_⟩
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt lt)]
  exact ⟨Eq.trans r.property.1 (Nat.mod_eq_of_lt hu),
    Eq.trans r.property.2 (Nat.mod_eq_of_lt hv)⟩

/-- A prescribed slot occurs in every full upper block. -/
theorem upper_slot {u : ℕ} (hu : u < m) (block : ℕ) :
    ∃ j, block*(m+1) ≤ j ∧ j < block*(m+1)+m ∧ j % (m+1) % m = u := by
  refine ⟨block*(m+1)+u, Nat.le_add_right .., Nat.add_lt_add_left hu _, ?_⟩
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hu), Nat.mod_eq_of_lt hu]

/-- A term blocks at most one of the m consecutive offsets. -/
private theorem free_offset (few : occ.card < m) (sizes : ∀ p ∈ occ, m ≤ p.1) (d : ℕ) :
    ∃ t < m, ∀ p ∈ occ, (d+t) % p.1 ≠ p.2 := by
  by_contra! blocked
  have choose_block (i : Fin m) : ∃ p : occ, (d+i.val) % p.val.1 = p.val.2 := by
    obtain ⟨p, hp, hit⟩ := blocked i.val i.isLt
    exact ⟨⟨p, hp⟩, hit⟩
  choose f hit using choose_block
  have inj : Function.Injective f := by
    intro i j eq
    have left := hit i
    rw [eq] at left
    have same : d+i.val ≡ d+j.val [MOD (f j).val.1] := left.trans (hit j).symm
    have long := sizes _ (f j).property
    exact Fin.ext ((Nat.ModEq.add_left_cancel (.refl d) same).eq_of_lt_of_lt
      (i.isLt.trans_le long) (j.isLt.trans_le long))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_coe] at le
  exact few.not_ge le

/-- Even if the interval meets a special digit, the reset cycle restarts
in phase since every row length divides B. -/
theorem reset_often (wide : m ≤ B) (few : occ.card < m)
    (sizes : ∀ p ∈ occ, m ≤ p.1 ∧ p.1 ∣ B) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+(m+1) ∧ Reset B occ j := by
  let d := i % (B+1)
  have bound : d < B+1 := Nat.mod_lt _ (Nat.succ_pos _)
  obtain ⟨t, ht, free⟩ := free_offset few (fun p hp => (sizes p hp).1) d
  by_cases same : d+t < B
  · have at_reset : (i+t) % (B+1) = d+t := by
      rw [← Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt same)
    refine ⟨i+t, by omega, by omega, ?_⟩
    rw [Reset, at_reset]
    exact ⟨same, free⟩
  have small : d+t-B < B := by omega
  have next : (i+(t+1)) % (B+1) = d+t-B := by
    rw [← Nat.mod_add_mod]
    change (d+(t+1)) % (B+1) = _
    rw [Nat.mod_eq_sub_mod (by omega), show d+(t+1)-(B+1) = d+t-B by omega,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt small)]
  refine ⟨i+(t+1), by omega, by omega, ?_⟩
  rw [Reset, next]
  refine ⟨small, fun p hp => ?_⟩
  have wrap := (Nat.modEq_zero_iff_dvd.mpr (sizes p hp).2).add_left (d+t-B)
  rw [Nat.sub_add_cancel (by omega), add_zero] at wrap
  exact fun eq => free p hp (Eq.trans wrap eq)

theorem middle_often (few : occ.card < m)
    (sizes : ∀ p ∈ occ, p.1 = m ∨ p.1 = m+1) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+(m+1) ∧ Reset (m*(m+1)) occ j := by
  refine reset_often (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) few ?_ i
  intro p hp
  rcases sizes p hp with h | h
  · rw [h]
    exact ⟨le_rfl, dvd_mul_right ..⟩
  · rw [h]
    exact ⟨Nat.le_succ _, dvd_mul_left ..⟩

theorem upper_often (few : occ.card < m) (sizes : ∀ p ∈ occ, p.1 = m) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+(m+1) ∧ Reset m occ j := by
  refine reset_often le_rfl few ?_ i
  intro p hp
  rw [sizes p hp]
  exact ⟨le_rfl, dvd_refl _⟩

/-- The same bound covers initial, interior and final intervals, even
for a truncation shorter than one block. -/
theorem interval_bound {L i k : ℕ}
    (often : ∀ a, ∃ j, a ≤ j ∧ j < a+(m+1) ∧ Reset B occ j)
    (segment : GrekosFour.ResetInterval (Reset B occ) L i k) : k ≤ i+m := by
  obtain ⟨j, lo, hi, reset⟩ := often i
  exact le_of_not_gt fun lt => segment.inside j lo (by omega) reset

end GrekosSchedule

import PebblingCut
import PebblingMoves

/-! Match primary and relay slots. Read off the unused pairs, the outstanding
demand and a move count matrix for the one-pair deliveries. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V}
variable [Fintype V] {p d o : V → ℕ} {h : ℕ}

def moves (T : Slot V → Slot V → ℕ) (x y : V) :=
  (T (mainSlot x) (mainSlot y) + T (mainSlot x) (relay y)) +
  (T (relay x) (mainSlot y) + T (relay x) (relay y))

theorem match_plan (T : Slot V → Slot V → ℕ)
    (rows : ∀ i, ∑ j, T i j = cap p o (mass d - h) i)
    (cols : ∀ j, ∑ i, T i j = cap d o (mass p - h) j)
    (use : ∀ i j, ¬ link G i j → T i j = 0) :
    ∃ u r : V → ℕ, u ≤ p ∧ r ≤ d ∧ mass u = mass p - h ∧ mass r = mass d - h ∧
      Plan G (twice (p - u) + o) (d - r) (moves T) := by
  let u : V → ℕ := fun x => T (mainSlot x) bin
  let r : V → ℕ := fun x => T bin (mainSlot x)
  have up : u ≤ p := by
    intro x
    have b := single_le_sum (f := T (mainSlot x)) (fun _ _ => Nat.zero_le _) (mem_univ bin)
    rw [rows] at b
    exact b
  have rd : r ≤ d := by
    intro x
    have b := single_le_sum (f := fun i => T i (mainSlot x)) (fun _ _ => Nat.zero_le _)
      (mem_univ bin)
    rw [cols] at b
    exact b
  have left (x : V) : T (relay x) bin = 0 := use _ _ id
  have right (x : V) : T bin (relay x) = 0 := use _ _ id
  have empty : T bin bin = 0 := use _ _ id
  refine ⟨u, r, up, rd, ?_, ?_, ?_, ?_⟩
  · have a := cols bin
    rw [slots_sum] at a
    simp only [left, empty, sum_const_zero, add_zero] at a
    exact a
  · have a := rows bin
    rw [slots_sum] at a
    simp only [right, empty, sum_const_zero, add_zero] at a
    exact a
  · intro x y pos
    by_contra ne
    have a : T (mainSlot x) (mainSlot y) = 0 := use _ _ ne
    have b : T (mainSlot x) (relay y) = 0 := use _ _ ne
    have c : T (relay x) (mainSlot y) = 0 := use _ _ ne
    have e : T (relay x) (relay y) = 0 := use _ _ ne
    simp [moves, a, b, c, e] at pos
  intro v
  have out : outCount (moves T) v + u v = p v + o v := by
    have a := rows (mainSlot v)
    have b := rows (relay v)
    rw [slots_sum] at a b
    change _ = p v at a
    change _ = o v at b
    rw [left] at b
    simp only [outCount, moves, u, sum_add_distrib]
    omega
  have inc : inCount (moves T) v + r v = d v + o v := by
    have a := cols (mainSlot v)
    have b := cols (relay v)
    rw [slots_sum] at a b
    change _ = d v at a
    change _ = o v at b
    rw [right] at b
    simp only [inCount, moves, r, sum_add_distrib]
    omega
  have a : u v ≤ p v := up v
  have b : r v ≤ d v := rd v
  simp only [Pi.add_apply, Pi.sub_apply, twice_apply]
  omega

theorem route (c : Common G) (hp : h ≤ mass p) (hd : h ≤ mass d)
    (rest : 2 * (mass d - h) ≤ mass p - h)
    (odd : ∀ x, o x + (if 0 < d x then 1 else 0) ≤ 1) (en : Enough G d o h) :
    Solves G (twice p + o) d := by
  have eq : mass (cap p o (mass d - h)) = mass (cap d o (mass p - h)) := by
    rw [cap_mass, cap_mass]
    omega
  obtain ⟨T, rows, cols, use⟩ := transport _ _ (link G) eq
    (fun _ _ b => hall_cut hp hd b odd en)
  obtain ⟨u, r, up, rd, um, rm, plan⟩ := match_plan T rows cols use
  have s := plan.solves.add (bulk (C := u) (D := r) c (by omega))
  have e : twice (p - u) + o + twice u = twice p + o := by
    ext v
    have a : u v ≤ p v := up v
    simp only [Pi.add_apply, Pi.sub_apply, twice_apply]
    omega
  have z : d - r + r = d := by ext v; exact Nat.sub_add_cancel (rd v)
  rwa [e, z] at s

end
end StrongTarget

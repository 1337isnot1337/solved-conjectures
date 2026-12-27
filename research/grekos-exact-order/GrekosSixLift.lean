import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Basic

/-!
# Filling coefficient intervals

A full integer interval fills the gaps in an arbitrary finite sum of sets
when its width plus one is at least the largest gap. For the order-six lift
we apply this to sets containing grids from their two endpoints and to
complementary quadruples.
-/

namespace GrekosExact
open Finset
open scoped Pointwise

/-- The endpoints are attained and consecutive available values differ by at most H. -/
structure LiftRange (A : Set ℕ) (l u H : ℕ) : Prop where
  bounds : A ⊆ Set.Icc l u
  left : l ∈ A
  right : u ∈ A
  step : ∀ x ∈ A, x < u → ∃ y ∈ A, x < y ∧ y ≤ x + H

variable {A : Set ℕ} {l u H a b : ℕ}

/-- Choose the last translate whose left endpoint is at most the target.
If it ends too early, the next translate also starts before or at the target. -/
theorem LiftRange.add_interval (r : LiftRange A l u H) (wide : a + H ≤ b + 1) :
    Set.Icc a b + A = Set.Icc (a + l) (b + u) := by
  classical
  ext n
  rw [Set.mem_add]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, y, hy, rfl⟩
    obtain ⟨hy₁, hy₂⟩ := r.bounds hy
    exact ⟨Nat.add_le_add hx hy₁, Nat.add_le_add hx' hy₂⟩
  rintro ⟨hn, hn'⟩
  let s := (range (n + 1)).filter fun y => y ∈ A ∧ a + y ≤ n
  have mem (y : ℕ) (hy : y ∈ A) (le : a + y ≤ n) : y ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hy, le⟩
  have ne : s.Nonempty := ⟨l, mem l r.left hn⟩
  let y := s.max' ne
  have my : y ∈ s := max'_mem _ _
  obtain ⟨_, hy, le⟩ := mem_filter.mp my
  have stop : n ≤ b + y := by
    by_contra late
    obtain ⟨z, hz, gt, near⟩ := r.step y hy (by omega)
    exact gt.not_ge (s.le_max' z (mem z hz (by omega)))
  exact ⟨n - y, ⟨by omega, by omega⟩, y, hy, by omega⟩

variable {ι : Type*} {s : Finset ι} {S : ι → Set ℕ} {lo hi : ι → ℕ} {j : ι}

/-- The available interval can only widen as more summands are added. -/
theorem add_lift_ranges (ranges : ∀ i ∈ s, LiftRange (S i) (lo i) (hi i) H)
    (wide : a + H ≤ b + 1) :
    Set.Icc a b + (∑ i ∈ s, S i) =
      Set.Icc (a + ∑ i ∈ s, lo i) (b + ∑ i ∈ s, hi i) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => simp
  | @insert i t h ih =>
    have r := ranges i (mem_insert_self i t)
    have order := (r.bounds r.left).2
    rw [sum_insert h, sum_insert h, sum_insert h, ← add_assoc, r.add_interval wide,
      ← add_assoc, ← add_assoc]
    exact ih (fun k hk => ranges k (mem_insert_of_mem hk)) (by omega)

/-- One full slot fills every integer between the sums of the endpoints.
Pointwise summation allows repeated sets at different indices. -/
theorem sum_lift_ranges (hj : j ∈ s) (full : S j = Set.Icc (lo j) (hi j))
    (wide : lo j + H ≤ hi j + 1)
    (ranges : ∀ i ∈ s, i ≠ j → LiftRange (S i) (lo i) (hi i) H) :
    (∑ i ∈ s, S i) = Set.Icc (∑ i ∈ s, lo i) (∑ i ∈ s, hi i) := by
  classical
  rw [← s.add_sum_erase S hj, full, ← s.add_sum_erase lo hj, ← s.add_sum_erase hi hj]
  exact add_lift_ranges (fun i h => ranges i (mem_erase.mp h).2 (mem_erase.mp h).1) wide

/-- Both arithmetic progressions from the endpoints, truncated to the interval. -/
def endpointGrid (l u H : ℕ) : Set ℕ :=
  {x | x ∈ Set.Icc l u ∧ ∃ k : ℕ, x = l + k * H ∨ x + k * H = u}

/-- Extra coefficients inside the interval are allowed. For any available x
the next grid value from the left or the right endpoint is close enough. -/
theorem LiftRange.of_grid (positive : 0 < H) (order : l ≤ u)
    (grid : endpointGrid l u H ⊆ A) (bounds : A ⊆ Set.Icc l u) : LiftRange A l u H := by
  have last : u ∈ A := grid ⟨⟨order, le_rfl⟩, 0, Or.inr (by simp)⟩
  refine ⟨bounds, grid ⟨⟨le_rfl, order⟩, 0, Or.inl (by simp)⟩, last, ?_⟩
  intro x hx xu
  have lx := (bounds hx).1
  let k := (x - l) / H + 1
  have near : x < l + k * H ∧ l + k * H ≤ x + H := by
    have eq := Nat.div_add_mod (x - l) H
    have rem := Nat.mod_lt (x - l) positive
    dsimp [k]
    rw [Nat.succ_mul, Nat.mul_comm ((x - l) / H)]
    omega
  by_cases fit : l + k * H ≤ u
  · exact ⟨_, grid ⟨⟨by omega, fit⟩, k, Or.inl rfl⟩, near⟩
  exact ⟨u, last, xu, by omega⟩

/-- A full slot together with grids in all other slots supplies every height. -/
theorem sum_grid_lifts (positive : 0 < H) (hj : j ∈ s) (full : S j = Set.Icc (lo j) (hi j))
    (wide : lo j + H ≤ hi j + 1)
    (slots : ∀ i ∈ s, i ≠ j → lo i ≤ hi i ∧ endpointGrid (lo i) (hi i) H ⊆ S i ∧
      S i ⊆ Set.Icc (lo i) (hi i)) :
    (∑ i ∈ s, S i) = Set.Icc (∑ i ∈ s, lo i) (∑ i ∈ s, hi i) := by
  refine sum_lift_ranges hj full wide ?_
  intro i h ne
  obtain ⟨order, grid, bounds⟩ := slots i h ne
  exact LiftRange.of_grid positive order grid bounds

/-- A complementary quadruple has two full slots. Already one full slot
suffices if all four ranges lie in [0,L] and attain their endpoints. -/
theorem lift_quadruple {S : Fin 4 → Set ℕ} {lo hi : Fin 4 → ℕ} {j : Fin 4} {L n : ℕ}
    (bounds : ∀ i, S i ⊆ Set.Icc (lo i) (hi i)) (ends : ∀ i, lo i ∈ S i ∧ hi i ∈ S i)
    (cap : ∀ i, hi i ≤ L) (full : S j = Set.Icc 0 L)
    (target : n ∈ Set.Icc (∑ i, lo i) (∑ i, hi i)) :
    ∃ f : Fin 4 → ℕ, (∀ i, f i ∈ S i) ∧ ∑ i, f i = n := by
  have zero : 0 ∈ S j := by rw [full]; exact ⟨le_rfl, Nat.zero_le _⟩
  have top : L ∈ S j := by rw [full]; exact ⟨Nat.zero_le _, le_rfl⟩
  have low : lo j = 0 := Nat.eq_zero_of_le_zero (bounds j zero).1
  have high : hi j = L := le_antisymm (cap j) (bounds j top).2
  have exactSlot : S j = Set.Icc (lo j) (hi j) := by rw [low, high, full]
  have mem : n ∈ ∑ i, S i := by
    rw [sum_lift_ranges (mem_univ j) exactSlot (H := L) (by omega)]
    · exact target
    intro i _ _
    refine ⟨bounds i, (ends i).1, (ends i).2, ?_⟩
    intro x _ lt
    exact ⟨hi i, (ends i).2, lt, (cap i).trans (Nat.le_add_left L x)⟩
  simpa only [exists_prop] using (Set.mem_fintype_sum S n).mp mem

end GrekosExact

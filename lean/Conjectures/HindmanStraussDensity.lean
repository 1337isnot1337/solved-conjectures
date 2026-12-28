import Conjectures.EssentialCrMatrixPreimages.Necessity
import Mathlib.Combinatorics.Pigeonhole

/-!
# Necessary conditions for hitting all sets of positive upper Banach density

The implication (2) → (3) at the start of the density proof of Hindman–Strauss
Question 5.7. The proof reuses the integral residue obstruction from the
combinatorially rich matrix preimage formalization. Only positive inputs and
positive target values are used in the hypothesis.
-/

open Finset Matrix EssentialCrMatrixPreimages
open scoped Classical

namespace HindmanStraussDensity

/-- The ith point of the length-n interval starting at a+1, for i < n. -/
def point (a i : ℕ) : ℕ+ := ⟨a + i + 1, Nat.succ_pos _⟩

/-- Some fixed reciprocal density 1/d is attained on arbitrarily long intervals. -/
def PositiveDensity (C : Set ℕ+) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ a n : ℕ, N < n ∧
    n ≤ d * ((range n).filter fun i => point a i ∈ C).card

theorem dense_color {r : ℕ} (χ : ℕ+ → Fin r) :
    ∃ c, PositiveDensity (χ ⁻¹' {c}) := by
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (χ 1).isLt
  suffices h : ∃ c, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      n ≤ r * ((range n).filter fun i => χ (point 0 i) = c).card by
    obtain ⟨c,hc⟩ := h
    refine ⟨c,r,hr,fun N => ?_⟩
    obtain ⟨n,hn,hcard⟩ := hc N
    refine ⟨0,n,hn,?_⟩
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hcard
  by_contra! h
  choose cut hcut using h
  let K := univ.sup cut
  let n := r * K + 1
  have hkn : K < n := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left K hr)
  obtain ⟨c,hc,hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := range n) (t := univ) (n := K) (f := fun i => χ (point 0 i))
    (fun _ _ => mem_univ _) (by simp [n])
  have hlt := hcut c n (lt_of_le_of_lt (Finset.le_sup hc) hkn)
  have hle := Nat.mul_lt_mul_of_pos_left hcard hr
  exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt hle)) hlt

theorem dense_of_progression {C : Set ℕ+} {d : ℕ} (hd : 0 < d)
    (hC : ∀ i : ℕ, point 0 (d * i) ∈ C) : PositiveDensity C := by
  refine ⟨d,hd,fun N => ⟨0,d * (N+1),?_,?_⟩⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_mul_of_pos_left _ hd)
  · apply Nat.mul_le_mul_left
    refine (Finset.card_range (N+1)).ge.trans ?_
    refine Finset.card_le_card_of_injOn (fun i => d * i) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd), ?_⟩
      exact hC i
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hd hij

theorem dense_residue {d : ℕ} (hd : 0 < d) :
    PositiveDensity {x | (d : ℤ) ∣ ((x : ℕ) : ℤ) - 1} := by
  apply dense_of_progression hd
  intro i
  change (d : ℤ) ∣ ((↑(0 + d * i + 1 : ℕ) : ℤ) - 1)
  simp

theorem density_necessity {ι κ : Type*} [Finite ι] [Fintype κ] {A : Matrix ι κ ℚ}
    (hit : ∀ C : Set ℕ+, PositiveDensity C → (solPNat A C).Nonempty) :
    ImagePartitionRegular A ∧ ∃ z : κ → ℤ, (A *ᵥ fun j => (z j : ℚ)) = 1 := by
  constructor
  · intro r χ
    obtain ⟨c,hc⟩ := dense_color χ
    exact ⟨c, hit _ hc⟩
  · by_contra hz
    obtain ⟨d,hd,hempty⟩ := exists_empty_preimage (A := A) fun ⟨z,hz'⟩ => hz ⟨z,funext hz'⟩
    obtain ⟨x,hx⟩ := hit _ (dense_residue hd)
    rw [solPNat_eq] at hx
    apply Set.notMem_empty (fun j => ((x j : ℕ) : ℤ))
    rw [← hempty]
    intro i
    obtain ⟨y,hy,hyi⟩ := hx i
    exact ⟨((y : ℕ) : ℤ),hy,hyi⟩

end HindmanStraussDensity

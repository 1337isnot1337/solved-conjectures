import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Erdős 1192 quadratic energy: basic definitions

`energy r B` is the number of ordered pairs of `r`-tuples from `B` with equal sums.
-/

namespace Erdos1192QuadraticEnergy

open Finset

section Defs

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- The `r`-fold additive energy `E_r(B)`: the number of pairs `(u, v)` of `r`-tuples of elements
of `B` (repetitions allowed, order matters) with `u 0 + ⋯ + u (r-1) = v 0 + ⋯ + v (r-1)`. -/
def energy (r : ℕ) (B : Finset G) : ℕ :=
  #{uv ∈ (Fintype.piFinset fun _ : Fin r => B) ×ˢ (Fintype.piFinset fun _ : Fin r => B) |
    ∑ i, uv.1 i = ∑ i, uv.2 i}

/-- The `r`-fold sumset `rT = {t₁ + ⋯ + t_r : tᵢ ∈ T}`. -/
def sumset (r : ℕ) (T : Finset G) : Finset G :=
  (Fintype.piFinset fun _ : Fin r => T).image fun t => ∑ i, t i

end Defs

/-- `k = min(d, r-1)`. -/
def kk (r d : ℕ) : ℕ := min d (r - 1)

/-- The threshold `δ = k(r-1) - k(k+1)/2` with `k = min(d, r-1)`. -/
def delta (r d : ℕ) : ℕ := kk r d * (r - 1) - kk r d * (kk r d + 1) / 2

section Collision

variable {α β : Type*} [DecidableEq β]

/-- Collision count as a sum of squares of fibre sizes. -/
lemma card_collisions_eq (A : Finset α) (g : α → β) :
    #{x ∈ A ×ˢ A | g x.1 = g x.2} = ∑ v ∈ A.image g, #{a ∈ A | g a = v} ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun x : α × α => g x.1) (t := A.image g)]
  · refine sum_congr rfl fun v _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, h⟩, rfl⟩
      exact ⟨⟨ha, rfl⟩, hb, h.symm⟩
    · rintro ⟨⟨ha, rfl⟩, hb, h⟩
      exact ⟨⟨⟨ha, hb⟩, h.symm⟩, rfl⟩
  · intro x hx
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hx
    exact mem_coe.2 (mem_image_of_mem g hx.1.1)

/-- Cauchy–Schwarz: `|A|^2 ≤ |g(A)| · #collisions`. -/
lemma card_sq_le_image_mul_collisions [DecidableEq α] (A : Finset α) (g : α → β) :
    #A ^ 2 ≤ #(A.image g) * #{x ∈ A ×ˢ A | g x.1 = g x.2} := by
  rw [card_collisions_eq]
  have h1 : #A = ∑ v ∈ A.image g, #{a ∈ A | g a = v} :=
    card_eq_sum_card_image g A
  rw [h1]
  exact sq_sum_le_card_mul_sum_sq

end Collision

section EnergyBound

variable {G : Type*} [AddCommMonoid G] [DecidableEq G] {β : Type*} [DecidableEq β]

/-- Abstract energy lower bound: if `g` is a statistic on `r`-tuples from `P ⊆ B` whose value
determines the sum, then `|P|^(2r) ≤ |g(P^r)| · E_r(B)`. -/
lemma energy_lower_of_statistic (r : ℕ) (B P : Finset G) (hPB : P ⊆ B)
    (g : (Fin r → G) → β)
    (hg : ∀ t ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ t' ∈ Fintype.piFinset (fun _ : Fin r => P),
      g t = g t' → ∑ i, t i = ∑ i, t' i) :
    #P ^ (2 * r) ≤ #((Fintype.piFinset fun _ : Fin r => P).image g) * energy r B := by
  set A := Fintype.piFinset fun _ : Fin r => P
  have hA : #A = #P ^ r := by simp [A]
  have h := card_sq_le_image_mul_collisions A g
  rw [hA, ← pow_mul, mul_comm r 2] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  unfold energy
  refine card_le_card ?_
  intro x hx
  simp only [mem_filter, mem_product] at hx ⊢
  refine ⟨⟨?_, ?_⟩, hg _ hx.1.1 _ hx.1.2 hx.2⟩
  · exact Fintype.mem_piFinset.2 fun i => hPB (Fintype.mem_piFinset.1 hx.1.1 i)
  · exact Fintype.mem_piFinset.2 fun i => hPB (Fintype.mem_piFinset.1 hx.1.2 i)

/-- Trivial lower bound from diagonal pairs: `|B|^r ≤ E_r(B)`. -/
lemma card_pow_le_energy (r : ℕ) (B : Finset G) : #B ^ r ≤ energy r B := by
  unfold energy
  have : #(Fintype.piFinset fun _ : Fin r => B) = #B ^ r := by simp
  rw [← this]
  refine card_le_card_of_injOn (fun t => (t, t)) ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, and_true]
    exact ⟨ht, ht⟩
  · intro a _ b _ h
    simpa using congrArg Prod.fst h

end EnergyBound

end Erdos1192QuadraticEnergy

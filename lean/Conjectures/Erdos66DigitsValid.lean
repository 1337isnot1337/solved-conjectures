module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsValid.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsBounds

/-! Carry-resolved mean, heavy-edge and conditional degree estimates for
the bipartite test on unequal columns. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {c ρ σ ε η U W D₁ D₂ P₁ P₂ : ℝ} {k d d' n z r : ℕ} {e : Bool}

namespace Labeled

structure Degree (A : Labeled α β) (D₁ D₂ : ℝ) : Prop where
  left : ∀ u, A.LocalBound (fun x _ ↦ x = u) D₁
  right : ∀ v, A.LocalBound (fun _ y ↦ y = v) D₂

theorem Degree.left_sum (h : A.Degree D₁ D₂) {t : ℕ} (ht : t < A.q)
    (b e : Bool) (u : α) :
    ((∑ v, A.entry t b e u v : ℕ) : ℝ) ≤ D₁ := by
  have H := (Nat.cast_le (α := ℝ) |>.mpr
    (A.rowTally_tally (fun x _ ↦ x = u) t b e)).trans (h.left u _ ht b)
  rw [rowTally, sum_comm] at H
  simpa using H

theorem Degree.right_sum (h : A.Degree D₁ D₂) {t : ℕ} (ht : t < A.q)
    (b e : Bool) (v : β) :
    ((∑ u, A.entry t b e u v : ℕ) : ℝ) ≤ D₂ := by
  have H := (Nat.cast_le (α := ℝ) |>.mpr
    (A.rowTally_tally (fun _ y ↦ y = v) t b e)).trans (h.right v _ ht b)
  simpa [rowTally] using H

theorem Profile.supported (h : A.Profile ε z r) (n : ℕ) (e : Bool) :
    ColumnMaps.Supported A n e (A.entry (n%A.q) false e) ((1+ε)^z) := by
  refine ⟨fun _ _ h ↦ h, ?_⟩
  rw [A.sum_entries]
  refine le_trans ?_ (h.flat _ (Nat.mod_lt n A.pos) false).2
  rw [Nat.cast_le, Block.cyclic, Fintype.sum_bool]
  cases e <;> omega

theorem Profile.heavySupported (h : A.Profile ε z r) (n : ℕ) (e : Bool) :
    ColumnMaps.Supported A n e (fun x y ↦ repeated (A.entry (n%A.q) false e x y))
      (z * ε * (1+ε)^z) := by
  constructor
  · intro x y hxy
    simp only [repeated] at hxy
    split at hxy <;> omega
  · rw [mul_assoc ((z:ℝ)*ε)]
    refine le_trans ?_ (h.repeats _ (Nat.mod_lt n A.pos) false)
    rw [Nat.cast_le, heavy, Fintype.sum_bool]
    change A.heavyRow _ _ _ ≤ _
    cases e <;> omega

end Labeled

theorem row_expectation {p : α → ℝ} {m : α → ℕ}
    (hP : 0 ≤ P₁) (hp : ∀ u, p u ≤ P₁) (hm : ((∑ u, m u : ℕ) : ℝ) ≤ D₁) :
    (∑ u, p u * m u) ≤ P₁*D₁ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hP)
  rw [Nat.cast_sum, mul_sum]
  exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hp u) (Nat.cast_nonneg _)

namespace ColumnMaps

structure Bounded (B : ColumnMaps α β V) (L R : Finset ℕ) (S : Finset V)
    (p : V → ℝ) (P₁ P₂ : ℝ) : Prop where
  nonneg : ∀ v ∈ S, 0 ≤ p v
  mem_left : ∀ a ∈ L, ∀ u, B.left a u ∈ S
  mem_right : ∀ b ∈ R, ∀ v, B.right b v ∈ S
  left_nonneg : 0 ≤ P₁
  right_nonneg : 0 ≤ P₂
  left : ∀ a ∈ L, ∀ u, p (B.left a u) ≤ P₁
  right : ∀ b ∈ R, ∀ v, p (B.right b v) ≤ P₂

theorem test_valid {S : Finset V} {G M H T D : ℝ}
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hb : B.Bounded L R S p P₁ P₂) (ha : A.Profile ε z r) (hg : A.Degree D₁ D₂)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hmean : A.mean = A.q * (ρ*σ)) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (hG : (((2^16)^z : ℕ) : ℝ) ≤ G)
    (hm : (1+ε)^z * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) ≤ M)
    (hh : (z * ε * (1+ε)^z) * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) ≤ H)
    (hs : cap c ((1+ε)^z) k n ≤ exp (-T))
    (hl : P₂*D₁ ≤ exp (-T)) (hr : P₁*D₂ ≤ exp (-T))
    (hD : 3 * M * exp (-T) ≤ exp (-D)) (e : Bool) :
    (B.test A L R e n).Valid S p (fun i ↦ (B.box i).vertices) G M H T D := by
  have hA := ha.flatBlock hε hε' hρ hσ hmean
  have ht := Nat.mod_lt n A.pos
  have hsupp := ha.supported n e
  refine BipartiteLabels.columnTest_valid _ B.box (fun _ ↦ A.entry (n%A.q) false e)
    hb.nonneg (B.subset L R hb.mem_left hb.mem_right _ _) (B.disjoint _ _ _ _) ?_
    ((hp.total_bound hA hc hk hη he hL hR hd hd' hsupp).trans hm)
    ((hp.total_bound hA hc hk hη he hL hR hd hd' (ha.heavySupported n e)).trans hh)
    (fun _ hi ↦ (hp.small_bound hA hc (by omega) hL hR hd hd' hsupp hi).trans hs) ?_ ?_ hD
  · intro i _ u _ v _
    exact (Nat.cast_le.mpr (ha.edge _ ht _ _ _ _)).trans hG
  · intro i hi u _
    rw [B.box_right]
    exact (row_expectation hb.right_nonneg (hb.right _ (mem_indices.mp hi).1.2)
      (hg.left_sum ht false e u)).trans hl
  · intro i hi v _
    rw [B.box_left (mem_indices.mp hi).2.1]
    exact (row_expectation hb.left_nonneg (hb.left _ (mem_indices.mp hi).1.1)
      (hg.right_sum ht false e v)).trans hr

end ColumnMaps
end Erdos66.Digit

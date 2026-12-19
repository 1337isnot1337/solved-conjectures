module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTileBounds.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsInput

/-! Conditional degrees are normalized by the opposite support size
divided by the square root of its radix. This normalization multiplies
on concatenation and cancels with the sampling density. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Labeled
variable {α β : Type*} [Fintype α] [Fintype β] {A : Labeled α β}
    {P : α → β → Prop} {D E F G : ℝ}

theorem LocalBound.mono (h : A.LocalBound P D) (hle : D ≤ E) : A.LocalBound P E :=
  fun t ht b ↦ (h t ht b).trans hle

theorem Degree.mono (h : A.Degree D E) (hl : D ≤ F) (hr : E ≤ G) : A.Degree F G :=
  ⟨fun u ↦ (h.left u).mono hl, fun v ↦ (h.right v).mono hr⟩

end Labeled

namespace Tile

variable {q t z z' r r' : ℕ} {ε δ P P' C : ℝ} {A B : Tile q} {U V : Tile t}

structure Good (A : Tile q) (δ C : ℝ) : Prop where
  lo : 1 ≤ (A.table A).mean
  hi : (A.table A).mean ≤ C
  det : (A.table A).Deterministic
  edge : ∀ x < q, ∀ e u v, (A.table A).entry x false e u v ≤ 2^16
  flat : ∀ x < q, |((A.table A).cyclic x false : ℝ) - (A.table A).mean| ≤ δ * (A.table A).mean
  repeats : ∀ x < q, ((A.table A).heavy x false : ℝ) ≤ δ * (A.table A).mean
  records : log #(A.table A).rows ≤ δ * log q

theorem scale_nonneg (A : Tile q) : 0 ≤ A.scale := by unfold scale; positivity

theorem density_scale (A : Tile q) : A.density * √(q:ℝ) = A.scale := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr A.pos
  have hs := sqrt_pos.mpr hq
  rw [density, scale]
  field_simp
  rw [sq_sqrt hq.le]

theorem density_pos (h : 1 ≤ A.scale) : 0 < A.density := by
  rw [← density_scale] at h
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h) (sqrt_nonneg _)

theorem mean_eq (A B : Tile q) : (A.table B).mean = (q:ℝ) * (A.density*B.density) :=
  Labeled.densities _

theorem scale_sq (A : Tile q) : A.scale^2 = (A.table A).mean := by
  rw [scale, div_pow, sq_sqrt (Nat.cast_nonneg _), sq]
  rfl

theorem scale_free (hq : 0 < q) : (free q hq).scale = √(q:ℝ) := by
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [← density_scale, density]
  change ((#(range q) : ℝ)/q) * _ = _
  rw [card_range, div_self hqr.ne', one_mul]

theorem scale_join (A : Tile q) (B : Tile t) : (A.join B).scale = A.scale * B.scale := by
  rw [scale, scale, scale, join_card, Nat.cast_mul, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _),
    div_mul_div_comm]

theorem density_join (A : Tile q) (B : Tile t) :
    (A.join B).density = A.density * B.density := by
  rw [density, density, density, join_card, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem table_join (A B : Tile q) (U V : Tile t) :
    (A.join U).table (B.join V) =
      ((A.table B).join (U.table V)).relabel (pair q t) (pair q t) := rfl

theorem Controlled.join (h : A.Controlled B ε P z r) (h' : U.Controlled V ε P' z' r')
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    (A.join U).Controlled (B.join V) ε (P*P') (z+z') (r*r') where
  profile := by
    rw [table_join]
    exact (h.profile.join h'.profile h₀ h₁).relabel _ _
  degree := by
    rw [table_join, scale_join, scale_join, mul_mul_mul_comm P P' B.scale,
      mul_mul_mul_comm P P' A.scale]
    exact (h.degree.join h'.degree).relabel _ _
  left := by rw [scale_join]; exact one_le_mul_of_one_le_of_one_le h.left h'.left
  right := by rw [scale_join]; exact one_le_mul_of_one_le_of_one_le h.right h'.right
  bound := one_le_mul_of_one_le_of_one_le h.bound h'.bound

theorem loops_join (h : (A.table A).LocalBound Eq P) (h' : (U.table U).LocalBound Eq P') :
    ((A.join U).table (A.join U)).LocalBound Eq (P*P') := by
  rw [table_join]
  exact (h.join_eq h').relabel _ _ fun _ _ he ↦ (pair q t).injective he

theorem Controlled.mono (h : A.Controlled B ε P z r) (hp : P ≤ P') (hr : r ≤ r') :
    A.Controlled B ε P' z r' where
  profile := { h.profile with records := h.profile.records.trans hr }
  degree := h.degree.mono (mul_le_mul_of_nonneg_right hp B.scale_nonneg)
    (mul_le_mul_of_nonneg_right hp A.scale_nonneg)
  left := h.left
  right := h.right
  bound := h.bound.trans hp

theorem Good.scale_lo (h : A.Good δ C) : 1 ≤ A.scale := by
  have hl := h.lo
  rw [← scale_sq] at hl
  nlinarith [A.scale_nonneg]

theorem Good.scale_hi (h : A.Good δ C) : A.scale ≤ C := by
  have hu := h.hi
  rw [← scale_sq] at hu
  nlinarith [h.scale_lo]

theorem Good.cap (h : A.Good δ C) : 1 ≤ C := h.lo.trans h.hi

theorem Good.localBound (h : A.Good δ C) (hδ : δ ≤ 1) (R : Fin q → Fin q → Prop) :
    (A.table A).LocalBound R (2*C) := by
  apply Labeled.bound_of_cyclic
  intro x hx b
  rw [Block.cyclic_adjusted]
  have hl := (abs_le.mp (h.flat _ (adjusted_lt hx b))).2
  nlinarith [h.hi, (A.table A).mean_nonneg]

theorem Good.common (h : A.Good δ C) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ 1) :
    A.Controlled A ε (2*C) 1 (#(A.table A).rows * (#(A.table A).rows * 2)) where
  profile := Labeled.profile_restricted hδ hδε h.det h.edge h.flat h.repeats
  degree := by
    have hle := le_mul_of_one_le_right (show 0 ≤ 2*C by linarith [h.cap]) h.scale_lo
    exact ⟨fun _ ↦ (h.localBound (hδε.trans hε) _).mono hle,
      fun _ ↦ (h.localBound (hδε.trans hε) _).mono hle⟩
  left := h.scale_lo
  right := h.scale_lo
  bound := by linarith [h.cap]

theorem card_le_cap (h : A.scale ≤ P) : (#A.D : ℝ) ≤ P * (free q A.pos).scale := by
  rw [scale_free]
  exact (div_le_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr A.pos))).mp h

theorem one_le_free (hq : 0 < q) : 1 ≤ (free q hq).scale := by
  rw [scale_free]
  exact one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ q from hq))

theorem left_free (A : Tile q) (h : 1 ≤ A.scale) (hP : A.scale ≤ P) (ε : ℝ) :
    (free q A.pos).Controlled A ε P 0 q where
  profile := Labeled.profile_free ε (.inl rfl) (.inl (free_inj A.pos))
  degree := by
    constructor
    · intro u
      exact (Labeled.bound_left _ (free_inj A.pos) u).mono
        (one_le_mul_of_one_le_of_one_le (h.trans hP) h)
    · intro v
      apply Labeled.bound_of_cyclic
      intro x hx b
      rw [Block.cyclic_left_free _ rfl hx]
      exact card_le_cap hP
  left := one_le_free _
  right := h
  bound := h.trans hP

theorem right_free (A : Tile q) (h : 1 ≤ A.scale) (hP : A.scale ≤ P) (ε : ℝ) :
    A.Controlled (free q A.pos) ε P 0 q where
  profile := Labeled.profile_free ε (.inr rfl) (.inr (free_inj A.pos))
  degree := by
    constructor
    · intro u
      apply Labeled.bound_of_cyclic
      intro x hx b
      rw [Block.cyclic_right_free _ rfl hx]
      exact card_le_cap hP
    · intro v
      exact (Labeled.bound_right _ (free_inj A.pos) v).mono
        (one_le_mul_of_one_le_of_one_le (h.trans hP) h)
  left := h
  right := one_le_free _
  bound := h.trans hP

theorem both_free (hq : 0 < q) (ε : ℝ) :
    (free q hq).Controlled (free q hq) ε 2 0 q where
  profile := Labeled.profile_free ε (.inl rfl) (.inl (free_inj hq))
  degree := by
    have hp := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 2 by norm_num) (one_le_free hq)
    exact ⟨fun u ↦ (Labeled.bound_left _ (free_inj hq) u).mono hp,
      fun v ↦ (Labeled.bound_right _ (free_inj hq) v).mono hp⟩
  left := one_le_free _
  right := one_le_free _
  bound := by norm_num

theorem loops_free (hq : 0 < q) : ((free q hq).table (free q hq)).LocalBound Eq 2 :=
  Labeled.bound_diagonal _ _ fun _ hx _ hy h ↦ free_inj hq hx hy h

end Tile
end Erdos66.Digit

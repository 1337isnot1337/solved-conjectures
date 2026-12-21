module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteProjectionBound.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteStep

/-! The weighted projection estimate of §3, with an explicit coefficient
depending only on C. The exponent in log p is three. -/

@[expose] public section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

def projectionCoeff (C : ℝ) : ℝ :=
  let k4 := 5*C^5
  let k7 := nextCoeff C k4 3
  let k8 := nextCoeff C k7 1
  let k9 := nextCoeff C k8 1
  let k11 := nextCoeff C k9 2
  let k13 := nextCoeff C k11 2
  nextCoeff C k13 3 * 8

def Ready (C : ℝ) (p : ℕ) : Prop :=
  5 ≤ p ∧ 1 ≤ log p ∧ tripleLimit C p 13 ≤ 1

variable {C : ℝ}

theorem projectionCoeff_nonneg (hc : 1 ≤ C) : 0 ≤ projectionCoeff C := by
  have hc' := zero_lt_one.trans_le hc
  unfold projectionCoeff nextCoeff
  dsimp only
  positivity

theorem eventually_ready (hc : 1 ≤ C) : ∀ᶠ p : ℕ in atTop, Ready C p := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (5 : ℕ),hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_triple_final hc)] with p hp hl ht
  exact ⟨hp,hl,ht⟩

variable {J F : Type*} [Field F] [Fintype F] {D : Tests F} {U : Endo F}
    {W : J → Planes F → ℝ} {S : Finset J}

theorem row_four (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (D : Tests F) :
    RowBound (l := 4) (s := 3) S W D U (by decide) 9 C := by
  intro j hj v T a k
  have hc' := zero_lt_one.trans_le hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  let p := (Fintype.card F : ℝ)
  have hp : 0 < p := by unfold p; positivity
  refine (mass_mono (hw j hj).nonneg (rowPart_cell _ _ _ _ _ _ _)).trans
    (((hg j hj).four hc (hw j hj) v a).trans ?_)
  calc
    5*C*height p^3*p^8 = 5*C*height p^2*(height p*p^8) := by ring
    _ ≤ 5*C^2*height p^2*(p*p^8) := by
      have hh := height_le hp
      have h0 := height_one (show 1 ≤ p by
        unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
      gcongr
    _ = rowCap p C 9 := by unfold rowCap; ring

theorem row_middle (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (D : Tests F)
    (i : Fin 17) (hi : i ∈ depths) (s n k : ℕ) (h : i.val+s ≤ 16) (hk : 1 ≤ k)
    (he : 48 ≤ 4*i.val+3*k) (hn : k ≤ n) :
    RowBound S W D U h n C := by
  intro j hj v T a r
  have hc' := zero_lt_one.trans_le hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  refine (mass_mono (hw j hj).nonneg (rowPart_cell _ _ _ _ _ _ _)).trans
    (((hg j hj).middle hc (hw j hj) hi hk he v a).trans ?_)
  unfold rowCap
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (show 4*C ≤ 5*C^2 by linarith only [hc,hc2]) (sq_nonneg _))
    (pow_le_pow_right₀ hp hn) (by positivity) (by positivity)

theorem row_last (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (hu : Function.Injective U)
    (hd : SparseLines D C) (ht : tripleLimit C (Fintype.card F) 13 ≤ 1) :
    RowBound (l := 13) (s := 3) S W D U (by decide) 0 C := by
  intro j hj v T a k
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  refine (final_row (hg j hj) hc (hw j hj) hu hd ht v T a k).trans ?_
  rw [rowCap,pow_zero,mul_one]
  exact (show 4*C^2 ≤ 5*C^2 by linarith only [sq_nonneg C]).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (height_one hp)))

theorem shifts_exist (hc : 1 ≤ C) (hp : Ready C (Fintype.card F))
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (hl : SparseLines D C)
    (hu : Function.Injective U) (hg : ∀ j ∈ S, GoodMap (W j) C U) :
    ∃ f : Shifts F, PrefixShift f ∧ ∀ j ∈ S, ∀ v,
      mass (W j) (live D f 16 U v) ≤ projectionCoeff C * (log (Fintype.card F))^3 := by
  have hp' : 1 < (Fintype.card F : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card F by exact lt_of_lt_of_le (by decide) hp.1)
  have hc' := zero_lt_one.trans_le hc
  have h4 : BoundAt S W D U 4 12 (5*C^5) := by
    refine ⟨by positivity,0,fun _ _ _ _ ↦ rfl,?_⟩
    exact fun j hj ↦ initial_mass (hg j hj) hc (hw j hj) hd
  have h7 := BoundAt.step hp' hc hs hw hd _ (row_four hc hw hg D) h4
  have h8 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 7 (by decide) 1 8 7 (by decide) (by decide) (by decide) (by decide)) h7
  have h9 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 8 (by decide) 1 7 6 (by decide) (by decide) (by decide) (by decide)) h8
  have h11 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 9 (by decide) 2 5 4 (by decide) (by decide) (by decide) (by decide)) h9
  have h13 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 11 (by decide) 2 3 2 (by decide) (by decide) (by decide) (by decide)) h11
  obtain ⟨hK,f,hf,hf'⟩ := BoundAt.step hp' hc hs hw hd _
    (row_last hc hw hg hu hl hp.2.2) h13
  let K := nextCoeff C (nextCoeff C (nextCoeff C (nextCoeff C (nextCoeff C
    (nextCoeff C (5*C^5) 3) 1) 1) 2) 2) 3
  have h0 : 0 ≤ K := hK
  have hh := height_one hp'.le
  have hb : height (Fintype.card F) ≤ 2 * log (Fintype.card F) := by
    unfold height
    linarith only [hp.2.1]
  refine ⟨f,hf,fun j hj v ↦ (hf' j hj v).trans ?_⟩
  change capacity (Fintype.card F) K 0 ≤ K*8 * (log (Fintype.card F))^3
  rw [capacity,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh) hb 3) h0).trans_eq
    (by ring)

/-- Lemma 3.1. The map and every row shift are selected before the
translated target v. No condition on the size of v is used. -/
theorem projection_estimate (hc : 1 ≤ C) (hp : Ready C (Fintype.card F))
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (hl : SparseLines D C) :
    ∃ (U : Planes F ≃ₗ[F] Planes F) (f : Shifts F), PrefixShift f ∧ ∀ j ∈ S, ∀ v,
      (∑ x, if accepts D f (U (v-x)) then W j x else 0) ≤
        projectionCoeff C * (log (Fintype.card F))^3 := by
  obtain ⟨U,hU⟩ := choose_linear hp.1 hc hs hw
  obtain ⟨f,hf,h⟩ := shifts_exist hc hp hs hw hd hl U.injective hU
  refine ⟨U,f,hf,?_⟩
  intro j hj v
  have he (z : Planes F) : passes D f 16 z ↔ accepts D f z :=
    ⟨fun h i ↦ h i i.isLt,fun h i _ ↦ h i⟩
  have h' := h j hj v
  simp only [mass,live,sum_filter,he] at h'
  exact h'

end Erdos66.Remote

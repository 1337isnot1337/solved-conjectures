import Conjectures.FourierGainPair
import Conjectures.FourierGainScale

/-! A stationary walk with the caps from the pruned graph forces
a subspace whose gain exceeds the assumed upper bound. -/

namespace FourierDim.Info.Walk
open Finset Energy Module Filter Real
open scoped Classical
noncomputable section

theorem forces_gain :
    ∀ᶠ n : ℕ in atTop, ∀ {G E : Type} [AddCommGroup G] [Module (ZMod 2) G]
      [Fintype G] [DecidableEq G] [Fintype E]
      {X S : Finset G} [Nonempty ↥X] [Nonempty ↥S] (T : Walk ↥X E ↥S) (other : ↥X → E → ↥S),
    X ⊆ S → S.card = n →
    (∀ x i, (T.dest x i).val + (T.label x i).val = x.val + (other x i).val) →
    (∀ x j, push (T.edge x) (T.label x) j ≤ 40000 * (n:ℝ)^(-0.506:ℝ)) →
    (∀ x j, push (T.edge x) (other x) j ≤ 40000 * (n:ℝ)^(-0.506:ℝ)) →
    (∀ x u, T.step x u ≤ 8/25) →
    (∀ u, T.p u ≤ 20000*(n:ℝ)^(-0.99575:ℝ)) →
    ¬ Gain S ((n:ℝ)^(0.50025:ℝ)) := by
  filter_upwards [common_noise 40000,tape_small,eventually_ge_atTop (1:ℕ)]
    with n noise tiny hn
  intro G E _ _ _ _ _ X S _ _ T other sub card relation cap alt step mass gain
  let q := ⌈(n:ℝ)^(0.495:ℝ)⌉₊
  have one : 1 ≤ (n:ℝ)^(0.495:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hq : (n:ℝ)^(0.495:ℝ) ≤ q := Nat.le_ceil _
  have pos : 0 < q := Nat.cast_pos.mp (zero_lt_one.trans_le (one.trans hq))
  have upper : (q:ℝ) ≤ 2*(n:ℝ)^(0.495:ℝ) := by
    have u : (q:ℝ) < (n:ℝ)^(0.495:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [u,one]
  have le : Fintype.card ↥X ≤ n := by
    rw [Fintype.card_coe,← card]
    exact card_le_card sub
  obtain ⟨p,law,size,close⟩ := noise T Subtype.val Subtype.val other le
    ((Fintype.card_coe _).trans card) pos hq relation cap alt step
  have low := T.charge sub (by positivity) mass p close
  apply (tiny q upper).not_ge
  refine low.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (gain.collisions _).trans
    (mul_le_mul_of_nonneg_left (shift_rank_size law size) (by positivity))

end
end FourierDim.Info.Walk

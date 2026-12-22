import Conjectures.FourierNoiseTranslate

/-! Lemma 9 with a support bound in place of the weaker entropy bound.
The noise is the image of a uniform tape of length q*t. -/

namespace FourierDim.Info.Walk
open Finset Filter
noncomputable section

theorem common_noise (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X E Y G : Type} [Fintype X] [Nonempty X] [DecidableEq X]
      [Fintype E] [Fintype Y] [Nonempty Y] [DecidableEq Y]
      [AddCommGroup G] [Fintype G] [DecidableEq G]
      (T : Walk X E Y) (a : X → G) (e : Y → G) (other : X → E → Y) {q : ℕ},
    Fintype.card X ≤ n → Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q →
    (∀ x i, a (T.dest x i) + e (T.label x i) = a x + e (other x i)) →
    (∀ x j, push (T.edge x) (T.label x) j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
    (∀ x j, push (T.edge x) (other x) j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
    (∀ x u, T.step x u ≤ 8/25) →
    ∃ p : G → ℝ, Law p ∧ (univ.filter fun z => 0 < p z).card ≤ n ^ (q * steps n) ∧
      1/2 ≤ T.pair_avg (fun u v =>
        if u ≠ v ∧ tv p (fun z => p (z+(a u-a v))) ≤ 1/2 then 1 else 0) := by
  filter_upwards [hidden_walk C, approximate C] with n walk approx X E Y G fx nx dx fe fy ny
    dy ag fg dg T a e other q bound card hq hs rel cap otherCap collision
  obtain ⟨t,ht,low⟩ := walk T bound card hq hs cap
  refine ⟨noise e q t, noise_law e q t, ?_, ?_⟩
  · apply (noise_size e q t).trans
    rw [card]
    exact Nat.pow_le_pow_right (card ▸ Fintype.card_pos) (Nat.mul_le_mul_left q ht.le)
  · have b := T.pair_close (T.observe_law hq t) low collision (oSum a e t)
      (fun x => shifted e q t (a x)) (approx T a e other card hq hs rel otherCap t ht)
    simpa only [shift_tv] using b

end
end FourierDim.Info.Walk

import Conjectures.FourierEnergyHigh

namespace FourierDim.Energy
open Finset Real Filter
open scoped Classical
noncomputable section

/-- Lemma 5 with u = jρ, uniformly in j ≥ 2. -/
theorem bound : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] [Fintype G]
    (S : Finset G), S.card = s → Gain S ((s:ℝ)^(0.50025:ℝ)) →
    ∀ u : ℝ, 0.0005 ≤ u →
    ((S.filter fun a => (s:ℝ)^(1.00025+2*u) < E S a).card:ℝ) ≤
      4*(s:ℝ)^(1.00025-u) := by
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 0.00025 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),grow.eventually_ge_atTop 18] with s hs large
  intro G _ _ _ _ S card gain u hu
  have one : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  obtain ⟨lp,up⟩ := admissible one hu
  have charge := gain.rare (by positivity)
    (filter_subset (fun a => (s:ℝ)^(1.00025+2*u) < E S a) S) lp up
    (fun a h => often one large hu card gain (mem_filter.mp h).1 (mem_filter.mp h).2)
  rwa [card,mean_cost (zero_lt_one.trans_le one)] at charge

/-- The two numerical instances used in the plane selection. -/
theorem both : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] [Fintype G]
    (S : Finset G), S.card = s → Gain S ((s:ℝ)^(0.50025:ℝ)) →
    ((S.filter fun a => (s:ℝ)^(1.00125:ℝ) < E S a).card:ℝ) ≤ 4*(s:ℝ)^(0.99975:ℝ) ∧
    ((S.filter fun a => (s:ℝ)^(1.00425:ℝ) < E S a).card:ℝ) ≤ 4*(s:ℝ)^(0.99825:ℝ) := by
  filter_upwards [bound] with s hs
  intro G _ _ _ _ S card h
  constructor
  · simpa only [show (1.00025:ℝ)+2*0.0005 = 1.00125 by norm_num,
      show (1.00025:ℝ)-0.0005 = 0.99975 by norm_num] using hs S card h 0.0005 le_rfl
  · simpa only [show (1.00025:ℝ)+2*0.002 = 1.00425 by norm_num,
      show (1.00025:ℝ)-0.002 = 0.99825 by norm_num] using hs S card h 0.002 (by norm_num)

end
end FourierDim.Energy

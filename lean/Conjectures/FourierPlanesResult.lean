import Conjectures.FourierPlanesRotate
import Conjectures.FourierPlanesCount

/-! Lower bound for the oriented edges of Lemma 6. Projecting to the
first endpoint and first label recovers the original ordered pair. -/

namespace FourierDim.Planes
open Finset Energy Filter
open scoped Classical
noncomputable section

theorem many : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (S : Finset G), S = Pairs.support f → S.card = s →
    (∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) → Gain S ((s:ℝ)^(0.50025:ℝ)) →
    0.0001*(s:ℝ)^2 ≤ (Edges.edges S s).card := by
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 0.00025 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [pairs_bound,both,eventually_ge_atTop (1:ℕ),grow.eventually_ge_atTop 40000]
    with s bound caps hs room
  intro G _ _ _ _ f S sf card corr gain
  have one : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  obtain ⟨few,rare⟩ := caps S card gain
  have small (a) (ha : a ∈ starts S s) :
      ((Pairs.covered (heavy S s a) a f).card:ℝ) ≤ 0.999*s := by
    apply bound f _ a (sf ▸ card) corr _ (heavy_size (zero_lt_one.trans_le one) ha)
    intro D
    have h := gain D
    rwa [card,sf] at h
  have sub : candidates S s f \ cost S s ⊆
      (Edges.edges S s).image (fun q => (q.1,q.2.2.1)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨v,w,edge⟩ := orient sf one corr h
    exact mem_image.mpr ⟨(a,v,b,w),edge,rfl⟩
  exact (survivors one (by exact_mod_cast card) (budget one room) few rare small).trans
    (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le))

end
end FourierDim.Planes

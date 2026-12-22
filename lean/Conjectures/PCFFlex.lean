import Conjectures.PCFFlexMeans
import Conjectures.PCFFirstSingles

/-! A flexible vertex has either a degree deficit or extra colors
from the first trial. -/

namespace PCF
open Finset Real
noncomputable section

variable {V C W : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {α a : ℝ} {x : V}

def Reserve (N : V → Finset V) (A : V → Finset C) (f : V → Option C) (Q : ℕ)
    (a α : ℝ) (x : V) : Prop :=
  Flexible N A Q a x → a^2*Q ≤ (Q:ℝ) - (N x).card ∨ α^3*Q ≤ slack (A x) f (N x)

namespace FirstLaw

variable [Fintype V] [Fintype C] [Fintype W] [Nonempty W] {draw : V → W → Option C}

theorem slack_tail (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q)
    (cases : a^2*(Q:ℝ)^2/4 ≤ deficit N A x ∨ 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)) :
    prob (fun ω => slack (A x) (keep N (proposals draw ω)) (N x) < α^3*Q) ≤
      (N x).card * exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) := by
  have hα : α ≤ 1 := by linarith
  apply h.outside_lower ha hα deg (N x) Q (deg x)
    (fun g => slack (A x) (keep N g) (N x) < α^3*Q) (α^3*Q)
    (by positivity) (pow_le_one₀ ha.le hα)
  intro f hf
  rcases le_or_gt (a^2*(Q:ℝ)^2/4) (deficit N A x) with hd|hd
  · refine ⟨_,h.lost_mean ha hb hc (deg x) hf hd,fun g hg hbad => ?_⟩
    exact (score_lost simple hg (A x) A).trans_lt hbad
  · have hgaps := cases.resolve_left (not_le.mpr hd)
    refine ⟨_,h.pair_mean ha hb hc (deg x) hf hd hgaps,fun g hg hbad => ?_⟩
    exact (score_two simple hg A).trans_lt hbad

theorem reserve_tail (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (x : V) :
    prob (fun ω => ¬ Reserve N A (keep N (proposals draw ω)) Q a α x) ≤
      Q * exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) := by
  by_cases hc' : a^2*(Q:ℝ)^2/4 ≤ deficit N A x ∨ 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)
  · refine (prob_mono ?_).trans ((h.slack_tail ha hb hc simple deg hc').trans ?_)
    · exact fun ω bad => lt_of_not_ge fun hslack => bad fun _ => Or.inr hslack
    · have hs : ((N x).card:ℝ) ≤ Q := by exact_mod_cast (deg x)
      gcongr
  · have ok (ω : V → W) : Reserve N A (keep N (proposals draw ω)) Q a α x := by
      intro flex
      left
      by_contra! hn
      exact flex ⟨hn,lt_of_not_ge fun e => hc' (Or.inl e),lt_of_not_ge fun e => hc' (Or.inr e)⟩
    simp only [prob,ok,not_true_eq_false,ite_false,avg_const]
    positivity

end FirstLaw
end
end PCF

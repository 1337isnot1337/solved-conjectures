import Conjectures.CliqueFreePackingSharpGroupStep
import Conjectures.CliqueFreePackingSharpOffers
import Conjectures.CliqueFreePackingSharpAbsorb

/-! Input for one random round with the sharp parameters. The groups
and their random updates will be constructed after seeing the active
boards, weights and plan. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {r U μ ε η p : ℝ} {F : Finset (Finset (Cell B k V))} {y : Cell B k V → ℝ}

structure Ready (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V)
    (a : Rates) (r U μ ε η p : ℝ) : Prop where
  means : MeanScale a U r μ ε
  rates : a.Valid
  base : 0 ≤ a.R₀
  gain : a.U = r^(1/4:ℝ)
  time : 0 < p
  prob : p ≤ 1
  eta : 0 < η
  small : η ≤ 1/30
  lower : 1 ≤ p*U
  update : a.β*U ≤ 1
  limit : 5*μ ≤ a.θ
  total : 5*a.θ*a.R ≤ η/10
  size : 1 ≤ (k:ℝ)*μ
  graph : Neighbors (trimmed G D) D
  live : Live D f p η
  plan : ∃ y, Plan D f p η y
  tiny : ∀ i, f.x i ≤ μ
  cap : ∀ i, mass f.x (trimmed G D i) ≤ a.R
  count : ∀ i ∈ support D i.1, (f.counter i : ℝ)+1 ≤ a.K
  scale : GroupScale r a.R
  cutoff : Cutoff a.α (r^8) U ε (levels a.α r)

namespace Ready
variable (h : Ready G D f a r U μ ε η p)
include h

theorem theta : a.θ ≤ 1/10 := by
  have e := (h.means.scale.theta.raise (j:=-1) (by decide)).le
  rw [zpow_neg_one,inv_eq_one_div] at e
  exact e.trans (one_div_le_one_div_of_le (by norm_num) h.means.scale.bounds.large)

theorem safety {q : Cell B k V → ℝ} (hd : ∀ i, q i ≤ 5*a.θ*f.x i) :
    Safety D f q a U μ where
  tails := h.means.scale.bounds
  load := h.means.scale.load_le
  count := h.means.counter
  base := h.base
  tiny := h.tiny
  dom := hd
  size := h.size
  lower b z hz := h.lower.trans
    (mul_le_mul_of_nonneg_right (h.live.lower b z hz) h.means.scale.pos.le)
  upper := h.live.prob
  line := h.live.lines

variable [DecidableEq B] [DecidableEq V]

theorem offers (hy : Plan D f p η y) (F : Finset (Finset (Cell B k V))) :
    Offers (trimmed G D) D f (propose y a.θ (covered F)) (covered F) a.θ η a.R p :=
  hy.offers h.live h.time h.prob h.eta h.small h.rates.rate.le h.theta h.rates.load.le
    h.tiny h.limit h.total h.cap _

end Ready

end
end CliqueFreePacking.Sharp

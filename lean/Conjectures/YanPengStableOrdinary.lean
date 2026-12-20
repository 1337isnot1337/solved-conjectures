import Conjectures.YanPengStablePrune
import Conjectures.YanPengStableHigh

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

theorem Margin.ordinary [Fintype V] (m : Margin r t ζ τ b) (hr : 3 ≤ r) (ht : 2 ≤ t)
    (crit : LinkCriterion r t F) (ext : Extendible r (t-1) N F (r*level r (t-1)-ζ))
    (recov : Recover r (t-1) N F (r*level r (t-1)-ζ))
    (u : IsUniform r G) (onU : On G U) (free : Free F G)
    (sz : 2*N ≤ U.card) (big : 1 ≤ b*U.card)
    (enough : (space r t:ℝ) ≤ (b*τ/4)*U.card)
    (mind : MinDegree G U ((r*level r (t-1)-b*τ/4)*(U.card:ℝ)^(r-1))) :
    Partite (t-1) G := by
  let P := prune r t U G
  let W := highSet r U P (r*level r (t-1)-τ)
  have sub : P ⊆ G := prune_sub _ _ _ _
  have uni : IsUniform r P := fun e h => u e (sub h)
  have onP : On P U := fun e h => onU e (sub h)
  have weak : WeakFree F P := prune_weak u onU free
  have dense := prune_many hr u onU m.bpos m.positive enough mind
  have pc : Partite (t-1) (restrict P W) :=
    m.stability hr ht crit ext uni onP weak sz big dense
  have small : SmallOutside U W b := m.few hr ht crit uni onP weak big dense
  have wu : W ⊆ U := high_sub _ _ _ _
  have hb : b ≤ 1/2 := by linarith [m.size]
  have half := small.half hb
  have minP : MinDegree (restrict P W) W ((r*level r (t-1)-ζ)*(W.card:ℝ)^(r-1)) :=
    small.min hr uni onP wu (high_min _ _ _ _) (by linarith [m.loss,m.small,m.bpos])
  have col := recov u onU free ((restrict_sub P W).trans sub) (restrict_on P W) wu
    half (by omega) minP pc
  have gap : r*level r (t-1)-ζ+b ≤ r*level r (t-1)-b*τ/4 := by
    linarith [m.loss,m.small,m.positive,mul_le_mul_of_nonneg_right m.size m.positive.le]
  simpa only [restrict_eq onU] using
    ext.restore hr u onU free Subset.rfl mind sz hb gap small wu col

theorem degree_threshold (hr : 3 ≤ r) (ht : 2 ≤ t)
    (crit : LinkCriterion r t F) (hz : 0 < ζ)
    (recov : Recover r (t-1) N F (r*level r (t-1)-ζ))
    (ext : Extendible r (t-1) N F (r*level r (t-1)-ζ)) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : Graph V} {U : Finset V}, n₀ ≤ U.card → IsUniform r G → On G U → Free F G →
      MinDegree G U ((r*level r (t-1)-η)*(U.card:ℝ)^(r-1)) → Partite (t-1) G := by
  obtain ⟨τ,b,m⟩ := margin_exists hr ht hz
  have bp := m.bpos
  have tp := m.positive
  obtain ⟨n,hn⟩ := exists_nat_ge (1/b)
  obtain ⟨s,hs⟩ := exists_nat_ge ((space r t:ℝ)/(b*τ/4))
  refine ⟨b*τ/4,by positivity,max (2*N) (max n s),?_⟩
  intro V i j G U size u onU free mind
  obtain ⟨sz,h⟩ := max_le_iff.mp size
  obtain ⟨l,k⟩ := max_le_iff.mp h
  exact m.ordinary hr ht crit ext recov u onU free sz
    ((div_le_iff₀' bp).mp (hn.trans (Nat.cast_le.mpr l)))
    ((div_le_iff₀' (by positivity)).mp (hs.trans (Nat.cast_le.mpr k))) mind

end
end YanPengSparsePerfection.Turan

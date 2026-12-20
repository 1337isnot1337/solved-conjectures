import Conjectures.YanPengStableMargin
import Conjectures.YanPengSymImprove
import Conjectures.YanPengSymPartite

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

variable [Fintype V] {p p' : V → V}

theorem Margin.move (m : Margin r t ζ τ b) (hr : 3 ≤ r)
    (ext : Extendible r (t-1) N F (r*level r (t-1)-ζ))
    (u : IsUniform r G) (weak : WeakFree F G)
    (sz : 2*N ≤ U.card) (big : 1 ≤ b*U.card)
    (hW : W = highSet r U (BL r U G p) (r*level r (t-1)-τ))
    (sw : SmallOutside U W b)
    (sz' : SmallOutside U Z b) (ok : Partite (t-1) (restrict (BL r U G p') Z))
    (eq : ∀ z, z ≠ x → p' z = p z) :
    Partite (t-1) (restrict (BL r U G p) W) := by
  let Y := (W ∩ Z).erase x
  have yw : Y ⊆ W := (erase_subset _ _).trans inter_subset_left
  have yz : Y ⊆ Z := (erase_subset _ _).trans inter_subset_right
  have sub : W ⊆ U := by rw [hW]; exact high_sub _ _ _ _
  have inc : Y ⊆ U := yw.trans sub
  have ok' : Partite (t-1) (restrict (BL r U G p') Y) := by
    rw [← restrict_restrict (BL r U G p') yz]
    exact partite_sub ok (restrict_sub _ _)
  have pc : Partite (t-1) (restrict (BL r U G p) Y) := by
    rw [restrict_BL inc] at ok' ⊢
    rw [BL_agree (p':=p') (p:=p) (fun z hz => eq z (mem_erase.mp hz).1)] at ok'
    exact ok'
  have high : MinDegree (BL r U G p) W ((r*level r (t-1)-τ)*(U.card:ℝ)^(r-1)) := by
    rw [hW]
    exact high_min _ _ _ _
  exact ext.restore hr (BL_uniform _ _ _ _) (BL_on _ _ _ _) (BL_weak u weak _ _).free
    sub high sz (by linarith [m.size] : 3*b ≤ 1/2)
    (by linarith [m.small,m.loss]) (sw.common sz' big x) yw pc

end
end YanPengSparsePerfection.Turan

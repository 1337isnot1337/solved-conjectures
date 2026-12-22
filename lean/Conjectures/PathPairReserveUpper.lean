import Conjectures.PathPairReserveTargets
import Conjectures.PathPairReserveResult

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

open Reserve Filter

/-- A graph of arbitrarily small relative degree can carry every
matching of a fixed, sufficiently small positive relative size. -/
theorem reserve_upper {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.maxDegree:ℝ) ≤ ε*D n ∧ ∀ (P : Type) [Fintype P] (x y : P → Fin n),
      Injective (Sum.elim x y) → (Fintype.card P:ℝ) ≤ 10*δ*n → Routes G x y := by
  let u := min (ε/8) (1/3200)
  let δ := u/100000
  let h := ⌈72/δ⌉₊
  have pu : 0 < u := by unfold u; positivity
  have su : u ≤ 1/3200 := min_le_right _ _
  have he : 8*u ≤ ε := by linarith only [show u ≤ ε/8 from min_le_left _ _]
  refine ⟨δ,by unfold δ; positivity,by unfold δ; linarith,?_⟩
  filter_upwards [target pu su he (δ:=δ) rfl (show 72/δ ≤ h from Nat.le_ceil _),
    product (σ:=1/100) (by norm_num) le_rfl, D_tendsto.eventually (eventually_ge_atTop 0)]
    with n ht hp dn
  obtain ⟨k,Q,pk,lk,w,ku,low,high,a,b,c,deg⟩ := ht
  obtain ⟨d,m,q,hd,hm,bounds,mk,dk,wl,wh⟩ := hp _ _ low high a b
  have words : 3*k ≤ Fintype.card (Word q) := by exact_mod_cast wl
  have access := available (V:=Fin n) pk (h:=h) (by rwa [Fintype.card_fin]) words
  have fits : 7*(2*Fintype.card (Word q)+2*d*(Fintype.card (Word q)/m)) ≤
      Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact fit pu (by linarith only [su]) (by linarith only [mk,c,Nat.cast_nonneg (α:=ℝ) Q])
      (by linarith only [dk,dn]) (by linarith only [wh,ku,Nat.cast_nonneg (α:=ℝ) k])
  obtain ⟨G,bd,routes⟩ := build q hd hm bounds fits access
  refine ⟨G,(Nat.cast_le.mpr bd).trans deg,?_⟩
  intro P _ x y inj few
  exact routes P x y inj (by exact_mod_cast few.trans lk)

end
end PathPair

import Conjectures.PathPairSequence
import Conjectures.PathPairNetwork
import Conjectures.PathPairRelay

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

variable {q : Fin d → ℕ}

theorem splice_valid (z x y : Word q) (j : ℕ) :
    cut z (linePlan d (j+1)) (splice (min j d) x y) =
      cut z (linePlan d (j+1)) (splice (min (j+1) d) x y) := by
  apply cut_eq.mpr
  intro k hk
  simp only [linePlan,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel] at hk
  have eq : (k.val < min j d) ↔ k.val < min (j+1) d := by omega
  simp only [splice,eq]

theorem line_routes [Fintype I] (z : Word q) (hb : 0 < b)
    (x y : I → Port q b) (hx : Cap x b) (hy : Cap y b)
    (load : ∀ j ≤ d, Cap (fun i => splice j (x i).1 (y i).1) (b*b)) :
    let N := fun j => cut z (linePlan d j)
    Routes (network (d+2) N b) (portAt (d+2) N 0 ∘ x) (portAt (d+2) N (d+2) ∘ y) := by
  let w (j : ℕ) (i : I) := splice j (x i).1 (y i).1
  have l : Cap (fun i => (w 0 i,(x i).2)) b := by simpa only [w,splice_zero,Prod.mk.eta]
  have r : Cap (fun i => (w d i,(y i).2)) b := by simpa only [w,splice_end,Prod.mk.eta]
  obtain ⟨c,h0,hz,hc⟩ := relay (d := d) hb w _ _ l r load
  let N (j : ℕ) := cut z (linePlan d j)
  have rt := network_routes (n := d+2) (N := N) (fun j => w (min j d)) c
    (fun j _ => line_link z j) (fun j _ _ => splice_valid z _ _ j)
    (fun j hj => hc j (Nat.le_of_lt_succ hj))
  rw [h0,hz,Nat.zero_min,min_eq_right (show d ≤ d+2 by omega)] at rt
  simp only [w,splice_zero,splice_end] at rt
  exact rt
end
end PathPair

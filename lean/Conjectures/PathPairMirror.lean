import Conjectures.PathPairSequence
import Conjectures.PathPairNetwork
import Conjectures.PathPairBenes

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

variable {q : Fin d → ℕ}

theorem fold_routes [Fintype I] (hd : 0 < d) (z : Word q)
    (x y : I → Word q) (hx : Injective x) (hy : Injective y) :
    let N := fun j => cut z (foldPlan d j)
    Routes (network (2*d) N 1) (fun i => emit (2*d) N 0 (x i) 0)
      (fun i => emit (2*d) N (2*d) (y i) 0) := by
  let N (j : ℕ) := cut z (foldPlan d j)
  obtain ⟨w,r,s,h,g⟩ := benes hd x y hx hy
  let a (j : ℕ) := w (min j (2*d-1))
  have u (j : ℕ) (hj : j < 2*d) (i : I) :
      N (j+1) (a j i) = N (j+1) (a (j+1) i) := by
    unfold a
    by_cases e : j < 2*d-1
    · rw [min_eq_left e.le,min_eq_left (show j+1 ≤ 2*d-1 by omega)]
      apply cut_eq.mpr
      have v : foldPlan d (j+1) = min j (2*d-2-j) := by
        unfold foldPlan
        split <;> omega
      rw [v]
      exact g j e i
    rw [min_eq_right (by omega),min_eq_right (by omega)]
  have v (j : ℕ) (hj : j < 2*d) :
      Injective (fun i => (a j i,(0 : Fin 1),(0 : Fin 1))) :=
    fun _ _ e => h (min j (2*d-1)) (by omega) (Prod.mk.inj e).1
  have rt := network_routes (n := 2*d) (N := N) a (fun _ _ => (0 : Fin 1))
    (fun _ hj => fold_link z hj) u v
  have h0 : a 0 = x := by simpa only [a,Nat.zero_min]
  have hz : a (2*d) = y := by simpa only [a,min_eq_right (Nat.sub_le (2*d) 1)]
  rw [h0,hz] at rt
  exact rt
end
end PathPair

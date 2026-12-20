import Conjectures.PathPairNetworkBad
import Conjectures.PathPairNetworkDegree
import Conjectures.PathPairWalk

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

theorem port_inj {j : ℕ} (hj : j ≤ n) (h : Injective (N j)) :
    Injective (portAt (b := b) n N j) := by
  intro i k a
  have ha := congrArg Prod.snd a
  refine Prod.ext (h ?_) ha
  exact (emit_name _ _ hj).symm.trans ((congrArg nameAt a).trans (emit_name _ _ hj))

theorem distinct_ports (hn : 0 < n) (h : Injective (N 0)) (g : Injective (N n)) (b : ℕ) :
    Injective (Sum.elim (portAt (b := b) n N 0) (portAt n N n)) := by
  have sep (x y : W × Fin b) : portAt n N 0 x ≠ portAt n N n y := by
    intro a
    have eq : 0 = n :=
      (emit_level _ _ (Nat.zero_le _)).symm.trans ((congrArg level a).trans (emit_level _ _ le_rfl))
    omega
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (port_inj (Nat.zero_le _) h e)
  · exact (sep _ _ e).elim
  · exact (sep _ _ e.symm).elim
  · exact congrArg Sum.inr (port_inj le_rfl g e)

theorem network_routes (w : ℕ → I → W) (c : ℕ → I → Fin b)
    (link : ∀ j < n, Injective (fun x => (N j x,N (j+1) x)))
    (valid : ∀ j < n, ∀ i, N (j+1) (w j i) = N (j+1) (w (j+1) i))
    (used : ∀ j < n, Injective (fun i => (w j i,c j i,c (j+1) i))) :
    Routes (network n N b) (fun i => emit n N 0 (w 0 i) (c 0 i))
      (fun i => emit n N n (w n i) (c n i)) := by
  let p (j : ℕ) (i : I) := emit n N j (w j i) (c j i)
  refine chain_routes (n := n) p level (fun _ hj _ => emit_level _ _ hj) ?_ ?_
  · intro j hj i
    exact Or.inl ⟨j,hj,w j i,c j i,c (j+1) i,rfl,
      (emit_eq hj (valid j hj i) _).symm⟩
  · intro j hj i k eq
    obtain ⟨r,s⟩ := Prod.mk.inj eq
    apply used j hj
    have t : N j (w j i) = N j (w j k) := (emit_name _ _ hj.le).symm.trans
      ((congrArg nameAt r).trans (emit_name _ _ hj.le))
    have u : N (j+1) (w (j+1) i) = N (j+1) (w (j+1) k) := (emit_name _ _ hj).symm.trans
      ((congrArg nameAt s).trans (emit_name _ _ hj))
    have v := (valid j hj i).trans (u.trans (valid j hj k).symm)
    have a : c j i = c j k := congrArg Prod.snd r
    have z : c (j+1) i = c (j+1) k := congrArg Prod.snd s
    exact Prod.ext (link j hj (Prod.ext t v)) (Prod.ext a z)
end
end PathPair

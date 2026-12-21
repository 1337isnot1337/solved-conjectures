import Conjectures.FastJLCircuit

/-! Relabeling and parallel applications preserve the circuit guarantees. -/
namespace FastJL
open Finset Equiv
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem en_relabel (e : I ≃ J) (x : V J) : en (fun i => x (e i)) = en x :=
  e.sum_comp (fun j => x j ^ 2)

theorem ip_relabel (e : I ≃ J) (x y : V J) :
    ip (fun i => x (e i)) (fun i => y (e i)) = ip x y :=
  e.sum_comp (fun j => x j * y j)

theorem ip_relabel' (e : I ≃ J) (x : V J) (y : V I) :
    ip (fun i => x (e i)) y = ip x (fun j => y (e.symm j)) := by
  simpa using ip_relabel e x (fun j => y (e.symm j))

theorem ip_prod (x y : V (I × J)) :
    ip x y = ∑ i, ip (fun j => x (i,j)) (fun j => y (i,j)) :=
  Fintype.sum_prod_type _

namespace Rotation

def rename (A : Rotation J) (e : I ≃ J) : Rotation I where
  act x i := A.act (fun j => x (e.symm j)) (e i)
  rev x i := A.rev (fun j => x (e.symm j)) (e i)
  cost := A.cost
  forward := (A.forward.before (Ops.reindex _)).after (Ops.reindex _)
  backward := (A.backward.before (Ops.reindex _)).after (Ops.reindex _)
  adj x y := by rw [ip_relabel',A.adj,ip_relabel']; rfl
  keep x := by rw [en_relabel,A.keep,en_relabel]
  back x := by rw [en_relabel,A.back,en_relabel]

def copies (A : Rotation J) (I : Type) [Fintype I] : Rotation (I × J) where
  act := par (fun _ => A.act)
  rev := par (fun _ => A.rev)
  cost := Fintype.card I * A.cost
  forward := Ops.par (fun _ => A.forward)
  backward := Ops.par (fun _ => A.backward)
  adj x y := by
    rw [ip_prod,ip_prod]
    exact sum_congr rfl fun i _ => A.adj (fun j => x (i,j)) (fun j => y (i,j))
  keep x := by
    rw [en_prod,en_prod]
    exact sum_congr rfl fun i _ => A.keep (fun j => x (i,j))
  back x := by
    rw [en_prod,en_prod]
    exact sum_congr rfl fun i _ => A.back (fun j => x (i,j))

def perm (e : Perm I) : Rotation I where
  act x i := x (e.symm i)
  rev x i := x (e i)
  cost := 0
  forward := Ops.reindex _
  backward := Ops.reindex _
  adj := ip_relabel' e.symm
  keep := en_relabel e.symm
  back := en_relabel e

end Rotation
end
end FastJL

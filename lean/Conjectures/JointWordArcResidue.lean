import Conjectures.JointWordTelescope

/-! Matching phases on an arc preserve the length residue at an
outside probe. Internal edges cancel and the two crossing terms agree
even if the edge leaving the other endpoint enters the arc. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {m N : ℕ} {R : Perm (Fin (N+1))} {x u y p t : Fin (N+1)}

variable {S : Set (Fin (N+1))} {f : Fin (N+1) → ZMod m}

theorem reads_congr {A B : Perm (Fin (N+1))} (m : ℕ)
    (he : A.SameCycle p t ↔ B.SameCycle p t) : reads m A p t = reads m B p t := by
  simp only [reads,he]

theorem edge_match (hr : LinkedOn R S) (hx : x ∈ S) (hu : u ∈ S)
    (hy : y ∉ S) (hp : p ∉ S)
    (hf : ∀ k ∈ S, R k ∈ S → f (R k) = f k + 1) :
    edgeSum f R (R * swap x y) p = edgeSum f R (R * swap u y) p := by
  apply sum_congr rfl
  intro k _
  by_cases hout : R k ∈ S
  · by_cases hk : k ∈ S
    · rw [hf k hk hout,add_comm (f k),sub_self,mul_zero,mul_zero]
    by_cases he : k = y
    · subst k
      rw [reads_congr m (moving_incoming hr hx hu hy hp)]
    have back (a) (ha : a ∈ S) :
        reads m (R * swap a y) p (R k) = reads m (R * swap a y) p k := by
      simpa only [mul_apply,swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hk).symm he]
        using reads_step m (R * swap a y) p k
    rw [back x hx,back u hu,reads_congr m (moving_probe hr hx hu hy hp hk)]
  rw [reads_congr m (moving_probe hr hx hu hy hp hout)]

theorem arc_residue (hr : LinkedOn R S) (hx : x ∈ S) (hu : u ∈ S)
    (hy : y ∉ S) (hp : p ∉ S)
    (hf : ∀ k ∈ S, R k ∈ S → f (R k) = f k + 1) (he : f x = f u) :
    (cycleLength (R * swap x y) p : ZMod m) = cycleLength (R * swap u y) p := by
  rw [one_crossing f R (ne_of_mem_of_not_mem hx hy),
    one_crossing f R (ne_of_mem_of_not_mem hu hy),edge_match hr hx hu hy hp hf,
    reads_congr m (moving_probe hr hx hu hy hp hy),
    reads_congr m (moving_incoming hr hx hu hy hp),he]


end
end FerayNonpower.Joint

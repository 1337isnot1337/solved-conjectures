import Conjectures.JointWordCircuitPhases
import Mathlib.Data.List.Rotate

/-! Return times and traces of a block viewed from any phase.
Going backwards reverses the circular list and inverts every letter. -/

namespace FerayNonpower.Joint.BlockCircuit

open Equiv FreeGroup
open scoped Classical
noncomputable section

variable {α J : Type} (b : J → List (α × Bool))
    (hp : ∀ j, 0 < (b j).length) (hr : ∀ j, IsCyclicallyReduced (b j))

theorem closes (p : Phase b) : ((circuit b hr).next ^ len b p) p = p := by
  obtain ⟨j,i⟩ := p
  change (step b ^ (b j).length) ⟨j,i⟩ = _
  rw [step_pow]
  exact congrArg (Sigma.mk j) (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))

theorem least (p : Phase b) (d : ℕ) (hd : 0 < d)
    (he : ((circuit b hr).next ^ d) p = p) : len b p ≤ d := by
  obtain ⟨j,i⟩ := p
  change (step b ^ d) ⟨j,i⟩ = ⟨j,i⟩ at he
  rw [step_pow] at he
  have hv : (i.val + d) % (b j).length = i.val :=
    congrArg (fun q : Phase b => q.2.val) he
  apply Nat.le_of_dvd hd
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' i.val
  change (i.val + d) % (b j).length = (i.val + 0) % (b j).length
  rw [hv, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

include hp in
theorem same_block (p q : Phase b) :
    (circuit b hr).next.SameCycle p q ↔ p.1 = q.1 := by
  constructor
  · have keep (r : Phase b) (k : ℕ) : ((step b ^ k) r).1 = r.1 := by
      obtain ⟨j,i⟩ := r
      rw [step_pow]
    rintro ⟨z,hz⟩
    change (step b ^ z) p = q at hz
    obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg z
    · rw [zpow_natCast] at hz
      exact (keep p k).symm.trans (congrArg Sigma.fst hz)
    · rw [zpow_neg,zpow_natCast,Perm.inv_eq_iff_eq] at hz
      exact (congrArg Sigma.fst hz).trans (keep q k)
  · intro h
    have he : (starts b hp hr).base p = (starts b hp hr).base q :=
      congrArg (start b hp) h
    exact ((starts b hp hr).inside p).symm.trans
      ((he.sameCycle _).trans ((starts b hp hr).inside q))

def reading (p : Phase b) := (b p.1).rotate p.2.val

theorem reading_length (p : Phase b) : (reading b p).length = len b p :=
  List.length_rotate _ _

theorem reading_root (p : Phase b) : SameRoot (mk (b p.1)) (mk (reading b p)) := by
  rw [reading, List.rotate_eq_drop_append_take p.2.isLt.le]
  simpa only [mul_mk, List.take_append_drop] using
    SameRoot.rotate (mk ((b p.1).take p.2.val)) (mk ((b p.1).drop p.2.val))

theorem forward_val (j : J) (i : Fin (b j).length) (k : ℕ) :
    (circuit b hr).forward ⟨j,i⟩ k =
      (b j)[(i.val + k) % (b j).length]'(Nat.mod_lt _ (Fin.pos i)) := by
  change letter b ((step b ^ k) ⟨j,i⟩) = _
  rw [step_pow]
  rfl

theorem forward_reading (p : Phase b) (k : ℕ) (hk : k < (reading b p).length) :
    (reading b p)[k] = (circuit b hr).forward p k := by
  obtain ⟨j,i⟩ := p
  simp only [reading, List.getElem_rotate, forward_val, Nat.add_comm k]

theorem backward_reading (p : Phase b) (k : ℕ) (hk : k < (invRev (reading b p)).length) :
    (invRev (reading b p))[k] = (circuit b hr).backward p k := by
  rw [invRev_length,reading_length] at hk
  have he : ((circuit b hr).next.symm ^ (k + 1)) p =
      ((circuit b hr).next ^ (len b p - 1 - k)) p := by
    rw [← Perm.inv_def, inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← pow_add,
      show k + 1 + (len b p - 1 - k) = len b p by omega, closes]
  simp only [invRev, List.getElem_reverse, List.getElem_map, List.length_map,
    forward_reading b hr, reading_length]
  rw [Circuits.backward, Circuits.back, ← Perm.mul_apply, ← pow_succ', he]
  rfl

end
end FerayNonpower.Joint.BlockCircuit

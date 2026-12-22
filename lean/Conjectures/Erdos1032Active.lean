import Conjectures.Erdos1032Branch

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table

variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m} {s : World k}

theorem output_pair (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (y : Fin H × Fin m) : output a w s f y = f.z ∨ output a w s f y = f.c := by
  unfold output
  split <;> simp

theorem flip_ne {f : Family} {x : Hue} (h : x = f.z ∨ x = f.c) :
    flipColor f x ≠ f.w ∧ flipColor f x ≠ x := by
  rcases h with rfl|rfl
  · rw [flipColor,ite_eq_left rfl]
    exact ⟨f.wc.symm,f.zc.symm⟩
  rw [flipColor,ite_eq_right f.zc.symm]
  exact ⟨f.zw,f.zc⟩

theorem live_ne (a : Address k H R m) (w : Width H m) (s : World k) (g : Gate k) :
    live a w s g ≠ ban g.1 (a.word s g.1.1.1) := by
  rcases g with ⟨⟨⟨f,_|(_|r)⟩,i⟩,x⟩
  · simp only [live,ban]
    exact (output_pair _ _ _ _ _).elim (fun e => e.symm ▸ f.zw) (fun e => e.symm ▸ f.wc.symm)
  · exact (f.zsecond _).symm
  simp only [live,ban]
  split
  · exact (flip_ne (output_pair _ _ _ _ _)).1
  exact f.wc

theorem live_top (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (v : Word k) :
    live a w s (pin f node 0 v) = if s.2.1.dest = f.1 then f.z else f.c := by
  change output a w s f (a.read (follow (restrictWord (Nat.zero_le k) v) (a.word s f))) = _
  rw [follow_root,output]; simp only [fires]

theorem live_bottom (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (v : Word k) :
    live a w s (pin f node (Fin.last k) v) = output a w s f (a.read v) := by
  change output a w s f (a.read (follow (restrictWord (le_refl k) v) (a.word s f))) = _
  rw [follow_last]

theorem live_path (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (v : Word k) (i : Fin k) :
    let y := live a w s (pin f (cut (v i)) i.castSucc v)
    y ≠ live a w s (pin f node i.castSucc v) ∧ y ≠ live a w s (pin f node i.succ v) := by
  let u := a.word s f
  let pre := output a w s f (a.read (follow (restrictWord i.isLt.le v) u))
  let post := output a w s f (a.read (follow (restrictWord (Nat.succ_le_of_lt i.isLt) v) u))
  let y := if agrees i.castSucc (v i) u then flipColor f pre else f.w
  change y ≠ pre ∧ y ≠ post
  unfold y
  split
  next h =>
    have step : pre = post := by
      unfold pre post
      rw [follow_step i v u (h i.isLt).symm]
    rw [← step,and_self]
    exact (flip_ne (output_pair _ _ _ _ _)).2
  have neq (x) : f.w ≠ output a w s f x := by
    unfold output
    split
    · exact f.zw.symm
    exact f.wc
  exact ⟨neq _,neq _⟩

end
end Erdos1032

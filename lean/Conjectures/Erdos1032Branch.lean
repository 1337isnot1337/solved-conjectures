import Conjectures.Erdos1032Target

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table
variable {k H R m : ℕ}

def batch (f : Family) (j : Job) (i : Fin (k+1)) : Batch k := ((f,j),i)

def restrictWord {j : ℕ} (h : j ≤ k) (v : Word k) : Word j :=
  fun i => v ⟨i.val,lt_of_lt_of_le i.isLt h⟩

def follow {j : ℕ} (x : Word j) (v : Word k) : Word k :=
  fun i => if t : i.val < j then x ⟨i.val,t⟩ else v i

def pin (f : Family) (j : Job) (i : Fin (k+1)) (v : Word k) : Gate k :=
  ⟨batch f j i,restrictWord (Nat.le_of_lt_succ i.isLt) v⟩

theorem follow_self {j : ℕ} (h : j ≤ k) (v : Word k) : follow (restrictWord h v) v = v := by
  funext i
  unfold follow
  split <;> rfl

theorem follow_root (v u : Word k) :
    follow (restrictWord (Nat.zero_le k) v) u = u := by
  funext i
  simp [follow]

theorem follow_last (v u : Word k) : follow (restrictWord (le_refl k) v) u = v := by
  funext i
  simp [follow,restrictWord,i.isLt]

theorem follow_step (i : Fin k) (v u : Word k) (same : v i = u i) :
    follow (restrictWord (Nat.le_of_lt i.isLt) v) u =
      follow (restrictWord (Nat.succ_le_of_lt i.isLt) v) u := by
  funext j
  simp only [follow,restrictWord]
  split_ifs with h t t
  · rfl
  · omega
  · have e : j = i := Fin.ext (by omega)
    subst j
    exact same.symm
  rfl

def agrees (i : Fin (k+1)) (r : Bool) (v : Word k) :=
  ∀ l : i.val < k, v ⟨i.val,l⟩ = r

def ban (b : Batch k) (v : Word k) : Hue :=
  let f := b.1.1
  match b.1.2 with
  | none => f.w
  | some none => f.z
  | some (some r) => if agrees b.2 r v then f.w else f.c

theorem ban_ne (b : Batch k) (v : Word k) : ban b v ≠ (kind b).2.2.2 := by
  rcases b with ⟨⟨f,_|(_|r)⟩,i⟩
  · exact f.zw.symm
  · exact f.zw
  simp only [ban,kind,shape]
  split
  · exact f.zw.symm
  exact f.zc.symm

def flipColor (f : Family) (x : Hue) := if x = f.z then f.c else f.z

def live (a : Address k H R m) (w : Width H m) (s : World k) (g : Gate k) : Hue :=
  let f := g.1.1.1
  let u := a.word s f
  let color := output a w s f (a.read (follow g.2 u))
  match g.1.1.2 with
  | none => color
  | some none => f.second s.2.1
  | some (some r) => if agrees g.1.2 r u then flipColor f color else f.w

end
end Erdos1032

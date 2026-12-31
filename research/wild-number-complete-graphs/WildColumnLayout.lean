import WildCircleAffine

/-!
# Single-column tests on three teams

Use eleven coordinates in each of three teams. A vector supplies
the reflection centre at home and an origin for each other team.
The translation between other teams matches equal offsets.
A new column may follow a different one on a single six-cycle.
-/

namespace WildExchange.Pairs
open Finset Cyclic

abbrev Vector3 := Block × Block × Block

def get (v : Vector3) (j : Layer) : Block :=
  if j.val = 0 then v.1 else if j.val = 1 then v.2.1 else v.2.2

def tab (f : Layer → Block) : Vector3 := (f 0,f 1,f 2)

@[simp] theorem at_tab (f : Layer → Block) (j) : get (tab f) j = f j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases h with rfl|rfl|rfl <;> rfl

def basic (j : Layer) (v : Vector3) : Point → Point
  | none => some (get v j,j)
  | some (i,k) =>
    if k = j then
      if i = get v j then none else some (reflect (get v j) i,j)
    else some (i-get v k+get v (2*j-k),2*j-k)

def switch (j l : Layer) (v : Vector3) (d : Block) : Point → Point
  | none => basic j v none
  | some (i,k) =>
    if i-get v k = d ∨ i-get v k = -d then basic l v (some (i,k))
    else basic j v (some (i,k))

private def entry (w i : ℕ) : ℕ := (w >>> (6*i)) % 64

/-- Six-bit entries in row order and the inverse table. The
unpacked rows are in the accompanying note, numbered from zero. -/
def template : Line where
  toFun
    | none => none
    | some (i,j) =>
      let n := entry 0x1448344709b68a55021330b3cd1a010078505f60975c3995d6 (3*i.val+j.val)
      some (⟨n%11,Nat.mod_lt _ (by decide)⟩,⟨n/11%3,Nat.mod_lt _ (by decide)⟩)
  invFun
    | none => none
    | some (i,j) =>
      let n := entry 0xe20b1446990870405e051f75644341349819570f28d79b24c (11*j.val+i.val)
      some (⟨n/3%11,Nat.mod_lt _ (by decide)⟩,⟨n%3,Nat.mod_lt _ (by decide)⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

abbrev Trial := Fin 5 × Vector3

def step (d : Fin 5) : Block := ⟨d.val+1,by omega⟩

/-- The two directions on the adjacent teams, or an unchanged column. -/
inductive Kind
  | forward
  | backward
  | plain

def partner (r : Kind) (j : Layer) (t : Trial) : Point → Point :=
  match r with
  | .forward => switch j (j+1) t.2 (step t.1)
  | .backward => switch (j+1) j t.2 (step t.1)
  | .plain => basic j t.2

def miss (r : Kind) (j : Layer) (t : Trial) := mapTest template (partner r j t)

def rate : Kind → Layer → ℕ
  | .forward, j => if j = 0 then 182 else if j = 1 then 232 else 187
  | .backward, j => if j = 0 then 102 else if j = 1 then 299 else 190
  | .plain, j => if j = 2 then 55 else 0

end WildExchange.Pairs

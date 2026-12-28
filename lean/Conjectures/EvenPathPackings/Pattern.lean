import Mathlib.Data.Fintype.Basic

/-!
# The case analysis of Proposition 4

Three links `p⁰, p¹, p²` are described by the set `J` of positions where they agree and the set `S`
of positions with heavy vertices. A vertex is a pair `(i, j)`: position `j` on link `i`. For each of
the values `2 * k = 4, 6, 8` a short list of paths contradicts one of the rules (P0), (P1), (P2).
-/

namespace EvenPathPackings

/-- The representative of the vertex `(i, j)`: if the links agree at `j`, link `0` is used. -/
def nrm (J : ℕ → Bool) (c : Fin 3 × ℕ) : Fin 3 × ℕ := if J c.2 then (0, c.2) else c

/-- Consecutive positions on one link, up to the identifications given by `J`. -/
def stepOk (J : ℕ → Bool) (c d : Fin 3 × ℕ) : Bool :=
  (c.2 + 1 == d.2 || d.2 + 1 == c.2) && (c.1 == d.1 || J c.2 || J d.2)

/-- Checks that a list of vertices is the vertex list of a path. -/
def pathOk (n : ℕ) (J : ℕ → Bool) (l : List (Fin 3 × ℕ)) : Bool :=
  decide (l.IsChain fun c d => stepOk J c d = true) && decide (l.map (nrm J)).Nodup &&
    l.all fun c => decide (c.2 < n)

/-- Checks that a path violates one of the rules (P0), (P1), (P2) for paths of length `n`. -/
def ruleOk (n : ℕ) (S : ℕ → Bool) (l : List (Fin 3 × ℕ)) : Bool :=
  match l.head?, l.getLast? with
  | some a, some b =>
    (l.length == n + 1 && !S a.2 && !S b.2) || (l.length == n && S a.2 && !S b.2) ||
      (l.length + 1 == n && S a.2 && S b.2)
  | _, _ => false

/-- The function on `ℕ` with the given values, and `false` elsewhere. -/
def ofList (l : List Bool) (j : ℕ) : Bool := l.getD j false

/-- The paths used for `2 * k = 4`. -/
def paths4 : List (List (Fin 3 × ℕ)) :=
  [[(0,0),(0,1),(0,2)], [(0,1),(0,0),(1,1),(1,2)], [(0,2),(0,1),(0,0),(1,1),(1,2)]]

/-- The paths used for `2 * k = 6`. -/
def paths6 : List (List (Fin 3 × ℕ)) :=
  [[(0,0),(0,1),(0,2),(0,3),(0,4)],
   [(0,1),(0,0),(1,1),(1,2),(1,3),(1,4)],
   [(0,2),(0,1),(0,0),(1,1),(1,2)],
   [(0,2),(0,1),(0,0),(1,1),(1,2),(1,3)], [(1,3),(1,2),(1,1),(0,0),(0,1),(0,2)],
   [(0,3),(0,2),(0,1),(0,0),(1,1),(1,2),(1,3)],
   [(0,5),(0,4),(0,3),(0,2),(1,3),(1,4)],
   [(0,4),(0,3),(0,2),(1,3),(1,4),(0,5),(2,4)]]

/-- The paths used for `2 * k = 8`. -/
def paths8 : List (List (Fin 3 × ℕ)) :=
  [[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)],
   [(0,1),(0,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)],
   [(0,2),(0,1),(0,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)],
   [(0,2),(0,1),(0,0),(1,1),(1,2),(1,3),(1,4)],
   [(0,2),(0,1),(0,0),(1,1),(1,2),(0,3),(2,2)],
   [(0,4),(0,3),(0,2),(0,1),(0,0),(1,1),(1,2),(1,3),(1,4)],
   [(0,3),(0,2),(1,3),(1,4),(1,5),(1,6),(1,7)],
   [(0,3),(0,4),(0,5),(1,4),(1,3),(0,2),(0,1),(0,0),(1,1)],
   [(0,7),(0,6),(0,5),(0,4),(1,5),(1,6),(1,7)],
   [(2,5),(2,6),(0,7),(1,6),(1,5),(0,4),(0,5),(0,6)],
   [(0,5),(0,6),(0,7),(1,6),(1,5),(0,4),(0,3),(0,2),(0,1)],
   [(0,6),(0,5),(0,4),(0,3),(0,2),(1,3),(1,4),(1,5),(1,6)]]

/-- Checks that `J` is contained in `S` and contains no two consecutive positions. -/
def patOk (n : ℕ) (J S : ℕ → Bool) : Bool :=
  (List.range n).all fun j => (!J j || S j) && !(J j && J (j + 1))

theorem pattern4 : ∀ j1 j2 j3 s1 s2 : Bool,
    let J := ofList [true, j1, j2, j3]
    let S := ofList [true, s1, s2, true]
    patOk 4 J S = true → (paths4.any fun l => pathOk 4 J l && ruleOk 4 S l) = true := by
  decide +kernel

theorem pattern6 : ∀ j1 j2 j3 j4 j5 s1 s2 s3 s4 : Bool,
    let J := ofList [true, j1, j2, j3, j4, j5]
    let S := ofList [true, s1, s2, s3, s4, true]
    patOk 6 J S = true → (paths6.any fun l => pathOk 6 J l && ruleOk 6 S l) = true := by
  decide +kernel

theorem pattern8 : ∀ j1 j2 j3 j4 j5 j6 j7 s1 s2 s3 s4 s5 s6 : Bool,
    let J := ofList [true, j1, j2, j3, j4, j5, j6, j7]
    let S := ofList [true, s1, s2, s3, s4, s5, s6, true]
    patOk 8 J S = true → (paths8.any fun l => pathOk 8 J l && ruleOk 8 S l) = true := by
  decide +kernel

end EvenPathPackings

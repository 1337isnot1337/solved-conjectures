import WildTightBraid

/-!
# How a third tight colour can act on a square

An edge is preserved by a third colour when their partner maps
commute at its endpoints. In each of the two directions on a square,
at most one edge can fail. If one direction fails then so does the other.
-/

namespace WildFour.Factorization.Rooted.Design.Tight

variable {V : Type*} {a b c : V → V} {x : V}

theorem Pair.flip (ab : Pair a b) : Pair b a :=
  ⟨⟨ab.right,ab.left,ab.right_ne,ab.left_ne,fun x => (ab.diff x).symm⟩,
    fun x ne => (ab.braid x (Ne.symm ne)).symm⟩

/-- If the third colour joins two corners of a square, it must take
both diagonals. -/
theorem diagonal (ab : Pair a b) (ac : Pair a c) (bc : Pair b c)
    (sq : a (b x) = b (a x)) (diag : c x = a (b x)) : c (a x) = b x := by
  by_contra no
  have A := ab.left
  have B := ab.right
  have C := ac.right
  have h := ac.braid x (by grind)
  have k := bc.braid x (by grind)
  have bad := ab.diff (c (a x))
  grind

/-- When one edge fails, the opposite edge is preserved. -/
theorem opposite (ab : Pair a b) (ac : Single a c) (bc : Pair b c)
    (sq : a (b x) = b (a x)) (bad : a (c x) ≠ c (a x)) :
    a (c (b x)) = c (a (b x)) := by
  by_contra other
  have A := ab.left
  have B := ab.right
  have C := ac.right
  have nd : c x ≠ a (b x) := by
    intro h
    have := diagonal ab ac.toPair bc sq h
    grind
  have nd' : c (a x) ≠ b x := by
    intro h
    have diag := diagonal (x := a x) ab ac.toPair bc (by grind) (by grind)
    grind
  have d := ab.diff x
  have e := bc.diff x
  have f := bc.diff (a x)
  have g := ab.right_ne x
  rcases ac.orbit x (b x) bad other with h|h|h|h|h|h <;> grind

/-- If only one edge failed on the square, the other colour and
the third colour would share an edge. -/
theorem adjacent (ab : Pair a b) (ac : Single a c) (bc : Pair b c)
    (sq : a (b x) = b (a x)) (bad : a (c x) ≠ c (a x))
    (good : b (c x) = c (b x)) : b (c (a x)) ≠ c (b (a x)) := by
  intro other
  have A := ab.left
  have B := ab.right
  have h := opposite ab ac bc sq bad
  have k := ac.braid x bad
  have l := ab.braid (c x) (by grind)
  have d := bc.diff (a (c x))
  grind

end WildFour.Factorization.Rooted.Design.Tight

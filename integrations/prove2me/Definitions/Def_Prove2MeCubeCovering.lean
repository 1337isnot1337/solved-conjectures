import Mathlib

namespace Prove2MeCubeCovering

abbrev Point (d : ℕ) := Fin d → ℝ

def cube {d : ℕ} (a : Point d) (s : ℝ) : Set (Point d) :=
  Set.Icc a (fun i => a i + s)

end Prove2MeCubeCovering

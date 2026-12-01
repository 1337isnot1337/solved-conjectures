import Mathlib

namespace Prove2MeDukesRevstack

def revstack : ℕ → List ℕ → List ℕ
  | 0, w => w
  | _k+1, [] => []
  | k+1, x::xs =>
    let w := x::xs
    let maximum := xs.foldl max x
    let left := w.takeWhile (· ≠ maximum)
    let right := (w.dropWhile (· ≠ maximum)).drop 1
    revstack k right ++ revstack k left ++ [maximum]

def descents (w : List ℕ) : ℕ := (w.zip w.tail).countP (fun (x,y) => x>y)

noncomputable def revPoly (n : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ π : Equiv.Perm (Fin n),
    let w := List.ofFn (fun i => (π i).val)
    if ((revstack n)^[n-2]) w=List.range n then Polynomial.X^(1+descents w) else 0

end Prove2MeDukesRevstack

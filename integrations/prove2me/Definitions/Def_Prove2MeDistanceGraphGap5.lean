import Mathlib

namespace Prove2MeDistanceGraphGap5

noncomputable def upperDensity (A : Set ℤ) : ℝ := by
  classical
  exact Filter.limsup (fun n : ℕ =>
    (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (· ∈ A)).card : ℝ) / (2*(n : ℝ)+1))
    Filter.atTop

def Avoids (k s : ℕ) (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ d ∈ ({1,k,k+s} : Finset ℕ), x+(d : ℤ) ∉ A

noncomputable def packing (k s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ A : Set ℤ, Avoids k s A ∧ upperDensity A = r}

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

noncomputable def circle (k s : ℕ) : ℝ :=
  sSup ((fun t : ℝ => min (phaseDistance t)
    (min (phaseDistance ((k : ℝ)*t)) (phaseDistance (((k+s : ℕ) : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)
noncomputable def densityFormula (k : ℕ) : ℝ :=
  match k with
  | 2 => 1/3
  | 3 => 4/11
  | 4 => 2/5
  | 5 => 1/3
  | 7 => 3/8
  | 12 => 5/13
  | _ => match k % 7 with
    | 0 => let p : ℝ := ((k : ℝ)+6); (3*p-4)/(7*p)
    | 1 => 3/7
    | 2 => let p : ℝ := ((k : ℝ)+6); (3*p-3)/(7*p)
    | 3 => let p : ℝ := (2*(k : ℝ)+5); (3*p-5)/(7*p)
    | 4 => let p : ℝ := ((k : ℝ)+6); (3*p-2)/(7*p)
    | 5 => let p : ℝ := ((k : ℝ)+6); (3*p-5)/(7*p)
    | _ => let p : ℝ := ((k : ℝ)+6); (3*p-1)/(7*p)

end Prove2MeDistanceGraphGap5

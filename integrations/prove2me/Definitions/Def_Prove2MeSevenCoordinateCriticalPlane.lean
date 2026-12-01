import Mathlib

namespace Prove2MeSevenCoordinateCriticalPlane

open scoped BigOperators

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

noncomputable def loneliness (D : List ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf {y : ℝ | ∃ d ∈ D, y=phaseDistance ((d : ℝ)*t)}) ''
    Set.Icc (0 : ℝ) 1)

def Primitive (k : ℕ) (D : List ℕ) : Prop :=
  D.length=k ∧ D.Nodup ∧ (∀ d ∈ D, 0 < d) ∧ D.foldr Nat.gcd 0=1

def NearTight (k : ℕ) (D : List ℕ) : Prop :=
  loneliness D < 1/(k : ℝ)

def ContainsDilation (W D : List ℕ) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∀ w ∈ W, ∃ d ∈ D, (d : ℝ)=r*(w : ℝ)

def TwoParameterForm (D : List ℕ) : Prop :=
  ∃ s t : ℤ,
    D.Perm ([s,t,s+t,2*s+t,3*s+t,3*s+2*t].map Int.natAbs)

def cliqueFamily (k s : ℕ) : List ℕ :=
  (k*s) :: List.range' 1 (k-1)

def embedding (w z : Fin 7 → ℤ) (s t : ℝ) : Fin 7 → ℝ :=
  fun i => s*(w i : ℝ)+t*(z i : ℝ)

def plane (w z : Fin 7 → ℤ) : Set (Fin 7 → ℝ) :=
  {x | ∃ s t : ℝ, embedding w z s t=x}

def Independent (w z : Fin 7 → ℤ) : Prop :=
  ∀ s t : ℝ, embedding w z s t=0 → s=0 ∧ t=0

noncomputable def planeLoneliness (w z : Fin 7 → ℤ) : ℝ :=
  sSup {r | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    r=sInf (Set.range (fun i : Fin 7 => phaseDistance (embedding w z s t i)))}

def canonical (e : Equiv.Perm (Fin 7)) (sign : Fin 7 → Bool) : Set (Fin 7 → ℝ) :=
  {x | ∃ s t : ℝ, ∀ i : Fin 7,
    x (e i)=(if sign i then -1 else 1)*(if i.val<6 then ((i.val+1 : ℕ) : ℝ)*s else t)}

end Prove2MeSevenCoordinateCriticalPlane

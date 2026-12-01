import Mathlib

namespace Prove2MeElevenThroughFourteenTightness

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

def Speeds {k : ℕ} (v : Fin k → ℕ) : Prop :=
  StrictMono v ∧ ∀ i, 0 < v i

noncomputable def loneliness {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range (fun i : Fin k => phaseDistance ((v i : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)

def Primitive {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∀ d : ℕ, (∀ i, d ∣ v i) → d=1

def Consecutive {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∀ i, v i=i.val+1

def Listed {k : ℕ} (v : Fin k → ℕ) : Prop :=
  Consecutive v ∨ k=13 ∧ ∀ i, v i=(if i.val<11 then i.val+1 else if i.val=11 then 13 else 24)

end Prove2MeElevenThroughFourteenTightness

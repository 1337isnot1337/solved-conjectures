import Mathlib

namespace Prove2MeLonelinessHyperplane

open scoped BigOperators

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

def PrimitiveNormal {k : ℕ} (m : Fin k → ℤ) : Prop :=
  (∃ i, m i≠0) ∧ ∀ d : ℕ, (∀ i, d ∣ (m i).natAbs) → d=1

def Admissible {k : ℕ} (m : Fin k → ℤ) : Prop :=
  ∃ x : Fin k → ℝ, Function.Injective x ∧
    (∀ i, 0<x i) ∧ ∑ i, (m i : ℝ)*x i = 0

noncomputable def box {k : ℕ} (m : Fin k → ℤ) (N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact ((Finset.univ.pi (fun _ : Fin k => Finset.Icc 1 N)).image
    (fun v i => v i (Finset.mem_univ i))).filter
      (fun v => Function.Injective v ∧ ∑ i, m i*(v i : ℤ)=0)

noncomputable def shifted {k : ℕ} (v : Fin k → ℕ) (s : Fin k → ℝ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range fun i => phaseDistance (s i+(v i : ℝ)*t))) ''
    Set.Icc (0 : ℝ) 1)

noncomputable def upper {k : ℕ} (m : Fin k → ℤ) (s : Fin k → ℝ) : ℝ :=
  1/2-phaseDistance (∑ i, (m i : ℝ)*(1/2-s i)) /
    (∑ i, ((m i).natAbs : ℝ))

noncomputable def failureFraction {k : ℕ} (m : Fin k → ℤ) (N : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact (((box m N).filter (fun v =>
    ε ≤ sSup (Set.range fun s : Fin k → ℝ => upper m s-shifted v s))).card : ℝ) /
      ((box m N).card : ℝ)

end Prove2MeLonelinessHyperplane

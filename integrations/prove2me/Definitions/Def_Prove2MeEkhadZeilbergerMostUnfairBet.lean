import Mathlib

namespace Prove2MeEkhadZeilbergerMostUnfairBet

abbrev Word (q k : ℕ) := Fin k → Fin q

def OccursAt {q k n : ℕ} (A : Word q k) (T : Word q n) (t : ℕ) : Prop :=
  ∀ i : Fin k, ∃ j : Fin n, j.val=t+i.val ∧ T j=A i

noncomputable def count {q k n : ℕ} (A : Word q k) (T : Word q n) : ℕ := by
  classical
  exact (Finset.range (n+1-k)).filter (OccursAt A T) |>.card

noncomputable def winProbability {q k : ℕ} (A B : Word q k) (n : ℕ) : ℝ :=
  (Set.ncard {T : Word q n | count B T < count A T} : ℝ)/(q : ℝ)^n

noncomputable def gap {q k : ℕ} (A B : Word q k) (n : ℕ) : ℝ :=
  winProbability A B n-winProbability B A n

noncomputable def optimum (q k : ℕ) : ℝ :=
  (q : ℝ)^((k : ℝ)/2)/(2*Real.sqrt Real.pi) *
    ∑ d ∈ Finset.Ico 1 k, ((q : ℝ)^d)⁻¹

def Maximizer {q k : ℕ} (A B : Word q k) : Prop :=
  ∃ a b : Fin q, a ≠ b ∧ (∀ i, B i=a) ∧
    ((∀ i : Fin k, A i=if i.val=0 then b else a) ∨
      (∀ i : Fin k, A i=if i.val+1=k then b else a))

end Prove2MeEkhadZeilbergerMostUnfairBet

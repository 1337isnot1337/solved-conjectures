import Conjectures.PathPairAverage

namespace PathPair.Price
open Real PCF Finset
open scoped Classical
noncomputable section

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {H : X → Y → ℝ} {r : ℕ} {δ : ℝ}

/-- After exposing the entrance lists, count every exit list that
fails for any nonexceptional entrance. This suffices simultaneously
for every matching. -/
def expires (H : X → Y → ℝ) (δ : ℝ) (L : V → Fin r → X) (v : Fin r → Y) :=
  ∃ a ∈ univ, ¬rare H δ (L a) ∧ crowded H δ (L a) v

def outliers {A : Type} (E : A → Prop) (L : V → A) :=
  univ.filter fun i => E (L i)

def tail (δ : ℝ) (r n : ℕ) := (2:ℝ)^n * exp (-(ν δ)*r*δ*n)

theorem outlier_bound [DecidableEq V] {A : Type} [Fintype A] [Nonempty A]
    (E : A → Prop) (h : prob E ≤ exp (-(ν δ)*r)) :
    prob (fun L : V → A => δ * Fintype.card V < ((outliers E L).card:ℝ)) ≤
      tail δ r (Fintype.card V) := by
  have hν : 0 ≤ ν δ := by unfold ν; positivity
  have a := many (V:=V) (s:=δ*Fintype.card V) (b:=ν δ*r) (by positivity) E
    (by simpa only [neg_mul] using h)
  simpa only [outliers,tail,neg_mul,mul_assoc] using a

theorem prob_expires [Nonempty Y] (L : V → Fin r → X)
    (hrow : (Fintype.card V : ℝ)*2^r * exp (-(ν δ)*δ*r*r) ≤ exp (-(ν δ)*r)) :
    prob (expires H δ L) ≤ exp (-(ν δ)*r) := by
  let E (a : V) (v : Fin r → Y) := ¬rare H δ (L a) ∧ crowded H δ (L a) v
  have bound (a : V) (_ : a ∈ univ) :
      prob (E a) ≤ 2^r * exp (-(ν δ)*δ*r*r) := by
    by_cases he : rare H δ (L a)
    · have eq : prob (E a) = 0 := by simp [prob,E,he,avg_const]
      rw [eq]; positivity
    exact (prob_mono (fun _ h => h.2)).trans (prob_crowded (L a) he)
  refine (prob_exists univ E).trans ((sum_le_sum bound).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc]
  exact hrow

end
end PathPair.Price

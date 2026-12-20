import Conjectures.UlamMomentBudget
import Conjectures.UlamMomentGive
import Conjectures.UlamMomentSurvive

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

open PCF

def Affordable (A : Link n) (R : Fin K → Fin n → Link n) (r d : ℕ) : Prop :=
  ∃ u₀ v₀ u v γ β, Budget A R r u₀ v₀ u v γ β ∧
    let U := (n:ℝ)^(2*K)*u₀*∏ i, u i
    let V := (n:ℝ)^K*v₀*∏ i, v i
    let W := U*γ
    H₁ r U V W β ≤ 4 ∧ ∀ i, 4*(K:ℝ)^2*d *
      (4^K*H₀ r U V W/(rows (R i)).card) ≤ (1/2:ℝ)^2

theorem collect (bound : MomentBound) (hn : 0 < n) (A : Fin n → Link n)
    (R : Fin K → Fin n → Link n) (U : Finset (Fin n)) (m : Fin n → ℕ)
    (h : ∀ y ∈ U, Affordable (A y) R (m y) U.card) :
    ∃ ω, ∃ D ⊆ U, ∃ f, Consistent (fun y => Witness (A y) R (m y) ω) D f ∧
      (1/2:ℝ)^2*(∑ y ∈ U, (m y:ℝ)) ≤ 4*(4^K*4)*(∑ y ∈ D, (m y:ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let T (ω : Alignment n K) (y : Fin n) :=
    Total (live (r:=m y) (A y)) (localFactor R ω)
  let Z (ω : Alignment n K) (y : Fin n) :=
    Marginal (live (r:=m y) (A y)) (localFactor R ω)
  have stats (y : Fin n) (hy : y ∈ U) :
      1/2 ≤ avg (fun ω => T ω y) ∧ avg (fun ω => T ω y ^ 2) ≤ 4^K*4 ∧
      ∀ i, 4*(K:ℝ)^2*U.card * avg (fun ω => ∑ x, Z ω y i x ^ 2) ≤ (1/2:ℝ)^2 := by
    obtain ⟨u₀,v₀,u,v,γ,β,b,h₁,h₀⟩ := h y hy
    obtain ⟨l,t,z⟩ := bound b
    exact ⟨l,t.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),fun i =>
      (mul_le_mul_of_nonneg_left (z i) (by positivity)).trans (h₀ i)⟩
  refine survive (c:=1/2) (C:=4^K*4) (by norm_num) (by positivity) U (fun y => m y)
    (fun _ _ => Nat.cast_nonneg _) (fun ω y => Witness (A y) R (m y) ω) T Z
    (fun y hy => (stats _ hy).1) (fun y hy => (stats _ hy).2.1) ?_
    (fun ω y _ => witness_give (A y) R (m y) ω)
  intro y hy i
  rw [Fintype.card_fin]
  exact (stats _ hy).2.2 i

end
end Ulam.Moment

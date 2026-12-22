import Conjectures.UlamMomentRaw
import Conjectures.UlamMomentProduct

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ}

structure Limits (M : Link n) (u v : ℝ) : Prop where
  live : M.Nonempty
  edge : (M.card:ℝ)⁻¹ ≤ u
  left : ∀ x, ((M.filter fun e => e.1 = x).card:ℝ) ≤ v*M.card
  right : ∀ x, ((M.filter fun e => e.2 = x).card:ℝ) ≤ v*M.card

structure Budget (A : Link n) (R : Fin K → Fin n → Link n) (r : ℕ)
    (u₀ v₀ : ℝ) (u v : Fin K → ℝ) (γ β : ℝ) : Prop where
  pos : 0 < n
  fit : 8*r^2 ≤ n
  initial : Limits A u₀ v₀
  small : 4*((K:ℝ)+1)*r^2*v₀ ≤ 1
  active : ∀ i, (rows (R i)).Nonempty
  regular : ∀ i x, x ∈ rows (R i) → Limits (R i x) (u i) (v i)
  sparse : ∀ i, 4*((K:ℝ)+1)*r^2*v i ≤ 1
  gain : 0 ≤ γ
  unit : γ ≤ 1
  rate : 0 ≤ β
  cross : ∃ i, ∀ x ∈ rows (R i), ((R i x).card:ℝ)*(v i)^2 ≤ γ^3
  rare : ∃ i, ∀ e, (((rows (R i)).filter fun x => e ∈ R i x).card:ℝ) ≤
    β*(rows (R i)).card

def weight (U V W : ℝ) (p : Pattern r) :=
  U^copies p * V^singles p * W^crosses p

def H₀ (r : ℕ) (U V W : ℝ) :=
  ∑ p ∈ univ.filter (Proper (r:=r)), weight U V W p

def H₁ (r : ℕ) (U V W β : ℝ) :=
  ∑ p ∈ univ.filter (Proper (r:=r)), (if 0 < copies p ∧ crosses p = 0 then β else 1)*weight U V W p

def MomentBound : Prop :=
  ∀ {n r K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}
    {u₀ v₀ : ℝ} {u v : Fin K → ℝ} {γ β : ℝ},
    Budget A R r u₀ v₀ u v γ β →
    let U := (n:ℝ)^(2*K)*u₀*∏ i, u i
    let V := (n:ℝ)^K*v₀*∏ i, v i
    let W := U*γ
    let T := fun ω => Total (live (r:=r) A) (localFactor R ω)
    let Z := fun ω => Marginal (live (r:=r) A) (localFactor R ω)
    1/2 ≤ avg T ∧ avg (fun ω => T ω ^ 2) ≤ 4^K * H₁ r U V W β ∧
    ∀ i, avg (fun ω => ∑ x, Z ω i x ^ 2) ≤ 4^K * H₀ r U V W / (rows (R i)).card

end
end Ulam.Moment

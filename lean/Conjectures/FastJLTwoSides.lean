import Conjectures.FastJLNested

/-!
Test the first direction against the unmodified output of the second.
Test the reverse direction against vectors starting halfway through
the first side. Only the two midpoint supports remain.
-/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {s k r m : ℕ} {θ ρ : ℝ} {S T : Finset (FastJL.V I)}

abbrev PairDice (I : Type) (m : ℕ) := Dice I m × Dice I m
def toll (m : ℕ) (θ ρ : ℝ) := 2*(sideCost m*(θ+ρ))
def bothCost (m : ℕ) := 4*sideCost m*(2*sideCost m+1)
def penalty (N k r m : ℕ) (ρ : ℝ) :=
  2 * (exp (2*budget N k) * (sideCost m * leak r ρ))

theorem toll_nn (m : ℕ) (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ) : 0 ≤ toll m θ ρ := by
  have h : 0 ≤ sideCost m := by linarith [side_ge m]
  unfold toll
  positivity
theorem both_ge (m : ℕ) : 1 ≤ bothCost m := by
  unfold bothCost
  nlinarith [side_ge m]

namespace Layer
variable (L : Layer I r ρ)

def PairTest (s k m : ℕ) (P Q U V : Rotation I) (θ η : ℝ) (w : PairDice I m) :=
  Aligned s (L.middle m U w.1) (L.middle m V w.2) θ →
    Aligned k (L.whole m P U w.1) (L.whole m Q V w.2) η

theorem assemble (hS : Net k S) (hT : Net s T) (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ)
    (P Q U V : Rotation I) (w : PairDice I m)
    (h₁ : ∀ x ∈ S, ∀ y ∈ S, L.Side s m P U x ((L.whole m Q V w.2).act y) (toll m θ ρ) w.1)
    (h₂ : ∀ y ∈ S, ∀ z ∈ T, L.Side s m Q V y ((L.middle m U w.1).act z) θ w.2) :
    L.PairTest s k m P Q U V θ (bothCost m*(θ+ρ)) w := by
  intro h
  have hh : 0 ≤ sideCost m := by linarith [side_ge m]
  have ht := toll_nn m hθ hρ
  have h₃ (y : FastJL.V I) (hy : y ∈ S) : Pays (L.middle m U w.1) s
      ((L.whole m Q V w.2).act y) (toll m θ ρ) := by
    refine hT.pays (by positivity) ?_
    intro z hz
    rw [Test,ip_comm]
    apply h₂ y hy z hz
    intro x hx
    rw [Test,ip_comm]
    exact h z x (hT.ball z hz) hx
  have h₄ (x : FastJL.V I) (hx : x ∈ S) (y : FastJL.V I) (hy : y ∈ S) :=
    h₁ x hx y hy (h₃ y hy)
  intro x y hx hy
  refine (hS.both (P:=L.whole m P U w.1) (Q:=L.whole m Q V w.2)
    (r:=sideCost m*(toll m θ ρ+ρ)) (by positivity) h₄ x y hx hy).trans ?_
  unfold toll bothCost
  nlinarith [mul_nonneg hh hθ]

attribute [local irreducible] whole middle Side PairTest

theorem pay_both (hr : 0 < r) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hm : ρ^m*√(r:ℝ) ≤ ρ*denom s) (hk : 0 < k) (hs : s ≤ k)
    (hi : k ≤ Fintype.card I) (P Q U V : Rotation I) :
    risk (L.PairTest s k m P Q U V θ (bothCost m*(θ+ρ))) ≤
      penalty (Fintype.card I) k r m ρ := by
  obtain ⟨S,hS⟩ := exist_net hk hi
  obtain ⟨T,hT⟩ := net_all (hs.trans hi)
  have hh : 0 ≤ sideCost m * leak r ρ :=
    mul_nonneg (by linarith [side_ge m]) (leak_pos _ _).le
  let F (x y : FastJL.V I) (w : PairDice I m) :=
    L.Side s m P U x ((L.whole m Q V w.2).act y) (toll m θ ρ) w.1
  let G (y z : FastJL.V I) (w : PairDice I m) :=
    L.Side s m Q V y ((L.middle m U w.1).act z) θ w.2
  have h₁ (x : FastJL.V I) (hx : x ∈ S) (y : FastJL.V I) (hy : y ∈ S) :
      risk (F x y) ≤ sideCost m * leak r ρ :=
    risk.prod' (fun a b => F x y (a,b)) fun b =>
      L.side hr hρ (toll_nn m hθ hρ) hm P U (hS.ball x hx).2
        (((L.whole m Q V b).lengths y).le.trans (hS.ball y hy).2)
  have h₂ (y : FastJL.V I) (hy : y ∈ S) (z : FastJL.V I) (hz : z ∈ T) :
      risk (G y z) ≤ sideCost m * leak r ρ :=
    risk.prod (fun a b => G y z (a,b)) fun a =>
      L.side hr hρ hθ hm Q V (hS.ball y hy).2
        (((L.middle m U a).lengths z).le.trans (hT.ball z hz).2)
  have h₃ := risk.two_nets hS.size hS.size hh F h₁
  have h₄ := risk.two_nets hS.size (hT.size.trans (exp_le_exp.mpr
    (budget_mono hs hk hi))) hh G h₂
  rw [penalty,two_mul (exp _ * _)]
  exact risk.slant (risk.both h₃ h₄) (fun w h => L.assemble hS hT hθ hρ P Q U V w h.1 h.2)

end Layer
end
end FastJL

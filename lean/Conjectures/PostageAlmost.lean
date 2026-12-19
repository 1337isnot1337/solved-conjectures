import Conjectures.PostageConvergence
import Conjectures.PostageRepair

namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

variable {b M P t s : ℕ}

/-- Most blocks have already been filled by a family of sets of stamps.
The budget for exceptional blocks is expressed as an h-th power. -/
def Almost (pos : Bool) (h n k Q b l : ℕ) :=
  ∃ (A : Finset ℤ) (T : Finset ℕ) (P : ℕ), Allowed pos A ∧
    Q*A.card ≤ (Q+2)*k*b*l ∧ T.card ≤ (k/Q*b)^h ∧
    l^h ≤ P ∧ P ≤ 2*l^h ∧
    ∀ m : ℕ, m ≤ n*(b*l)^h → m/P ∉ T → Rep A h m

theorem Almost.fill (hh : 0 < h) (hq : 0 < Q) (hk : Q ≤ k)
    (hb : 0 < b) (hl : 0 < u) (hu : (k/Q*b)^h ≤ u)
    (ha : Almost pos h n k Q b u) :
    Q * F pos h (n*(b*u)^h) ≤ (Q+2*h+4)*k*(b*u) := by
  obtain ⟨A,T,P,hA,hA',ht,hp,hp',hc⟩ := ha
  let a := k/Q*b
  have hqk : Q*a ≤ k*b := by
    rw [show a = k/Q*b by rfl,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le k Q)
  have hpos : 0 < a := mul_pos (Nat.div_pos hk hq) hb
  have ht' : T.card*P ≤ (2*a*u)^h := by
    rw [mul_pow,mul_pow]
    calc
      _ ≤ a^h * (2*u^h) := Nat.mul_le_mul ht hp'
      _ ≤ a^h * (2^h*u^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow hh.ne' _))
      _ = _ := by ring
  have hf := repair_bound hh (by positivity) ((pow_pos hl h).trans_le hp) ht' hA hc
  have hx : Q*T.card ≤ k*b*u := by
    have h₁ : T.card ≤ a*u := (ht.trans hu).trans (Nat.le_mul_of_pos_left _ hpos)
    exact (Nat.mul_le_mul_left Q h₁).trans
      (by rw [← mul_assoc];exact Nat.mul_le_mul_right u hqk)
  have hz : Q*(h*(2*a*u)) ≤ (2*h)*k*(b*u) := by
    calc
      _ = 2*h*u*(Q*a) := by ring
      _ ≤ 2*h*u*(k*b) := Nat.mul_le_mul_left _ hqk
      _ = _ := by ring
  apply le_trans (Nat.mul_le_mul_left Q hf)
  rw [mul_add,mul_add]
  nlinarith [Nat.zero_le (k*b*u)]

def Near (pos : Bool) (h n k Q : ℕ) :=
  ∃ b D d : ℕ, 0 < b ∧ 0 < D ∧ 0 < d ∧
    ∀ᶠ u in atTop, Almost pos h n k Q b (scale D d u)

theorem Near.boost (hh : 0 < h) (hq : 0 < Q) (hk : Q ≤ k) (ha : Near pos h n k Q) :
    Boost pos h n k Q := by
  obtain ⟨b,D,d,hb,hD,hd,hu⟩ := ha
  refine ⟨b*D,d,mul_pos hb hD,hd,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0,eventually_ge_atTop ((k/Q*b)^h)] with u ha hp hs
  have hl : (k/Q*b)^h ≤ scale D d u :=
    hs.trans ((Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ hD))
  rw [show scale (b*D) d u = b*scale D d u from mul_assoc _ _ _]
  exact ha.fill hh hq hk hb (scale_pos hD hp d) hl

theorem convergence_of_near (hh : 0 < h)
    (ha : ∀ Q : ℕ, 0 < Q → ∀ᶠ n in atTop, Near pos h n (F pos h n + 1) Q) :
    ∃ L : ℝ, Tendsto (ratio pos h) atTop (𝓝 L) := by
  apply convergence hh
  intro Q hq
  filter_upwards [ha Q hq,eventually_large pos hh Q] with n hn hf
  exact hn.boost hh hq (by omega)

end
end Postage

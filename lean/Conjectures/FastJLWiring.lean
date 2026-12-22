import Conjectures.FastJLGates

/-! Existence of a single wiring sparse on every small set of gates.
The same permutation can be used at each transition in a phase. -/
namespace FastJL
open Finset Equiv Real
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B u r : ℕ} {g : I → J}

def OpenGates (g : I → J) (u : ℕ) (e : Perm I) : Prop :=
  ∀ a ∈ powersetCard u (univ : Finset J), ∀ b ∈ powersetCard u (univ : Finset J),
    ((slots g a).filter fun i => e i ∈ slots g b).card < 8*u

theorem gate_risk (hg : Gates g B) (hB : 2 ≤ B)
    (hJ : Fintype.card J ≤ Fintype.card I)
    (hu : 0 < u) (hn : B^8*u ≤ Fintype.card I) :
    risk (OpenGates g u) ≤ ((1:ℝ)/4)^u := by
  let S := powersetCard u (univ : Finset J)
  let P (a b : Finset J) (e : Perm I) :=
    ((slots g a).filter fun i => e i ∈ slots g b).card < 8*u
  have hh (a : Finset J) (ha : a ∈ S) (b : Finset J) (hb : b ∈ S) :
      risk (P a b) ≤ ((B:ℝ)^2*u/Fintype.card I)^(8*u) := by
    simp only [risk,P,not_lt]
    exact gate_bound hg hB hu hn (mem_powersetCard.mp ha).2 (mem_powersetCard.mp hb).2
  have ht := risk.union S (fun a e => ∀ b ∈ S, P a b e)
    (fun a ha => risk.union S (P a) (hh a ha))
  have hS : (S.card:ℝ) ≤ (4*(Fintype.card I:ℝ)/u)^u := by
    rw [show S.card = (Fintype.card J).choose u by simp [S]]
    exact (Nat.cast_le.mpr (Nat.choose_le_choose u hJ)).trans (choose_bound _ hu)
  refine ht.trans ?_
  rw [← mul_assoc,← sq,pow_mul]
  calc
    _ ≤ ((4*(Fintype.card I:ℝ)/u)^u)^2 * (((B:ℝ)^2*u/Fintype.card I)^8)^u := by gcongr
    _ = ((4*(Fintype.card I:ℝ)/u)^2 * ((B:ℝ)^2*u/Fintype.card I)^8)^u := by
      rw [mul_pow _ _ u,← pow_mul,← pow_mul,Nat.mul_comm u,pow_mul _ 2 u]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (sparse_arithmetic
      (by exact_mod_cast hB) (by positivity) (by exact_mod_cast hn)) _

theorem all_gates_risk (hg : Gates g B) (hB : 2 ≤ B)
    (hJ : Fintype.card J ≤ Fintype.card I) (hn : B^8*r ≤ Fintype.card I) :
    risk (fun e => ∀ u, 0 < u → u ≤ r → OpenGates g u e) ≤
      (1 - ((1:ℝ)/4)^r)/3 := by
  induction r with
  | zero => simp [risk,hit]
  | succ r ih =>
    have h₁ := ih ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hn)
    have h₂ := gate_risk hg hB hJ (Nat.succ_pos r) hn
    refine le_trans (risk.slant (risk.both h₁ h₂) ?_) ?_
    · intro e he u hp hu
      rcases hu.eq_or_lt with rfl|hu
      · exact he.2
      exact he.1 _ hp (by omega)
    rw [pow_succ]
    linarith

theorem wiring (hg : Gates g B) (hB : 2 ≤ B)
    (hJ : Fintype.card J ≤ Fintype.card I) (hn : B^8*r ≤ Fintype.card I) :
    ∃ e : Perm I, ∀ u, 0 < u → u ≤ r → OpenGates g u e :=
  risk.good ((all_gates_risk hg hB hJ hn).trans_lt
    (by linarith [show (0:ℝ) ≤ (1/4:ℝ)^r by positivity]))

end
end FastJL

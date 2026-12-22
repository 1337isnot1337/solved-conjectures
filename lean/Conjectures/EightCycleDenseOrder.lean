import Conjectures.EightCycleQuadPlane
import Conjectures.EightCyclePathDefs
import Conjectures.EightCycleRatio

/-! The order of the guaranteed subgraph, with an upper example at the
same integer vertex and edge counts. Complete bipartite components give
the upper estimate when the exponent is small. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

open Quad Real

def SharpOrder (β e : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    let m := ⌈(n:ℝ)^(2-β)⌉₊
    Forces n m (a*(n:ℝ)^e) ∧ ∃ h : ℕ, AtMost n m h ∧ (h:ℝ) ≤ b*(n:ℝ)^e

private theorem complete_example {q : ℕ} (hq : 0 < q) : Example (2*q) q 2 (q^2) := by
  let R : Fin q → Fin q → Prop := fun _ _ => True
  let _ : NeZero q := ⟨hq.ne'⟩
  have total : (graph R).edgeFinset.card = q^2 := by
    rw [← arcs_card (T := R) le_rfl]
    change (arcs R).card = q^2
    simp [arcs,R,pow_two]
  refine ⟨Fin q ⊕ Fin q,inferInstance,inferInstance,graph R,bipartite R,?_,?_,?_⟩
  · simp [two_mul]
  · rw [total]
    simp [two_mul,pow_two,add_mul]
  · intro H hH _
    rw [← arcs_card hH]
    simpa [pow_two] using card_le_univ (arcs (extract H))

theorem edge_range {β : ℝ} (hb : β < 1) {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    (n:ℝ)*n^(1-β) ≤ (⌈(n:ℝ)^(2-β)⌉₊:ℝ) ∧
    (⌈(n:ℝ)^(2-β)⌉₊:ℝ) ≤ 2*n*n^(1-β) := by
  have eq : (n:ℝ)^(2-β) = n*n^(1-β) := by
    rw [show 2-β = 1+(1-β) by ring,rpow_add (by positivity),rpow_one]
  have hi := Power.rounded_le (by linarith : 0 < 2-β) hn
  exact ⟨eq.ge.trans (Nat.le_ceil _),hi.trans_eq (by rw [eq,mul_assoc])⟩

theorem dense_upper {β : ℝ} (hb : 0 < β) (ht : β < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, AtMost n ⌈(n:ℝ)^(2-β)⌉₊ h ∧
      (h:ℝ) ≤ 256*(n:ℝ)^(2-2*β) := by
  have pa := sub_pos.mpr ht
  have gap : (1-β)*(1:ℕ) < (1:ℝ) := by push_cast; linarith
  filter_upwards [Power.rounded_cap pa gap 32,eventually_ge_atTop 1] with n cap hn
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let q := 8*⌈(n:ℝ)^(1-β)⌉₊
  have pos : 0 < q := by unfold q; positivity
  have fit : 2*(2*q) ≤ n := by
    rw [pow_one,rpow_one] at cap
    have : 32*⌈(n:ℝ)^(1-β)⌉₊ ≤ n := by exact_mod_cast cap
    unfold q
    omega
  have enough : 2*2*⌈(n:ℝ)^(2-β)⌉₊ ≤ n*q := by
    have h : 2*2*(⌈(n:ℝ)^(2-β)⌉₊:ℝ) ≤ n*(q:ℝ) := by
      unfold q
      push_cast
      linarith only [(edge_range ht one).2,mul_le_mul_of_nonneg_left
        (Nat.le_ceil ((n:ℝ)^(1-β))) (Nat.cast_nonneg n)]
    exact_mod_cast h
  refine ⟨q^2,(complete_example pos).exact fit (by decide) enough,?_⟩
  have bound : (q:ℝ) ≤ 16*(n:ℝ)^(1-β) := by
    unfold q
    push_cast
    linarith only [Power.rounded_le pa one]
  rw [Nat.cast_pow, show 2-2*β = (1-β)*(2:ℕ) by push_cast; ring,
    rpow_mul_natCast (Nat.cast_nonneg n)]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg q) bound 2).trans_eq (by ring)

end
end EightCycle

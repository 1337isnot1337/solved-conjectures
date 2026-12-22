import Conjectures.FastJLNet

/-! Approximating the normalized restriction recovers uniform bounds
without choosing a maximizing vector for an operator norm. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {S : Finset (V I)} {k : ℕ} {r : ℝ}

theorem Net.cap (net : Net k S) {x : V I} (hr : 0 ≤ r)
    (h : ∀ z ∈ S, |ip x z| ≤ r) : Cap k x (2*r) := by
  intro s hs
  let v := part s x
  change len v ≤ 2*r
  by_cases hv : len v = 0
  · rw [hv]; positivity
  obtain ⟨y,hy,he,hz⟩ := unit_form v
  have hy₁ : On s y := (part_on s x).of_zero hz
  obtain ⟨z,hz',ho,ht⟩ := net.approx y ⟨⟨s,hs,hy₁⟩,hy⟩
  have h₁ : len v * ip v y = len v * len v := by
    rw [← ip_smul',← he,ip_self,← len_sq,sq]
  have h₂ := mul_left_cancel₀ hv h₁
  have h₃ : ip v z ≤ r := by
    unfold v
    rw [ip_part,(hy₁.of_zero ho).part]
    exact (le_abs_self _).trans (h _ hz')
  have h₄ : ip v (y-z) ≤ len v * (1/4) :=
    (le_abs_self _).trans ((cs _ _).trans (mul_le_mul_of_nonneg_left ht (len_nn _)))
  rw [ip_comm,ip_sub,ip_comm y,ip_comm z] at h₄
  linarith

theorem Net.both (net : Net k S) {P Q : Rotation I} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, ∀ y ∈ S, |ip (P.act x) (Q.act y)| ≤ r)
    (x y : V I) (hx : Ball k x) (hy : Ball k y) :
    |ip (P.act x) (Q.act y)| ≤ 4*r := by
  have h₁ (z : V I) (hz : z ∈ S) : Cap k (Q.rev (P.act z)) (2*r) := by
    apply net.cap hr
    intro w hw
    rw [ip_comm,← Q.adj,ip_comm]
    exact h z hz w hw
  have h₂ : Cap k (P.rev (Q.act y)) (2*(2*r)) := by
    apply net.cap (by positivity)
    intro z hz
    rw [ip_comm,← P.adj,ip_comm, Q.adj,ip_comm]
    exact (h₁ z hz).test hy
  rw [P.adj,ip_comm]
  exact (h₂.test hx).trans_eq (by ring)

theorem Net.mix (net : Net k S) {Q : Rotation I} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, ∀ y ∈ S, |ip (Q.act x) y| ≤ r) :
    Mix k Q (4*r) := mix_pair (by positivity) (net.both (Q:=Rotation.ident I) hr h)

end
end FastJL

import Conjectures.JointWordExposureCost

/-! Conditional comparison at the end of any fixed history. If all
observed parts and one spare belong to the cluster, the comparison is
exact. Otherwise the discrepancy is charged to a small part, a small
seed or the expected mass gain in the next move. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {P K Ω G : Type*} [Fintype Ω] [Nonempty Ω] [Fintype G] [AddCommGroup G]
    [Fintype K] {X : Ω → P → G} {S : Finset P} {x : P → ℝ}
    {M δ η seed low : ℝ}

def observedError (X : Ω → P → G) (e : K ↪ P) (f : (K → G) → ℝ) :=
  |uniformMean (fun w => f (X w ∘ e)) - uniformMean f|

theorem observed_bound (X : Ω → P → G) (e : K ↪ P) (f : (K → G) → ℝ)
    (hf : ∀ z, |f z| ≤ M) : observedError X e f ≤ 2 * M := by
  have h1 : |uniformMean (fun w => f (X w ∘ e))| ≤ M := mean_bound fun _ => hf _
  exact (abs_sub _ _).trans ((add_le_add h1 (mean_bound hf)).trans_eq (two_mul M).symm)

theorem Cluster.exact_visible (h : Cluster X S) (e : K ↪ P) {j : P} (hj : j ∉ Set.range e)
    (hobs : ∀ i, low ≤ x (e i)) (hsp : low ≤ x j) (hl : η ≤ low)
    (ha : ¬ ∃ u ∉ S, η ≤ x u) (f : (K → G) → ℝ) :
    observedError X e f = 0 := by
  have hs (u : P) (hu : low ≤ x u) : u ∈ S := by
    by_contra hn
    exact ha ⟨u,hn,hl.trans hu⟩
  rw [observedError,uniform_slots e (fun i =>
    ⟨j,hj,h _ (hs _ (hobs i)) _ (hs j hsp)⟩) f,sub_self,abs_zero]

theorem Cluster.observe (h : Cluster X S) (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1)
    (hseed : seed ≤ ∑ i ∈ S, x i)
    (e : K ↪ P) {j : P} (hj : j ∉ Set.range e)
    (hobs : ∀ i, low ≤ x (e i)) (hsp : low ≤ x j)
    (f : (K → G) → ℝ) (hf : ∀ z, |f z| ≤ M) (hM : 0 ≤ M)
    (hd : 0 < δ) (he : 0 < η) :
    observedError X e f ≤ 2 * M * (ticket (seed < δ) + ticket (low < η)) +
      (2 * M / (δ * η^2)) * meanGain x S := by
  have hp : 0 < δ * η^2 := by positivity
  have h₁ : 0 ≤ 2 * M * (ticket (seed < δ) + ticket (low < η)) :=
    mul_nonneg (by positivity) (add_nonneg (ticket_range _).1 (ticket_range _).1)
  have h₂ : 0 ≤ 2 * M / (δ * η^2) * meanGain x S :=
    mul_nonneg (by positivity) (tsum_nonneg (flow_nonneg S hx hs))
  by_cases hbad : seed < δ ∨ low < η
  · have ht : 1 ≤ ticket (seed < δ) + ticket (low < η) := by
      rcases hbad with ha | ha
      · rw [show ticket (seed < δ) = 1 from ite_eq_left ha]
        exact le_add_of_nonneg_right (ticket_range _).1
      rw [show ticket (low < η) = 1 from ite_eq_left ha]
      exact le_add_of_nonneg_left (ticket_range _).1
    exact (observed_bound X e f hf).trans
      ((le_mul_of_one_le_right (by positivity) ht).trans (le_add_of_nonneg_right h₂))
  push Not at hbad
  by_cases ha : ∃ u ∉ S, η ≤ x u
  · have hc := outside_cost S hx hs hd.le he.le (hbad.1.trans hseed)
    rw [ticket,ite_eq_left ha,mul_one] at hc
    have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * M / (δ * η^2))
    rw [div_mul_cancel₀ _ hp.ne'] at hm
    exact ((observed_bound X e f hf).trans hm).trans (le_add_of_nonneg_left h₁)
  rw [h.exact_visible e hj hobs hsp hbad.2 ha]
  exact add_nonneg h₁ h₂

end
end FerayNonpower.Joint

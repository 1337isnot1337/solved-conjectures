import Conjectures.CliqueFreePackingSharpExposure

/-! Simultaneous sparse completion of all remaining boards.
The large-degree threshold depends only on the fixed slack. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

open Real Filter

theorem terminal {η : ℝ} (hη : 0 < η) (_hs : η ≤ 1/30) :
    ∀ᶠ d : ℝ in atTop, ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
      {k : ℕ} (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V) (p e : ℝ),
      1000 ≤ log d → SafeOld G D → CoverMatching G D →
      (∀ v, ∃! b, v ∈ (D b).part) → Degree G d → (k:ℝ) ≤ d →
      p ≤ 1/(log d)^4 → 0 < p → Live D f p η → Supplied D f p η e →
      (∀ b z, z ∈ sites D b → ∑ i ∈ line D b z, f.u b z i ≤ 1+η/40) →
      (∀ i, f.x i ≤ d^(-η)) → (∀ i, mass f.x (trimmed G D i) ≤ log d) →
      ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
        (∀ i b, ∃! v, v ∈ P i ∧ v ∈ (D b).part) ∧
        (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u) := by
  filter_upwards [sparse_completion (A:=2) (c:=1/4) (by norm_num) (by norm_num) hη final_loss,
    eventually_ge_atTop (1:ℝ)] with d h hd
  intro B V _ _ _ _ k G D f p e hl safe matching parts deg hk hp hp' live s up tiny bound
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hl' : 0 < log d := by linarith only [hl]
  have hc (b : B) : ((closed G D b).card : ℝ) ≤ 1+d^(2:ℕ) := by
    rw [sq]
    exact (closed_card parts deg b).trans (add_le_add_right (mul_le_mul_of_nonneg_right hk hd'.le) _)
  have hr (b : B) : ((D b).rows.card:ℝ) ≤ d^(2:ℕ) := by
    have he := card_le_univ (D b).rows
    rw [Fintype.card_fin] at he
    exact (Nat.cast_le.mpr he).trans (hk.trans (le_self_pow₀ hd (by decide)))
  rw [show d^(2:ℝ) = d^(2:ℕ) by norm_cast] at h
  have line_bound (b : B) (z : Fin k ⊕ V) (hz : z ∈ sites D b) :=
    s.exposure_bound live hl' hp hp' hz (up b z hz) bound
  obtain ⟨P,covers,transversals,indep,_⟩ := h G D (closed G D) (scaled D 1 f.w)
    parts (closed_self G D) (fun _ _ => closed_sym) (local_of_safe safe) hc hr
    (fun i => (s.weight live i).1) (fun i => s.light live hd' hl hp i (tiny i))
    (matching.unique _)
    (fun b i hi => line_bound b (.inl i) (inl_mem_disjSum.mpr hi))
    (fun b v hv => line_bound b (.inr v) (inr_mem_disjSum.mpr hv))
    (fun _ _ hx _ hy ht => by simpa only [Nat.cast_min] using s.critical hx hy ht)
  exact ⟨P,covers,transversals,indep⟩
end
end CliqueFreePacking.Sharp

import Conjectures.CliqueFreePackingSharpRun

/-! Recover feasibility and the cap on normalized weights at any
intermediate time, including the stopping time itself. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {parts : B → Finset V} {C η α d r X U μ θ : ℝ} {n T t : ℕ}

structure Context (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V)
    (p η μ e : ℝ) : Prop where
  live : Live D f p η
  tiny : ∀ i, f.x i ≤ μ
  upper : ∀ b z, z ∈ sites D b → (∑ i ∈ line D b z, f.u b z i) ≤ 1+η/40
  supplied : Supplied D f p η e

namespace Level
variable (s : Level C η α n d r X U μ θ k)
include s

theorem prob (t : ℕ) : 0 < survival θ t ∧ survival θ t ≤ 1 :=
  ⟨pow_pos (by linarith only [s.rate_bound]) _,
    pow_le_one₀ (by linarith only [s.rate_bound]) (sub_le_self _ s.rate.le)⟩

theorem context (c : Clock X r θ T) (ht : t ≤ T)
    (run : Run G parts D f (design d r X η α θ k) U η t) :
    Context G D f (survival θ t) η μ (t*(θ/r^12)) := by
  have m := s.window c
  have range (b z) (hz : z ∈ sites D b) :
      survival θ t ≤ f.π b z ∧ f.π b z ≤ 1 ∧ f.π b z ≤ (1+η/100)*survival θ t := by
    obtain ⟨x,ρ,h,q,e,_⟩ := run.traces b z hz
    rw [← e]
    exact q.close c.small c.eqn.symm (by rfl) m h ht
  have bounds (b z) (hz : z ∈ sites D b) :
      1-η/10 ≤ (∑ i ∈ line D b z, f.u b z i) ∧
      (∑ i ∈ line D b z, f.u b z i) ≤ 1+η/40 := by
    obtain ⟨x,ρ,h,q,e,hw,_⟩ := run.traces b z hz
    have h₁ := m.margins.restrict ht
    obtain ⟨lo,hi⟩ := h.retained h₁
    rw [hw] at lo hi
    exact ⟨lo,hi.trans (add_le_add le_rfl h₁.error)⟩
  obtain ⟨hp,hp'⟩ := s.prob t
  have live : Live D f (survival θ t) η :=
    ⟨run.nn,run.active,fun b z hz => (range b z hz).1,fun b z hz => (range b z hz).2.2,
      fun b z hz => (range b z hz).2.1,fun b z hz =>
        ⟨fun i _ => mul_nonneg (hp.le.trans (range b z hz).1) (run.nn i),
          (bounds b z hz).2.trans (by linarith only [s.small])⟩⟩
  refine ⟨live,?_,fun b z hz => (bounds b z hz).2,
    live.supplied ?_ (fun b z hz => (bounds b z hz).1) run.boxes⟩
  · intro i
    by_cases hi : i ∈ support D i.1
    · obtain ⟨_,hr,hv,_⟩ := supported_iff.mp hi
      have h := s.survival_lower c ht
      exact s.normalized c (run.growth i hi) hp.le (run.count i hi)
        (h.trans (live.lower _ (.inl _) (inl_mem_disjSum.mpr hr)))
        (h.trans (live.lower _ (.inr _) (inr_mem_disjSum.mpr hv)))
    rw [live.zero hi]
    exact s.scale.weight.le
  intro b
  refine size_of_reciprocals (ρ:=f.πr b) s.order_pos hp hp' s.pos s.small
    (c.duration m ht s.rate) ?_ (run.order b)
  intro i hi
  have h := range b (.inl i) (inl_mem_disjSum.mpr hi)
  exact ⟨h.1,h.2.2⟩

end Level
end
end CliqueFreePacking.Sharp

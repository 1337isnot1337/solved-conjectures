import Conjectures.JointWordMarkedSample

/-! A fixed number of coarse colors works for any bounded family
of tests of the marked sample, with the same twist for every word. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {n m q N : ℕ} [NeZero n] {M ρ : ℝ}

def MarkedCover (q : ℕ) (w : Fin n → Bool) (ρ : ℝ)
    (H : Reading J m → ℝ) (W : Perm (Fin (N+1))) :=
  ∃ (c : Fin (N+1) → Fin q) (d : Fin (N+1) → Ink (Fin q) m) (E : Finset (Fin (N+1))),
    E.card ≤ q ∧ (∀ z ∉ E, d (W z) = inkTwist (Fin q) m (d z)) ∧ Thin c ρ ∧
    RefinedStable c d (fun x y => markedSample H (W * switches w true x y n)) ρ

theorem marked_cover {d : ℕ} (w : Fin n → Bool) (hd : 0 < d) (hn : d ≤ N+1)
    (hρ : 2 / (d : ℝ) < ρ)
    (hcost : 2 * M * (Fintype.card J * (2 * (n : ℝ)) * (2 / d)) < ρ)
    {H : Reading J m → ℝ} (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M) (W : Perm (Fin (N+1))) :
    MarkedCover (2*d+1) w ρ H W := by
  obtain ⟨c,hc,ht⟩ := fixed_alphabet hd hn W
  obtain ⟨f,hf⟩ := make_tracks m (regions_of_blocks hc)
  obtain ⟨E,hE,he⟩ := boundary_of_blocks hc
  refine ⟨c,dyed W c f,E,hE,fun z hz => hf.step z (he z hz),
    fun z => (ht z).trans hρ.le,?_⟩
  intro x y u v hx hy hi
  exact (hf.sample w true hM hH ht x y u v hx hy hi).trans hcost.le

theorem common_marked (len : I → ℕ) [∀ i, NeZero (len i)]
    (w : ∀ i, Fin (len i) → Bool) (hρ : 0 < ρ)
    (H : I → Reading J m → ℝ) (hM : 0 ≤ M) (hH : ∀ i r, |H i r| ≤ M) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ N : ℕ in atTop, ∀ i, ∀ W : Perm (Fin (N+1)),
      MarkedCover q (w i) ρ (H i) W := by
  have sm : Tendsto (fun d : ℕ => (2 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc (i : I) : ∀ᶠ d : ℕ in atTop,
      2 * M * (Fintype.card J * (2 * (len i : ℝ)) * (2 / (d : ℝ))) < ρ := by
    have h := (sm.const_mul (Fintype.card J * (2 * (len i : ℝ)))).const_mul (2 * M)
    rw [mul_zero,mul_zero] at h
    exact h.eventually (gt_mem_nhds hρ)
  obtain ⟨d,hd,hs,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((sm.eventually (gt_mem_nhds hρ)).and (eventually_all.mpr hc))).exists
  refine ⟨2*d+1,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop d] with N hN i
  exact marked_cover (w i) hd (hN.trans (Nat.le_succ _)) hs (he i) hM (hH i)


end
end FerayNonpower.Joint

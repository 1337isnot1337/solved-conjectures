import Conjectures.GrinshpanRimBound

/-!
# A uniform radial cut

Let g be injective and holomorphic on the disk of radius R > 1. Whenever
the image of a smaller disk under a univalent disk self-map f cannot fit
inside g(RD) by conformal radius, the preimage of g(D) under f misses an
entire radial segment of fixed positive length. The length may depend on
g, R and the smaller radius r, but is independent of f.
-/

namespace Grinshpan.Flow.Radial.Loewner.DiskMap
open Metric Set
open scoped Real Topology
noncomputable section

variable {g f : ℂ → ℂ} {R r s : ℝ}

private theorem compact_crossing (h : DiskMap f 1) (hs : s ∈ Ioo (0:ℝ) 1)
    {U : Set ℂ} (hu : IsOpen U)
    (hh : ∀ θ ∈ Icc (-π) π, ∃ t ∈ Ico s 1, f (circleMap 0 t θ) ∈ U) :
    ∃ b ∈ Ico s 1, ∀ θ ∈ Icc (-π) π, ∃ t ∈ Icc s b, f (circleMap 0 t θ) ∈ U := by
  refine isCompact_Icc.induction_on ?_ ?_ ?_ ?_
  · exact ⟨s,⟨le_rfl,hs.2⟩,by simp⟩
  · rintro S T hST ⟨b,hb,hT⟩
    exact ⟨b,hb,fun θ hθ => hT θ (hST hθ)⟩
  · rintro S T ⟨b,hb,hS⟩ ⟨c,hc,hT⟩
    refine ⟨max b c,⟨hb.1.trans (le_max_left _ _),max_lt hb.2 hc.2⟩,?_⟩
    rintro θ (hθ|hθ)
    · obtain ⟨t,ht,hu⟩ := hS θ hθ
      exact ⟨t,Icc_subset_Icc_right (le_max_left _ _) ht,hu⟩
    obtain ⟨t,ht,hu⟩ := hT θ hθ
    exact ⟨t,Icc_subset_Icc_right (le_max_right _ _) ht,hu⟩
  intro θ hθ
  obtain ⟨t,ht,hw⟩ := hh θ hθ
  have hc := circle_continuous h.hol (hs.1.trans_le ht.1) ht.2
  refine ⟨(fun x => f (circleMap 0 t x)) ⁻¹' U,
    mem_nhdsWithin_of_mem_nhds ((hu.preimage hc).mem_nhds hw),t,ht,?_⟩
  exact fun _ hx => ⟨t,⟨ht.1,le_rfl⟩,hx⟩

theorem radial_cut (h : DiskMap g R) (hR : 1 < R) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ s ∈ Ioo (0:ℝ) 1, ∀ f : ℂ → ℂ, DiskMap f 1 → MapsTo f (ball 0 1) (ball 0 1) →
      f 0 = g 0 → ‖deriv g 0‖ * R < ‖deriv f 0‖ * r →
      ∃ θ ∈ Icc (-π) π, ∀ t ∈ Ico s 1, f (circleMap 0 t θ) ∉ g '' ball 0 1 := by
  let a := (1-r)/2
  have ha : 0 < a := by unfold a; linarith [hr.2]
  obtain ⟨M,hM,hm⟩ := h.uniform_separator hR (show 0 < a/4 by positivity)
  let δ := π*a / (4*M*budget)
  have hδ : 0 < δ := div_pos (by positivity) (by have := budget_pos; positivity)
  have hδ' : M * (δ * budget) = π*a/4 := by
    have hb := budget_pos.ne'
    unfold δ
    field_simp
  let s := max ((1+r)/2) (1-δ^2)
  have hs : 1/2 ≤ s := le_trans (by linarith [hr.1]) (le_max_left _ _)
  have hs' : s ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith,max_lt (by linarith [hr.2]) (by nlinarith)⟩
  have hgap : r+a ≤ s := by
    unfold a
    linarith only [show (1+r)/2 ≤ s from le_max_left _ _]
  refine ⟨s,hs',?_⟩
  intro f hf hd he h₀
  have hx : ¬ f '' ball 0 r ⊆ g '' ball 0 R :=
    fun hh => h₀.not_ge (h.radius (hf.hol.mono (ball_subset_ball hr.2.le))
      hr.1 (by linarith) he hh)
  obtain ⟨_,⟨z,hz,rfl⟩,hn⟩ := not_subset.mp hx
  obtain ⟨p,hp,hq,hb⟩ := hm _ (ball_subset_closedBall (hd (ball_subset_ball hr.2.le hz))) hn
  by_contra! hh
  obtain ⟨b,hb',hu⟩ := compact_crossing hf hs' (h.mono hR.le).image_open hh
  have hw : b-s ≤ δ^2 := by linarith only [hb'.2,show 1-δ^2 ≤ s from le_max_right _ _]
  have hsmall (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
      ∃ t ∈ Icc s b, ‖p.eval (f (circleMap 0 t θ))‖ ≤ a/4 := by
    obtain ⟨t,ht,hv⟩ := hu θ hθ
    exact ⟨t,ht,hq _ (image_mono ball_subset_closedBall hv)⟩
  have hz' : a < s-‖z‖ := by linarith only [mem_ball_zero_iff.mp hz,hgap]
  have hu' := hf.rim_bound hd hs hb'.2 hb'.1 hδ hw hM hb hsmall
    (show ‖z‖ < s by linarith)
  have ht : π < 2*π*‖p.eval (f z)‖ := by
    linarith only [mul_lt_mul_of_pos_left hp Real.two_pi_pos]
  have hv := mul_lt_mul_of_pos_right hz' (Real.pi_pos.trans ht)
  linarith only [hu',hδ',hv,mul_lt_mul_of_pos_left ht ha,mul_pos Real.pi_pos ha]

end
end Grinshpan.Flow.Radial.Loewner.DiskMap

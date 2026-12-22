import Conjectures.GrinshpanSeparator
import Conjectures.GrinshpanUnivalentDisk
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Separating the exterior of an analytic disk

The boundary circle of a smaller disk maps to a connected set. Any
separation of the exterior would separate this circle or would extend
to a separation of the entire plane.
-/

namespace Grinshpan.Flow.Radial.Loewner.DiskMap
open Metric Set
noncomputable section

variable {R r : ℝ} {f : ℂ → ℂ}

private theorem exterior_connected {U C : Set ℂ} (hu : IsOpen U) (hc : IsClosed C)
    (huc : U ⊆ C) (hs : IsPreconnected (C \ U)) (hne : U.Nonempty) : IsPreconnected Uᶜ := by
  intro A B ha hb hab hA hB
  by_contra h
  have reach (a b : Set ℂ) (ha : IsOpen a) (hb : IsOpen b) (hab : Uᶜ ⊆ a ∪ b)
      (hA : (Uᶜ ∩ a).Nonempty) (h : ¬ (Uᶜ ∩ (a ∩ b)).Nonempty) :
      ((C \ U) ∩ a).Nonempty := by
    by_contra hn
    have hsub : univ ⊆ (a ∩ Cᶜ) ∪ (b ∪ U) := by
      intro z _
      by_cases hz : z ∈ U
      · exact Or.inr (Or.inr hz)
      rcases hab hz with hza|hzb
      · exact Or.inl ⟨hza,fun hzC => hn ⟨z,⟨hzC,hz⟩,hza⟩⟩
      exact Or.inr (Or.inl hzb)
    obtain ⟨x,hx,hta⟩ := hA
    obtain ⟨y,hy⟩ := hne
    obtain ⟨z,_,⟨hza,hzc⟩,hzb|hzu⟩ := isPreconnected_univ _ _
      (ha.inter hc.isOpen_compl) (hb.union hu) hsub
      ⟨x,mem_univ x,hta,fun hxC => hn ⟨x,⟨hxC,hx⟩,hta⟩⟩ ⟨y,mem_univ y,Or.inr hy⟩
    · exact h ⟨z,fun hz => hzc (huc hz),hza,hzb⟩
    exact hzc (huc hzu)
  exact h (by
    obtain ⟨z,hz,hz'⟩ := hs A B ha hb (fun _ hz => hab hz.2)
      (reach A B ha hb hab hA h)
      (reach B A hb ha (by rwa [union_comm]) hB (by rwa [inter_comm B A]))
    exact ⟨z,hz.2,hz'⟩)

theorem exterior (h : DiskMap f R) (hr : 0 < r) (hlt : r < R) :
    IsPreconnected (f '' ball 0 r)ᶜ := by
  have hc := h.hol.continuousOn.mono (closedBall_subset_ball hlt)
  refine exterior_connected (h.mono hlt.le).image_open
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed (image_mono ball_subset_closedBall) ?_
    ⟨f 0,0,mem_ball_self hr,rfl⟩
  have he : f '' closedBall 0 r \ f '' ball 0 r = f '' sphere 0 r := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,by rw [← closedBall_sdiff_ball]; exact ⟨hx,fun hu => hn ⟨x,hu,rfl⟩⟩,rfl⟩
    rintro ⟨x,hx,rfl⟩
    have hx' := sphere_subset_closedBall hx
    refine ⟨⟨x,hx',rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    have hyx := h.inj (ball_subset_ball hlt.le hy) (closedBall_subset_ball hlt hx') he
    exact (mem_ball.mp (hyx ▸ hy)).ne (mem_sphere.mp hx)
  rw [he]
  exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0:ℂ) r).image f
    (hc.mono sphere_subset_closedBall)

theorem separate (h : DiskMap f R) (hR : 1 < R) {w : ℂ} (hw : w ∉ f '' ball 0 R) :
    Separates (f '' closedBall 0 1) w := by
  obtain ⟨r,hr,hlt⟩ := exists_between hR
  have hc := h.hol.continuousOn.mono (closedBall_subset_ball hlt)
  have hk := h.hol.continuousOn.mono (closedBall_subset_ball hR)
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  let b := max 1 M
  have hb : 0 < b := lt_max_of_lt_left one_pos
  have hbd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : ‖f z‖ ≤ b := (hM z hz).trans (le_max_right _ _)
  let v : ℂ := ((2*b:ℝ):ℂ)
  have hv : ‖v‖ = 2*b := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hv' : v ∈ (f '' ball 0 r)ᶜ := by
    rintro ⟨z,hz,he⟩
    have := hbd z (ball_subset_closedBall hz)
    rw [he,hv] at this
    linarith
  have hs : Separates (f '' closedBall 0 1) v := by
    refine Separates.far hb ?_ hv.ge
    rintro _ ⟨z,hz,rfl⟩
    exact hbd _ (closedBall_subset_closedBall hr.le hz)
  refine Separates.connected ((isCompact_closedBall _ _).image_of_continuousOn hk).isClosed
    (h.exterior (zero_lt_one.trans hr) hlt) ?_ hv' hs w ?_
  · rintro _ hz ⟨z,ht,rfl⟩
    exact hz ⟨z,closedBall_subset_ball hr ht,rfl⟩
  exact fun hz => hw (image_mono (ball_subset_ball hlt.le) hz)

theorem uniform_separator (h : DiskMap f R) (hR : 1 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ closedBall (0:ℂ) 1, w ∉ f '' ball 0 R →
      ∃ p : Polynomial ℂ, 1/2 < ‖p.eval w‖ ∧ (∀ z ∈ f '' closedBall 0 1, ‖p.eval z‖ ≤ ε) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, ‖p.derivative.eval z‖ ≤ M := by
  obtain ⟨M,hM,hp⟩ := Separates.uniform
    ((isCompact_closedBall (0:ℂ) 1).inter_right h.image_open.isClosed_compl)
    (fun _ hw => h.separate hR hw.2) hε
  exact ⟨M,hM,fun w hw hn => hp w ⟨hw,hn⟩⟩

end
end Grinshpan.Flow.Radial.Loewner.DiskMap

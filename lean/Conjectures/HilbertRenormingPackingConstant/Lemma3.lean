import Conjectures.HilbertRenormingPackingConstant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Lemma 3: a uniform uncovered point

If `Y` is finite-dimensional and `R₀ < γ(Y)`, there is `ρ > 0` such that every 2-separated
`P ⊆ Y` leaves some point of the closed ball `B_Y(ρ)` at distance greater than `R₀` from `P`.

The written proof extracts a limit of the 2-separated sets by compactness. Here the sets are
first moved to a locally finite `η`-net `G`, and the limit is a cluster point in the compact
space `G → Bool`.
-/

namespace HilbertRenormingPackingConstant

open Metric Set Filter Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A locally finite `η`-net. -/
theorem exists_net {η : ℝ} (hη : 0 < η) :
    ∃ G : Set Y, (∀ x, ∃ g ∈ G, ‖x - g‖ < η) ∧ ∀ R : ℝ, (G ∩ closedBall 0 R).Finite := by
  have hA : ∀ k : ℕ, IsCompact (closedBall (0 : Y) (k + 1) ∩ {x | (k : ℝ) ≤ ‖x‖}) := fun k =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  choose t ht htf hcov using fun k => finite_cover_balls_of_compact (hA k) hη
  refine ⟨⋃ k, t k, fun x => ?_, fun R => ?_⟩
  · set k := ⌊‖x‖⌋₊
    have hx : x ∈ closedBall (0 : Y) (k + 1) ∩ {x | (k : ℝ) ≤ ‖x‖} := by
      refine ⟨?_, Nat.floor_le (norm_nonneg _)⟩
      rw [mem_closedBall, dist_zero_right]
      exact (Nat.lt_floor_add_one _).le
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov k hx)
    obtain ⟨hct, hxc⟩ := mem_iUnion.1 hc
    exact ⟨c, mem_iUnion.2 ⟨k, hct⟩, by rwa [mem_ball, dist_eq_norm] at hxc⟩
  · refine ((Finset.range (⌊R⌋₊ + 1)).finite_toSet.biUnion fun k _ => htf k).subset ?_
    rintro g ⟨hg, hgR⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hg
    have h1 := (ht k hk).2
    rw [mem_closedBall, dist_zero_right] at hgR
    have : k ≤ ⌊R⌋₊ := Nat.le_floor (le_trans (show (k : ℝ) ≤ ‖g‖ from h1) hgR)
    exact mem_biUnion (by simp; omega) hk

/-- **Lemma 3.** -/
theorem lemma3 {R₀ : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < gamma Y) :
    ∃ ρ > 0, ∀ P : Set Y, IsSep P → ∃ x ∈ closedBall (0 : Y) ρ, ∀ p ∈ P, R₀ < ‖x - p‖ := by
  classical
  by_contra hcon
  push Not at hcon
  choose P hP hPcov using fun n : ℕ => hcon ((n : ℝ) + 1) (by positivity)
  set g := gamma Y with hg
  set η : ℝ := (g - R₀) / (2 * (1 + g)) with hη
  have hg0 : 0 < g := hR₀.trans hR
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hη1 : η < 1 / 2 := by
    rw [hη, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨G, hGcov, hGfin⟩ := exists_net (Y := Y) hη0
  choose σ hσG hσ using hGcov
  -- the snapped sets
  set P' : ℕ → Set Y := fun n => σ '' P n with hP'
  have hP'sep : ∀ n, ∀ q ∈ P' n, ∀ q' ∈ P' n, q ≠ q' → 2 - 2 * η ≤ ‖q - q'‖ := by
    rintro n _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hne
    have hpp : p ≠ p' := fun h => hne (by rw [h])
    have h2 := hP n p hp p' hp' hpp
    have e1 := hσ p
    have e2 := hσ p'
    have : ‖p - p'‖ ≤ ‖p - σ p‖ + ‖σ p - σ p'‖ + ‖σ p' - p'‖ := by
      calc ‖p - p'‖ = ‖(p - σ p) + (σ p - σ p') + (σ p' - p')‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    rw [norm_sub_rev (σ p') p'] at this
    linarith
  have hP'cov : ∀ n : ℕ, ∀ y ∈ closedBall (0 : Y) ((n : ℝ) + 1),
      ∃ q ∈ P' n, ‖y - q‖ ≤ R₀ + η := by
    intro n y hy
    obtain ⟨p, hp, hyp⟩ := hPcov n y hy
    refine ⟨σ p, mem_image_of_mem _ hp, ?_⟩
    calc ‖y - σ p‖ = ‖(y - p) + (p - σ p)‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖p - σ p‖ := norm_add_le _ _
      _ ≤ R₀ + η := add_le_add hyp (hσ p).le
  -- a cluster point of the indicator functions
  let u : ℕ → (G → Bool) := fun n x => decide ((x : Y) ∈ P' n)
  obtain ⟨c, -, hc⟩ := (isCompact_univ (X := G → Bool)).exists_mapClusterPt (f := atTop)
    (u := u) (by simp)
  have hfreq : ∀ F : Set G, F.Finite → ∃ᶠ n in atTop, ∀ x ∈ F, u n x = c x := by
    intro F hF
    have hU : F.pi (fun x => ({c x} : Set Bool)) ∈ 𝓝 c :=
      (isOpen_set_pi hF fun _ _ => isOpen_discrete _).mem_nhds (by simp [Set.mem_pi])
    exact (mapClusterPt_iff_frequently.1 hc _ hU).mono fun n hn x hx => hn x hx
  set Q : Set Y := Subtype.val '' {x : G | c x = true} with hQ
  have hQsep : IsSepBy (2 - 2 * η) Q := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    obtain ⟨n, hn⟩ := (hfreq {x, x'} (by simp)).exists
    have h1 : u n x = true := (hn x (by simp)).trans hx
    have h2 : u n x' = true := (hn x' (by simp)).trans hx'
    simp only [u, decide_eq_true_eq] at h1 h2
    exact hP'sep n _ h1 _ h2 hne
  have hQcov : IsDenseBy (R₀ + η) Q := by
    intro y
    set F : Set G := {x | ‖y - (x : Y)‖ ≤ R₀ + η}
    have hF : F.Finite := by
      refine ((hGfin (‖y‖ + (R₀ + η))).preimage Subtype.val_injective.injOn).subset ?_
      intro x hx
      refine ⟨x.2, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have : ‖(x : Y)‖ ≤ ‖y‖ + ‖y - (x : Y)‖ := by
        calc ‖(x : Y)‖ = ‖y - (y - (x : Y))‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have hx' : ‖y - (x : Y)‖ ≤ R₀ + η := hx
      linarith
    obtain ⟨n, hn, hny⟩ := ((hfreq F hF).and_eventually (eventually_ge_atTop ⌈‖y‖⌉₊)).exists
    have hy : y ∈ closedBall (0 : Y) ((n : ℝ) + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have := (Nat.ceil_le.1 hny)
      linarith
    obtain ⟨q, hq, hyq⟩ := hP'cov n y hy
    have hqG : q ∈ G := by obtain ⟨p, -, rfl⟩ := hq; exact hσG p
    have hxF : (⟨q, hqG⟩ : G) ∈ F := hyq
    have := hn _ hxF
    have hu : u n ⟨q, hqG⟩ = true := by simp only [u, decide_eq_true_eq]; exact hq
    exact ⟨q, ⟨⟨q, hqG⟩, show c ⟨q, hqG⟩ = true from this ▸ hu, rfl⟩, hyq⟩
  have hs : (0 : ℝ) < 2 - 2 * η := by linarith
  obtain ⟨hsep2, hdense2⟩ := scale_sep_dense hs hQsep hQcov
  have hle := gamma_le (by positivity) hsep2 hdense2
  rw [← hg] at hle
  have : 2 / (2 - 2 * η) * (R₀ + η) < g := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
    rw [hη]
    field_simp
    nlinarith
  linarith

end HilbertRenormingPackingConstant
